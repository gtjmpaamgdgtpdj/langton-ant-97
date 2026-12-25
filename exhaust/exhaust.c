/* exhaust.c - Langton's ant: take away r squares of a board and put a other squares, in EVERY possible way.
 *
 *   gcc -O3 -march=native -fopenmp -o exhaust exhaust.c
 *   ./exhaust -in BOARDS.txt -remove r -add a [window] [-out FILE] [-tmax 3000000] [-count]
 *
 * Rules: the ant starts at (0,0) facing north. White square: turn right. Black square: turn left. Then it flips the
 * square and moves one step. x is east, y is north. A board is one line of the input file: "n x1 y1 x2 y2 ...".
 *
 * Window = the squares that may be added. They are white squares which the ant, on the board made so far, visits for the
 * first time at a step s with lo <= s <= hi. Each added square is visited later than the one before it, so from one
 * reduced board no set of squares comes up twice. (With -remove, two reduced boards can lead to the same board. It is
 * then tried and counted twice.)
 *   -from lo -to hi [-lastto h]   steps counted from the start (-lastto: another hi for the last added square)
 *   -before A -after B            lo = T-A, hi = T+B; T = the step at which the ant first reaches the earliest one of the
 *                                 removed squares on the full board
 *
 * Each board is run until the ant is on the highway for ever (see on_highway below), or for tmax steps. There is no
 * other cut-off. The boards that are not on the highway after tmax steps are written to FILE.
 * -count: only count the boards, do not run them.
 * -part k/n: do only share number k of n (k = 1 ... n) of the work. The numbers of all n shares have to be added up.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#endif

enum { PER = 104, CH = 10 * PER,           /* period of the highway; number of steps between two tests */
       W = 1856, C = W / 2, FAR = 400,     /* side of a small board, its centre, largest distance from it at a test
                                              (between two tests the ant moves at most CH / 2 = 520 squares in x or in y) */
       BW = 4160, BC = BW / 2, BFAR = 1500, /* the same for the big board */
       K = 4,                              /* each thread runs 4 ants side by side (that is faster than one by one) */
       BLACK = 32, SEEN = 1, MAXN = 120, MAXA = 4 };

/* directions are kept as 16*d, d = 0 north, 1 east, 2 south, 3 west; the step to the next square is read from 64 bits */
#define PACK(w) ((uint64_t)(uint16_t)(w) | (uint64_t)1 << 16 | (uint64_t)(uint16_t)(-(w)) << 32 | (uint64_t)(uint16_t)(-1) << 48)
#define MOVE(g, p, d, w) { unsigned c_ = g[p]; g[p] = c_ ^ BLACK; d += 16 + c_; p += (int16_t)(PACK(w) >> (d & 63)); }

typedef struct { int n; short x[MAXN], y[MAXN]; } Board;
typedef struct { int x0, x1, y0, y1; } Box;                    /* everything black or visited so far lies inside */
typedef struct { Board b; int lo, hi, last; } Base;            /* a reduced board and its window */
typedef struct { Board b; Box q; long t; int busy; } Lane;
typedef struct {
    uint8_t *g, *big;                                          /* K+1 small boards one after the other; one big board */
    int32_t p[K]; uint32_t d[K]; int32_t buf[K][PER + CH];     /* positions of the last PER + CH steps */
    Lane L[K];
    uint8_t *level[MAXA + 1];
    long boards, highway, open, latest, cut; Board blate;
} Thread;

static int R = 0, A = 0, COUNT = 0; static long TMAX = 3000000; static FILE *OUT;

static void grow(Box *q, int x, int y) { if (x < q->x0) q->x0 = x; if (x > q->x1) q->x1 = x; if (y < q->y0) q->y0 = y; if (y > q->y1) q->y1 = y; }

/* The ant is on the highway for ever if
 *  (1) its last 1040 steps repeat with period 104, moving by (+-2,+-2) every 104 steps,
 *  (2) from 104 steps ago until now (105 positions) it was beyond everything that had been black or visited before those
 *      1040 steps, on a side towards which it moves, and
 *  (3) these 105 positions fit into 18 x 18 squares.
 * Why: let z be the square on which the ant stands now, and z' the one on which it stood 104 steps ago. By (2) both were
 * white and unvisited before the last 1040 steps. By (1) every visit to z after the first 104 of those steps is a copy of a
 * visit to z' 104 steps earlier, and by (3) z was not visited during the first 104 of them (since then the ant has moved by
 * at least 9 periods, that is by 18 squares in x and in y). So z has the colour that z' had, and the ant makes the same turn
 * as 104 steps ago. The new position is again beyond everything in (2), so the same holds for the next step, and so on for
 * ever.
 * b: the last PER+CH positions; q: the box before the last CH steps, which is then enlarged. */
static inline int on_highway(const int32_t *b, int base, int w, Box *q) {
    int v = b[PER + CH - 1] - b[CH - 1], ok = 0;
    if (v == 2 * w + 2 || v == 2 * w - 2 || v == -2 * w + 2 || v == -2 * w - 2) {
        ok = 1;
        for (int i = PER; i < PER + CH; i++) if (b[i] - b[i - PER] != v) { ok = 0; break; }
        if (ok) {
            Box r = { 1 << 20, -1, 1 << 20, -1 };
            for (int i = CH - 1; i < CH + PER; i++) { int p = b[i] - base; grow(&r, p % w, p / w); }
            int east = v == 2 * w + 2 || v == -2 * w + 2, north = v > 0;
            ok = r.x1 - r.x0 < 18 && r.y1 - r.y0 < 18 && ((east ? r.x0 > q->x1 : r.x1 < q->x0) || (north ? r.y0 > q->y1 : r.y1 < q->y0));
        }
    }
    if (ok) return 1;
    for (int i = PER + 3; i < PER + CH; i += 8) {              /* every 8th position; the others are at most 2 squares away */
        int p = b[i] - base, y = p / w, x = p - y * w;
        if (x - 2 < q->x0) q->x0 = x - 2;
        if (x + 2 > q->x1) q->x1 = x + 2;
        if (y - 2 < q->y0) q->y0 = y - 2;
        if (y + 2 > q->y1) q->y1 = y + 2;
    }
    return 0;
}

static void put_board(FILE *f, const Board *b) { fprintf(f, "%d", b->n); for (int i = 0; i < b->n; i++) fprintf(f, " %d %d", b->x[i], b->y[i]); }

/* the frame of a board that did not reach the highway: from which step on did it grow north, west, south, east, ... by 2? */
static void frame(Thread *T, const Board *b, long *since, long *sides) {
    uint8_t *g = T->big; int x = BC, y = BC, e[4] = { 0, 0, 0, 0 }, side = -1, len = 0; uint32_t d = 0; int32_t p = BC * BW + BC;
    for (int i = 0; i < b->n; i++) g[(BC + b->y[i]) * BW + BC + b->x[i]] = BLACK;
    *since = 0; *sides = 0; Box q = { BC, BC, BC, BC };
    for (long t = 0; t < TMAX; t++) {
        MOVE(g, p, d, BW); y = p / BW; x = p % BW; int c[4] = { y - BC, BC - x, BC - y, x - BC };
        for (int k = 0; k < 4; k++) if (c[k] > e[k]) {
            e[k] = c[k];
            if (k == side) { if (++len > 2) { *since = t; *sides = 0; } }
            else { if (side >= 0 && (k != (side + 1) % 4 || len != 2)) { *since = t; *sides = 0; } else ++*sides; side = k; len = 1; }
        }
        grow(&q, x, y); if (e[0] > BFAR || e[1] > BFAR || e[2] > BFAR || e[3] > BFAR) break;
    }
    for (int i = 0; i < b->n; i++) grow(&q, BC + b->x[i], BC + b->y[i]);
    for (int j = q.y0; j <= q.y1; j++) memset(g + (long)j * BW + q.x0, 0, q.x1 - q.x0 + 1);
}

static void done(Thread *T, const Board *b, long t, int highway) {
    if (highway) { T->highway++; if (t > T->latest) { T->latest = t; T->blate = *b; } return; }
    T->open++; long since, sides; frame(T, b, &since, &sides);
#ifdef _OPENMP
#pragma omp critical
#endif
    { put_board(OUT, b); fprintf(OUT, "  # no highway in %ld steps; since step %ld the frame grew regularly, %ld sides\n", TMAX, since, sides); fflush(OUT); }
}

/* one ant alone on the big board, from the start */
static void long_run(Thread *T, const Board *b) {
    static __thread int32_t buf[PER + CH]; uint8_t *g = T->big; int32_t p = BC * BW + BC; uint32_t d = 0; long t = 0; int r = 0; Box q = { BC, BC, BC, BC };
    for (int i = 0; i < b->n; i++) { g[(BC + b->y[i]) * BW + BC + b->x[i]] = BLACK; grow(&q, BC + b->x[i], BC + b->y[i]); }
    for (int i = 0; i < PER + CH; i++) buf[i] = -(1 << 28) + i * i;
    while (t < TMAX && !r) {
        for (int i = PER; i < PER + CH; i++) { MOVE(g, p, d, BW); buf[i] = p; }
        t += CH; r = on_highway(buf, 0, BW, &q); memcpy(buf, buf + CH, sizeof(int32_t) * PER);
        if (abs(p % BW - BC) > BFAR || abs(p / BW - BC) > BFAR) break;
    }
    for (int i = 0; i < PER + CH; i++) if (buf[i] > 0) grow(&q, buf[i] % BW, buf[i] / BW);
    for (int j = q.y0; j <= q.y1; j++) memset(g + (long)j * BW + q.x0, 0, q.x1 - q.x0 + 1);
    done(T, b, t, r);
}

/* run the K ants for CH steps, then test each of them */
static void run_lanes(Thread *T) {
    uint8_t *g = T->g; int32_t *b = T->buf[0] + PER;
    for (int k = 0; k < K; k++) if (!T->L[k].busy) T->p[k] = K * W * W + C * W + C;   /* idle ants walk on the spare board */
    int32_t p0 = T->p[0], p1 = T->p[1], p2 = T->p[2], p3 = T->p[3]; uint32_t d0 = T->d[0], d1 = T->d[1], d2 = T->d[2], d3 = T->d[3];
    for (int i = 0; i < CH; i++, b++) {
        MOVE(g, p0, d0, W) b[0] = p0;
        MOVE(g, p1, d1, W) b[PER + CH] = p1;
        MOVE(g, p2, d2, W) b[2 * (PER + CH)] = p2;
        MOVE(g, p3, d3, W) b[3 * (PER + CH)] = p3;
    }
    T->p[0] = p0; T->p[1] = p1; T->p[2] = p2; T->p[3] = p3; T->d[0] = d0; T->d[1] = d1; T->d[2] = d2; T->d[3] = d3;
    for (int k = 0; k < K; k++) if (T->L[k].busy) {
        Lane *l = &T->L[k]; int32_t *h = T->buf[k]; int base = k * W * W, p = T->p[k] - base;
        l->t += CH; int r = on_highway(h, base, W, &l->q); memcpy(h, h + CH, sizeof(int32_t) * PER);
        int away = abs(p % W - C) > FAR || abs(p / W - C) > FAR;
        if (!r && !away && l->t < TMAX) continue;
        l->busy = 0;
        if (r) for (int i = PER; i < PER + CH; i++) grow(&l->q, (h[i] - base) % W, (h[i] - base) / W);
        for (int j = l->q.y0; j <= l->q.y1; j++) memset(g + base + (long)j * W + l->q.x0, 0, l->q.x1 - l->q.x0 + 1);
        if (r) done(T, &l->b, l->t, 1); else long_run(T, &l->b);
    }
}

/* a finished board: put the ant on a free lane, in the state (g, p, d) that it has at step t */
static void launch(Thread *T, const Board *b, const uint8_t *g, int p, unsigned d, long t, const Box *q) {
    T->boards++; if (COUNT) return;
    int k; for (;;) { for (k = 0; k < K; k++) if (!T->L[k].busy) break; if (k < K) break; run_lanes(T); }
    Lane *l = &T->L[k]; int base = k * W * W;
    for (int j = q->y0; j <= q->y1; j++) { const uint8_t *s = g + (long)j * W; uint8_t *z = T->g + base + (long)j * W; for (int i = q->x0; i <= q->x1; i++) z[i] = s[i] & BLACK; }
    l->b = *b; l->q = *q; l->t = t; l->busy = 1; T->p[k] = base + p; T->d[k] = d; for (int i = 0; i < PER; i++) T->buf[k][i] = -(1 << 28) + i * i;
}

/* Walk along board number `lev` (lev squares are added already) from step t to hi and add a square wherever the ant sees one for
 * the first time. only >= 0: take only the candidate with this number (one task); returns the number of candidates */
static int walk(Thread *T, const Base *z, Board *b, int lev, int p, unsigned d, long t, Box q, int only) {
    uint8_t *g = T->level[lev]; int hi = lev == A - 1 ? z->last : z->hi, m = 0;
    for (; t <= hi; t++) {
        int c = g[p], x = p % W, y = p / W; if (abs(x - C) > FAR || abs(y - C) > FAR) { T->cut++; break; }
        if (!(c & SEEN)) {
            grow(&q, x, y);
            if (!(c & BLACK) && t >= z->lo && (only == -1 || m++ == only)) {
                b->x[b->n] = x - C; b->y[b->n++] = y - C; g[p] = BLACK;
                if (lev == A - 1) launch(T, b, g, p, d, t, &q);
                else {
                    uint8_t *h = T->level[lev + 1]; Box r = q; for (int j = r.y0; j <= r.y1; j++) memcpy(h + (long)j * W + r.x0, g + (long)j * W + r.x0, r.x1 - r.x0 + 1);
                    walk(T, z, b, lev + 1, p, d, t, r, -1);
                }
                b->n--; g[p] = 0; if (only >= 0) { t++; break; }
            }
            g[p] |= SEEN;
        }
        c = g[p] & BLACK; g[p] ^= BLACK; d += 16 + c; p += (int16_t)(PACK(W) >> (d & 63));       /* like MOVE, but keeps SEEN */
    }
    for (int j = q.y0; j <= q.y1; j++) memset(g + (long)j * W + q.x0, 0, q.x1 - q.x0 + 1);
    return m;
}
static int start(Thread *T, const Base *z, int only) {
    Board b = z->b; Box q = { C, C, C, C }; uint8_t *g = T->level[0];
    for (int i = 0; i < b.n; i++) { g[(C + b.y[i]) * W + C + b.x[i]] = BLACK; grow(&q, C + b.x[i], C + b.y[i]); }
    if (A) return walk(T, z, &b, 0, C * W + C, 0, 0, q, only);
    launch(T, &b, g, C * W + C, 0, 0, &q); for (int j = q.y0; j <= q.y1; j++) memset(g + (long)j * W + q.x0, 0, q.x1 - q.x0 + 1);
    return 0;
}
static Thread *new_thread(void) {
    Thread *T = calloc(1, sizeof *T); T->g = calloc((size_t)(K + 1) * W * W, 1); T->big = calloc((size_t)BW * BW, 1);
    for (int i = 0; i <= A; i++) T->level[i] = calloc((size_t)W * W, 1);
    return T;
}

/* the step at which the ant first visits each square of a board; the squares are sorted by it */
static void visit_order(Board *b, long *when) {
    static uint8_t *g = 0; if (!g) g = calloc((size_t)BW * BW, 1); else memset(g, 0, (size_t)BW * BW);
    for (int i = 0; i < b->n; i++) { g[(BC + b->y[i]) * BW + BC + b->x[i]] = BLACK; when[i] = 1L << 40; }
    int32_t p = BC * BW + BC; uint32_t d = 0; int left = b->n;
    for (long t = 0; t < 100000 && left; t++) {
        int x = p % BW - BC, y = p / BW - BC; if (abs(x) > BFAR || abs(y) > BFAR) break;
        if (g[p] & BLACK) for (int i = 0; i < b->n; i++) if (b->x[i] == x && b->y[i] == y && when[i] > t) { when[i] = t; left--; }
        MOVE(g, p, d, BW);
    }
    for (int i = 0; i < b->n; i++) for (int j = i + 1; j < b->n; j++) if (when[j] < when[i]) {
        long t = when[i]; when[i] = when[j]; when[j] = t; short x = b->x[i]; b->x[i] = b->x[j]; b->x[j] = x; x = b->y[i]; b->y[i] = b->y[j]; b->y[j] = x; }
}
static int same(const Board *a, const Board *b) {
    if (a->n != b->n) return 0;
    for (int i = 0; i < a->n; i++) { int f = 0; for (int j = 0; j < b->n; j++) f |= a->x[i] == b->x[j] && a->y[i] == b->y[j]; if (!f) return 0; }
    return 1;
}

int main(int ac, char **av) {
    const char *in = 0, *out = "open.txt"; long lo = 0, hi = 0, last = -1, before = -1, after = 0; int part = 1, parts = 1;
    for (int i = 1; i < ac; i++) {
        char *k = av[i], *v = i + 1 < ac ? av[i + 1] : ""; if (!strcmp(k, "-count")) { COUNT = 1; continue; }
        i++; if (!strcmp(k, "-in")) in = v; else if (!strcmp(k, "-out")) out = v; else if (!strcmp(k, "-remove")) R = atoi(v); else if (!strcmp(k, "-add")) A = atoi(v);
        else if (!strcmp(k, "-from")) lo = atol(v); else if (!strcmp(k, "-to")) hi = atol(v); else if (!strcmp(k, "-lastto")) last = atol(v);
        else if (!strcmp(k, "-before")) before = atol(v); else if (!strcmp(k, "-after")) after = atol(v); else if (!strcmp(k, "-tmax")) TMAX = atol(v);
        else if (!strcmp(k, "-part") && sscanf(v, "%d/%d", &part, &parts) == 2 && part >= 1 && part <= parts) ;
        else { fprintf(stderr, "unknown option %s\n", k); return 1; }
    }
    if (!in || A > MAXA) { fprintf(stderr, "usage: exhaust -in BOARDS.txt -remove r -add a (-from lo -to hi | -before A -after B)\n"); return 1; }
    FILE *f = fopen(in, "r"); if (!f) { perror(in); return 1; } if (!COUNT && !(OUT = fopen(out, "w"))) { perror(out); return 1; }
    /* all reduced boards, each one once (with the union of its windows) */
    static char line[1 << 16]; Base *z = 0; long nz = 0, cap = 0, sets = 0; int nb = 0;
    while (fgets(line, sizeof line, f)) {
        char *q = line; Board b; b.n = strtol(q, &q, 10); if (b.n <= 0 || line[0] == '#') continue; if (b.n > MAXN - MAXA) { fprintf(stderr, "too many squares\n"); return 1; }
        for (int i = 0; i < b.n; i++) { b.x[i] = strtol(q, &q, 10); b.y[i] = strtol(q, &q, 10); }
        long when[MAXN]; visit_order(&b, when); nb++; int a[MAXN]; for (int i = 0; i < R; i++) a[i] = i;
        if (R <= b.n) for (;;) {
            Base c; c.b.n = 0; for (int i = 0, u = 0; i < b.n; i++) { if (u < R && a[u] == i) { u++; continue; } c.b.x[c.b.n] = b.x[i]; c.b.y[c.b.n++] = b.y[i]; }
            if (before >= 0 && R) { c.lo = when[a[0]] - before; c.hi = c.last = when[a[0]] + after; } else { c.lo = lo; c.hi = hi; c.last = last < 0 ? hi : last; }
            if (c.lo < 0) c.lo = 0;
            long e = 0; while (e < nz && !same(&z[e].b, &c.b)) e++; sets++;
            if (e < nz) { if (c.lo < z[e].lo) z[e].lo = c.lo; if (c.hi > z[e].hi) z[e].hi = c.hi; if (c.last > z[e].last) z[e].last = c.last; }
            else { if (nz == cap) z = realloc(z, (cap = cap ? 2 * cap : 256) * sizeof *z); z[nz++] = c; }
            int i = R - 1; while (i >= 0 && a[i] == b.n - R + i) i--; if (i < 0) break; a[i]++; for (int j = i + 1; j < R; j++) a[j] = a[j - 1] + 1;
        }
    }
    fclose(f);
    /* one task = one reduced board (and, if 2 or more squares are added, the first of them) */
    typedef struct { int z, c; } Task; long nt = 0, ct = 0; Task *tk = 0; Thread *M = new_thread(); int keep = COUNT; COUNT = 1;
    for (long i = 0; i < nz; i++) { int m = A >= 2 ? start(M, &z[i], -2) : 1; for (int j = 0; j < m; j++) { if (nt == ct) tk = realloc(tk, (ct = ct ? 2 * ct : 1024) * sizeof *tk); tk[nt].z = i; tk[nt++].c = A >= 2 ? j : -1; } }
    if (parts > 1) { long m = 0; for (long i = part - 1; i < nt; i += parts) tk[m++] = tk[i]; nt = m; }
    COUNT = keep; M->boards = 0; long boards = 0, highway = 0, open = 0, latest = -1, finished = 0, cut = M->cut; Board bl; bl.n = 0; time_t t0 = time(0), said = t0;
#ifdef _OPENMP
#pragma omp parallel
#endif
    {
        Thread *T = new_thread();
#ifdef _OPENMP
#pragma omp for schedule(dynamic, 1)
#endif
        for (long i = 0; i < nt; i++) {
            start(T, &z[tk[i].z], tk[i].c);
#ifdef _OPENMP
#pragma omp critical
#endif
            { finished++; if (time(0) - said >= 60) { said = time(0); fprintf(stderr, "%ld of %ld tasks, %ld seconds\n", finished, nt, (long)(said - t0)); } }
        }
        for (;;) { int k = 0; while (k < K && !T->L[k].busy) k++; if (k == K) break; run_lanes(T); }
#ifdef _OPENMP
#pragma omp critical
#endif
        { boards += T->boards; highway += T->highway; open += T->open; cut += T->cut; if (T->latest > latest) { latest = T->latest; bl = T->blate; } }
    }
    if (parts > 1) printf("share %d of %d\n", part, parts);
    printf("boards read: %d, after removing %d: %ld (%ld different)\nboards tried (%d squares added): %ld\n", nb, R, sets, nz, A, boards);
    if (cut) printf("WARNING: the window was cut short, because the ant went further than %d squares away\n", FAR);
    if (!COUNT) {
        printf("reached the highway: %ld\nnot on the highway after %ld steps: %ld%s%s\n", highway, TMAX, open, open ? "  -> " : "", open ? out : "");
        if (bl.n) { printf("slowest one (highway seen by step %ld): ", latest); put_board(stdout, &bl); printf("\n"); }
    }
    printf("%ld seconds\n", (long)(time(0) - t0)); return 0;
}
