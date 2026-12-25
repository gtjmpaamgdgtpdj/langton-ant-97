#!/usr/bin/env python3
"""Writes a complete Lean 4 proof that a given board of Langton's ant never becomes the highway.

    python3 make_proof.py BOARDS.txt LINE NAME        ->  NAME.lean
    lean NAME.lean                                    (about 2 minutes; prints the axioms used)

BOARDS.txt   one board per line: "number of black squares  x y  x y ..."
             the ant starts at (0, 0) facing north; x grows to the east, y to the north
LINE         which line of the file to use (1 = first)

Plain Python 3, no packages. template.txt must be in the same folder as this script.

What it does
  1. Runs the board and writes the turns as a word of R and L.
  2. In that word the block V (32 turns, along a side of the frame) is repeated in long runs. Once the spiral is
     regular, the runs come back in the same order, separated by the same words, each run one block V longer.
     The script looks for that order ("double lap").
  3. Goes back to the earliest double lap that already has this form. It is called lap 0.
  4. Looks for two vertical and two horizontal lines that cut the plane into nine parts, so that lap m + 1 is lap m
     with the outer parts moved outwards by four squares.
  5. Fills these numbers and the boards at some intermediate times into template.txt.

Nothing found here has to be trusted: Lean checks every number. If the script finds something wrong, or nothing at
all, there is simply no proof. A board that becomes the highway ends with "no regular spiral found".
"""
import itertools
import os
import re
import sys

V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"               # 32 turns along a wall: four squares forward, wall two further out
DIRS = [(0, 1), (1, 0), (0, -1), (-1, 0)]             # north, east, south, west
STEPS = 420000


def walk(cells, steps):
    """squares stepped on, and the turns as a string of R (white) and L (black)"""
    black = set(cells)
    x = y = d = 0
    path, turns = [], []
    for _ in range(steps):
        if (x, y) in black:
            black.remove((x, y))
            d = (d + 3) % 4
            turns.append('L')
        else:
            black.add((x, y))
            d = (d + 1) % 4
            turns.append('R')
        path.append((x, y))
        x += DIRS[d][0]
        y += DIRS[d][1]
    return path, ''.join(turns)


# ---------------------------------------------------------------- 2. the order of the runs

def runs(turns, start, least):
    """all runs of at least `least` blocks V after step `start`: (first step, number of blocks, word up to the next run)"""
    found = [(m.start(), (m.end() - m.start()) // 32, m.end())
             for m in re.finditer('(?:%s){%d,}' % (V, least), turns[start:])]
    return [(a + start, n, turns[e + start:b + start]) for (a, n, e), (b, _, _) in zip(found, found[1:])]


def double_lap(turns, start, least):
    """runs of one double lap: [first step, blocks, word] or, for a run that grows by two blocks, [.., .., .., 2]"""
    r = runs(turns, start, least)
    for k in range(4, min(len(r) // 3, 70)):
        grow = [r[i + k][1] - r[i][1] for i in range(k)]
        if not (set(grow) <= {0, 1, 2} and 1 in grow):
            continue
        if not all(r[i][2] == r[i + k][2] and r[i + k][1] - r[i][1] == grow[i % k] for i in range(len(r) - k)):
            continue
        first, lap = grow.index(1), []
        for j in range(first, first + k):
            t, n, word = r[j]
            if grow[j % k] == 1:
                lap.append([t, n, word])
            elif grow[j % k] == 2:
                lap.append([t, n, word, 2])
            else:                                     # a run that does not grow is part of the word before it
                lap[-1][2] += V * n + word
        return lap
    return None


def split_doubles(lap, shift):
    """cut every run that grows by two blocks into two runs that grow by one"""
    out, i = [], 0
    for run in lap:
        if len(run) == 4:
            t, n, word, _ = run
            half = n // 2 + shift[i]
            i += 1
            if half < 0 or n - half < 0:
                return None
            out += [[t, half, ''], [t + 32 * half, n - half, word]]
        else:
            out.append(list(run))
    return out


# ---------------------------------------------------------------- 4. the cutting lines

def outward(lo, hi, v):
    return v + 4 if v < lo else v if v < hi else v - 4


def fixed_ok(lo, hi, c, s):
    return (s == -4 and c < lo) or (s == 0 and lo + 4 <= c < hi - 4) or (s == 4 and hi <= c)


def run_ok(lo, hi, c, s, u, n):
    return ((u == -4 and s == 0 and lo <= c < hi - 4 and c - 4 * n < lo)
            or (u == -4 and s == 4 and hi <= c + 4 and c + 4 - 4 * n < hi and lo <= c - 4 * n)
            or (u == 4 and s == 0 and lo + 4 <= c < hi and hi <= c + 4 * n)
            or (u == 4 and s == -4 and c - 4 < lo and lo <= c - 4 + 4 * n and c + 4 * n < hi))


def cut_lines(fixed, growing):
    """all pairs (lo, hi) for one axis; fixed: (coordinate, move per lap), growing: (coordinate, move, direction, blocks)"""
    out = []
    for lo in range(-60, 61):
        if not all(fixed_ok(lo, 10 ** 6, c, s) for c, s in fixed if s != 4):
            continue
        for hi in range(lo + 8, 64):
            if all(fixed_ok(lo, hi, c, s) for c, s in fixed) and \
               all(fixed_ok(lo, hi, c, s) if u == 0 else run_ok(lo, hi, c, s, u, n) for c, s, u, n in growing):
                out.append((lo, hi))
    return out


def follow(word, x, y, d):
    seen = []
    for ch in word:
        seen.append((x, y))
        d = (d + (3 if ch == 'L' else 1)) % 4
        x += DIRS[d][0]
        y += DIRS[d][1]
    return seen, x, y, d


def heading(path, t):
    return DIRS.index((path[t][0] - path[t - 1][0], path[t][1] - path[t - 1][1]))


# ---------------------------------------------------------------- 3. to 5. everything the proof needs

def analyse(cells):
    path, turns = walk(cells, STEPS)
    for start, least in ((90000, 3), (150000, 3), (250000, 8), (250000, 5), (90000, 6), (90000, 8), (90000, 10)):
        lap = double_lap(turns, start, least)
        if lap:
            break
    else:
        return None
    doubles = sum(len(run) == 4 for run in lap)
    if not doubles:
        return try_lap(cells, path, turns, lap)
    for shift in sorted(itertools.product(range(-6, 7), repeat=doubles), key=lambda o: sum(map(abs, o))):
        cut = split_doubles(lap, shift)
        found = cut and try_lap(cells, path, turns, cut)
        if found:
            return found
    return None


def try_lap(cells, path, turns, lap):
    k, starts = len(lap), []
    for rot in range(k):                              # a double lap may begin with any of its runs
        order = lap[rot:] + lap[:rot]
        words = [run[2] for run in order]
        count = [run[1] + (1 if rot and i >= k - rot else 0) for i, run in enumerate(order)]
        spell = lambda c: ''.join(V * n + w for n, w in zip(c, words))
        t = order[0][0]
        assert turns.startswith(spell(count), t)
        while min(count) > 0:                         # go back lap by lap as long as the turns agree
            before = spell([n - 1 for n in count])
            if t - len(before) < 1 or turns[t - len(before):t] != before:
                break
            t -= len(before)
            count = [n - 1 for n in count]
        starts.append((t, rot, count, words))
    starts.sort(key=lambda s: s[0] + len(''.join(V * n + w for n, w in zip(s[2], s[3]))))
    for t, rot, count, words in [s for s in starts if s[3][0]][:6]:
        for later in range(6):
            found = try_start(cells, path, turns, t, count, words, later)
            if found:
                return found
    return None


def try_start(cells, path, turns, t, count, words, later):
    a = [n + later for n in count]
    t += sum(sum(32 * (n + j) for n in count) + sum(map(len, words)) for j in range(later))
    word = ''.join(V * n + w for n, w in zip(a, words))
    after = ''.join(V * (n + 1) + w for n, w in zip(a, words))
    end = t + len(word)
    assert turns[t:end + len(after)] == word + after
    d = heading(path, t)
    x, y = path[t]
    mx, my = path[end][0] - x, path[end][1] - y       # how far the start of a run moves per double lap
    first = (x, y, d, mx, my)
    segments, fix_x, fix_y, grow_x, grow_y = [], [], [], [], []
    for n, w in zip(a, words):
        ux, uy = -4 * DIRS[d][1], 4 * DIRS[d][0]      # V moves the ant four squares to its left
        block, x2, y2, d2 = follow(V, x, y, d)
        assert (x2, y2, d2) == (x + ux, y + uy, d)
        rest, x2, y2, d2 = follow(w, x + n * ux, y + n * uy, d)
        segments.append((n, w, x, y, *DIRS[d], mx, my))
        fix_x += [(p[0], mx + ux) for p in rest]
        fix_y += [(p[1], my + uy) for p in rest]
        grow_x += [(p[0], mx, ux, n) for p in block]
        grow_y += [(p[1], my, uy, n) for p in block]
        x, y, d, mx, my = x2, y2, d2, mx + ux, my + uy
    if (x, y, d, mx, my) != (first[0] + first[3], first[1] + first[4], *first[2:]):
        return None
    cx, cy = cut_lines(set(fix_x), set(grow_x)), cut_lines(set(fix_y), set(grow_y))
    if not (cx and cy):
        return None
    # the proof works in a window of 128 x 128 squares; move the origin if the board does not fit
    seen = path[:end]
    box = [f(p[i] for p in seen) for i in (0, 1) for f in (min, max)]
    xs, ys = [p[0] for p in cells], [p[1] for p in cells]
    offset = (-((min(box[0], min(xs)) + max(box[1], max(xs))) // 2), -((min(box[2], min(ys)) + max(box[3], max(ys))) // 2))
    if max(map(abs, box)) <= 62 and max(map(abs, xs + ys)) <= 62:
        offset = (0, 0)
    # the squares left behind by the start must not matter: compare the boards before and after lap 0
    old = set(cells)
    for i in range(t):
        old ^= {path[i]}
    new, visited = set(old), set(path[t:end])
    for i in range(t, end):
        new ^= {path[i]}
    for lx, rx in cx[:4]:
        for ly, ry in cy[:4]:
            if agrees(old, new, visited, lx, rx, ly, ry):
                return dict(t=t, word=word, segments=segments, lines=(lx, rx, ly, ry), first=first, offset=offset)
    return None


def agrees(old, new, visited, lx, rx, ly, ry):
    move = lambda p: (outward(lx, rx, p[0]), outward(ly, ry, p[1]))
    for p in itertools.product(range(-80, 81), repeat=2):
        q = move(p)
        if (p in new) != (q in old):                  # allowed only if no later lap comes back to p
            while True:
                if q in visited:
                    return False
                if move(q) == q:
                    break
                q = move(q)
    return True


# ---------------------------------------------------------------- writing the Lean file

def par(v):
    return '(%d)' % v if v < 0 else str(v)


def wrapped(items, n):
    return ',\n   '.join(', '.join(items[i:i + n]) for i in range(0, len(items), n))


def lean_word(w):
    return '[' + wrapped(list(w), 32) + ']'


def index(x, y):
    return (y + 64) * 128 + x + 64


def simulate(n, board, p, d, visited=0):
    """the board as one natural number, exactly as in the Lean file"""
    for _ in range(n):
        black = board >> p & 1
        board ^= 1 << p
        visited |= 1 << p
        d = (d + (3 if black else 1)) % 4
        p += (128, 1, -128, -1)[d]
    return board, p, d, visited


def lean_file(cells, r):
    ox, oy = r['offset']
    (lx, rx, ly, ry), (x, y, h, mx, my), t0, word = r['lines'], r['first'], r['t'], r['word']
    x, y, lx, rx, ly, ry = x + ox, y + oy, lx + ox, rx + ox, ly + oy, ry + oy
    squares = sorted((a + ox, b + oy) for a, b in cells)
    f = dict(N=len(squares), OX=ox, OY=oy, WHERE='the origin' if (ox, oy) == (0, 0) else '(%d, %d)' % (ox, oy),
             LX=par(lx), RX=par(rx), LY=par(ly), RY=par(ry), T0=t0, H=h, RUNS=len(r['segments']),
             X=par(x), Y=par(y), DX=par(DIRS[h][0]), DY=par(DIRS[h][1]), SX=par(mx), SY=par(my),
             X0=x, Y0=y, DX0=DIRS[h][0], DY0=DIRS[h][1], SX0=mx, SY0=my, X1=x + mx, Y1=y + my)
    f['CELLS'] = ('/-- The %d initially black squares, as (x, y); x grows to the east, y to the north. -/\n' % len(squares)
                  + 'def cells : List (Int × Int) :=\n  [' + wrapped(['(%d, %d)' % c for c in squares], 10) + ']\n')
    names, words, segs = {}, 'def V : List Bool := ' + lean_word(V) + '\n\n', []
    for n, w, px, py, hx, hy, sx, sy in r['segments']:
        if w not in names:
            names[w] = 'w%d' % len(names)
            words += 'def %s : List Bool :=\n  %s\n\n' % (names[w], lean_word(w))
        segs.append('⟨%d, %s, %d, %d, %d, %d, %d, %d⟩' % (n, names[w], px + ox, py + oy, hx, hy, sx, sy))
    f['WORDS'] = words
    f['SEGS'] = 'def segs : List Seg :=\n  [' + ',\n   '.join(segs) + ']\n'
    f['A0'], w0 = r['segments'][0][:2]
    f['Q'] = next(i for i in range(32) if w0[i] != V[i])

    # boards at intermediate times, then lap 0 in pieces of 320 turns
    f['START'] = index(ox, oy)
    hops = max(1, -(-t0 // 2650))
    parts = [t0 // hops + (i < t0 % hops) for i in range(hops)]
    at = [(sum(1 << index(*c) for c in squares), f['START'], 0)]
    for n in parts:
        at.append(simulate(n, *at[-1])[:3])
    base = f['BASE'] = 'B%d' % hops
    board1, p1, d1, visited = simulate(len(word), *at[-1])
    f['P0'], f['P1'], f['NHOPS'] = at[-1][1], p1, hops
    assert at[-1][1:] == (index(x, y), h) and (p1, d1) == (index(x + mx, y + my), h)
    text = '/-! ### Boards at intermediate times (each one is checked below, not trusted) -/\n\n'
    for i, state in enumerate(at):
        text += 'def B%d : Nat :=\n  %s\n\n' % (i, hex(state[0]))
    text += 'def E1 : Nat :=\n  %s\n\n/-- squares visited during double lap 0 -/\ndef Vis : Nat :=\n  %s\n\n' % (hex(board1), hex(visited))
    f['BOARDS'] = text
    pieces = [word[i:i + 320] for i in range(0, len(word), 320)]
    n = len(pieces)
    leg = [(*at[-1], 0)]
    for w in pieces:
        leg.append(simulate(len(w), *leg[-1]))
    board = lambda i: base if i == 0 else 'E1' if i == n else 'C%d' % i
    seen = lambda i: '0' if i == 0 else 'Vis' if i == n else 'U%d' % i
    text = ''
    for i in range(1, n):
        text += 'def C%d : Nat :=\n  %s\n\ndef U%d : Nat :=\n  %s\n\n' % (i, hex(leg[i][0]), i, hex(leg[i][3]))
    text += '/-! The word of double lap 0, written out in pieces. -/\n\n'
    for i, w in enumerate(pieces):
        text += 'def W%d : List Bool :=\n  %s\n\n' % (i, lean_word(w))
    f['PIECES'] = text + 'def LW : List Bool :=\n  ' + ' ++ ('.join('W%d' % i for i in range(n)) + ')' * (n - 1) + '\n\n'
    f['HOPS'] = ''.join('theorem hop%d : sim %d B%d %d %d (isAt B%d %d %d) = true := by decide +kernel\n'
                        % (i, m, i, *at[i][1:], i + 1, *at[i + 1][1:]) for i, m in enumerate(parts))
    f['LEGS'] = ''.join('theorem leg%d : simW W%d %s %d %d %s (isAtV %s %d %d %s) = true := by decide +kernel\n'
                        % (i, i, board(i), *leg[i][1:3], seen(i), board(i + 1), *leg[i + 1][1:3], seen(i + 1)) for i in range(n))
    f['TRANS'] = '.trans ('.join('(Leg.of_sim leg%d)' % i for i in range(n)) + ')' * (n - 1)
    f['ROWS'] = ''.join('theorem rows%d : (List.range 17).all (fun i => chkRow %s E1 Vis (%d + i)) = true := by decide +kernel\n'
                        % (k, base, 17 * k) for k in range(8))
    f['HOPSTEPS'] = ''.join('  have h%d := hop h%d hop%d\n' % (i + 1, i, i) for i in range(hops))
    if hops > 1:
        f['HOPSTEPS'] += '  simp only [← run_add] at h%d\n' % hops
    template = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'template.txt'), encoding='utf-8').read()
    return re.sub('@@([A-Z0-9]+)@@', lambda m: str(f[m.group(1)]), template)


def main():
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    lines = [line for line in open(sys.argv[1]) if line.strip()]
    v = list(map(int, lines[int(sys.argv[2]) - 1].split()))
    cells = list(zip(v[1::2], v[2::2]))
    assert len(v) == 2 * v[0] + 1 and len(set(cells)) == v[0], 'a line must be: number of squares, then x y for each'
    r = analyse(cells)
    if not r:
        sys.exit('no regular spiral found')
    with open(sys.argv[3] + '.lean', 'w', encoding='utf-8', newline='\n') as out:
        out.write(lean_file(cells, r))
    print('%s.lean: %d squares, regular from step %d, first double lap %d steps' % (sys.argv[3], len(cells), r['t'], len(r['word'])))


if __name__ == '__main__':
    main()
