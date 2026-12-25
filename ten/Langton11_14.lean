/-
Langton's ant: a board with 11 black squares from which the ant never builds a highway.
Lean 4, core library only (no Mathlib, no `native_decide`).
Main results (at the end): `never_periodic`, `no_highway`.
-/
set_option maxRecDepth 100000

namespace Langton

/-! ## The ant (this section and `cells` are all one has to read to trust the statement) -/

structure State where
  black : Int → Int → Bool
  x : Int
  y : Int
  dx : Int
  dy : Int

/-- White: turn right.  Black: turn left.  Flip the square, then move one square forward. -/
def step (s : State) : State :=
  let b := s.black s.x s.y
  let dx' := if b then -s.dy else s.dy
  let dy' := if b then s.dx else -s.dx
  { black := fun a c => if a = s.x ∧ c = s.y then !b else s.black a c
    x := s.x + dx'
    y := s.y + dy'
    dx := dx'
    dy := dy' }

def run : Nat → State → State
  | 0, s => s
  | n + 1, s => run n (step s)

/-- The 11 initially black squares, as (x, y); x grows to the east, y to the north. -/
def cells : List (Int × Int) :=
  [(-1, -13), (0, -8), (0, -3), (1, -8), (3, -14), (5, -8), (6, -4), (13, -13), (16, -9), (17, -4),
   (18, 0)]

/-- The ant starts at the origin facing north. -/
def start : State := { black := fun a c => cells.contains (a, c), x := 0, y := 0, dx := 0, dy := 1 }

/-- The turn made at time `t`: `true` is left (black square), `false` is right (white square). -/
def turn (t : Nat) : Bool := (run t start).black (run t start).x (run t start).y

/-! ## Words of turns and the events they produce -/

abbrev L : Bool := true
abbrev R : Bool := false
abbrev Ev := Int × Int × Bool

def ev : List Bool → Int → Int → Int → Int → List Ev
  | [], _, _, _, _ => []
  | b :: w, x, y, dx, dy =>
    (x, y, b) :: ev w (x + if b then -dy else dy) (y + if b then dx else -dx)
      (if b then -dy else dy) (if b then dx else -dx)

def fin : List Bool → Int → Int → Int → Int → Int × Int × Int × Int
  | [], x, y, dx, dy => (x, y, dx, dy)
  | b :: w, x, y, dx, dy =>
    fin w (x + if b then -dy else dy) (y + if b then dx else -dx)
      (if b then -dy else dy) (if b then dx else -dx)

/-- turns made at the square `(a, c)`, in order -/
def vl (l : List Ev) (a c : Int) : List Bool :=
  l.filterMap fun e => if e.1 = a ∧ e.2.1 = c then some e.2.2 else none

/-- does the list of turns at a square alternate correctly, starting from its colour? -/
def good : Bool → List Bool → Bool
  | _, [] => true
  | c, b :: l => (b == c) && good (!c) l

def par : Bool → List Bool → Bool
  | c, [] => c
  | c, _ :: l => par (!c) l

def foll : List Bool → State → Prop
  | [], _ => True
  | b :: w, s => s.black s.x s.y = b ∧ foll w (step s)

def evS (w : List Bool) (s : State) := ev w s.x s.y s.dx s.dy
def finS (w : List Bool) (s : State) := fin w s.x s.y s.dx s.dy

theorem evS_cons (b w s) (h : s.black s.x s.y = b) :
    evS (b :: w) s = (s.x, s.y, b) :: evS w (step s) := by
  subst h; simp [evS, ev, step]

theorem finS_cons (b w s) (h : s.black s.x s.y = b) : finS (b :: w) s = finS w (step s) := by
  subst h; simp [finS, fin, step]

theorem vl_cons (x y : Int) (b : Bool) (l : List Ev) (a c : Int) :
    vl ((x, y, b) :: l) a c = if x = a ∧ y = c then b :: vl l a c else vl l a c := by
  by_cases h : x = a ∧ y = c <;> simp [vl, h]

theorem vl_append (l₁ l₂ : List Ev) (a c) : vl (l₁ ++ l₂) a c = vl l₁ a c ++ vl l₂ a c := by
  simp [vl]

theorem step_black (s a c) :
    (step s).black a c = if s.x = a ∧ s.y = c then !(s.black a c) else s.black a c := by
  by_cases h : s.x = a ∧ s.y = c
  · obtain ⟨rfl, rfl⟩ := h; simp [step]
  · have : ¬ (a = s.x ∧ c = s.y) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
    simp [step, h, this]

theorem foll_of_good (w : List Bool) : ∀ s : State,
    (∀ a c, good (s.black a c) (vl (evS w s) a c) = true) → foll w s := by
  induction w with
  | nil => intro s _; trivial
  | cons b w ih =>
    intro s h
    have hb : s.black s.x s.y = b := by
      have := h s.x s.y
      simp [evS, ev, vl_cons, good] at this
      exact this.1.symm
    refine ⟨hb, ih _ fun a c => ?_⟩
    have := h a c
    rw [evS_cons b w s hb, vl_cons] at this
    rw [step_black]
    by_cases hz : s.x = a ∧ s.y = c
    · simp [hz, good] at this ⊢; exact this.2
    · simp [hz] at this ⊢; exact this

theorem good_of_foll (w : List Bool) : ∀ s : State, foll w s →
    (∀ a c, good (s.black a c) (vl (evS w s) a c) = true
      ∧ (run w.length s).black a c = par (s.black a c) (vl (evS w s) a c))
    ∧ ((run w.length s).x, (run w.length s).y, (run w.length s).dx, (run w.length s).dy) = finS w s := by
  induction w with
  | nil => intro s _; exact ⟨fun a c => ⟨rfl, rfl⟩, rfl⟩
  | cons b w ih =>
    intro s h
    obtain ⟨hb, h⟩ := h
    have := ih _ h
    refine ⟨fun a c => ?_, ?_⟩
    · have h1 := this.1 a c
      rw [step_black] at h1
      rw [evS_cons b w s hb, vl_cons, List.length_cons, run]
      by_cases hz : s.x = a ∧ s.y = c
      · have hb' : s.black a c = b := by rw [← hz.1, ← hz.2]; exact hb
        simp [hz, good, par, hb'] at h1 ⊢; exact h1
      · simp [hz] at h1 ⊢; exact h1
    · rw [finS_cons b w s hb, List.length_cons, run]; exact this.2

/-! ## Translations -/

def sh (u v : Int) (e : Ev) : Ev := (e.1 + u, e.2.1 + v, e.2.2)

theorem ev_shift (w) : ∀ x y dx dy u v,
    ev w (x + u) (y + v) dx dy = (ev w x y dx dy).map (sh u v) := by
  induction w with
  | nil => intros; rfl
  | cons b w ih =>
    intro x y dx dy u v
    simp only [ev, List.map_cons, sh]
    rw [← ih]; congr 2 <;> omega

theorem fin_shift (w) : ∀ x y dx dy u v, fin w (x + u) (y + v) dx dy =
    ((fin w x y dx dy).1 + u, (fin w x y dx dy).2.1 + v, (fin w x y dx dy).2.2) := by
  induction w with
  | nil => intros; rfl
  | cons b w ih =>
    intro x y dx dy u v
    simp only [fin]
    rw [← ih]; congr 1 <;> omega

theorem ev_append (w₁ w₂) : ∀ x y dx dy, ev (w₁ ++ w₂) x y dx dy = ev w₁ x y dx dy ++
    ev w₂ (fin w₁ x y dx dy).1 (fin w₁ x y dx dy).2.1 (fin w₁ x y dx dy).2.2.1 (fin w₁ x y dx dy).2.2.2 := by
  induction w₁ with
  | nil => intros; rfl
  | cons b w ih => intros; simp only [List.cons_append, ev, fin, ih]

theorem fin_append (w₁ w₂) : ∀ x y dx dy, fin (w₁ ++ w₂) x y dx dy =
    fin w₂ (fin w₁ x y dx dy).1 (fin w₁ x y dx dy).2.1 (fin w₁ x y dx dy).2.2.1 (fin w₁ x y dx dy).2.2.2 := by
  induction w₁ with
  | nil => intros; rfl
  | cons b w ih => intros; simp only [List.cons_append, fin, ih]

/-! ## The spiral: 16 growing runs of the 32-turn block `V`, separated by fixed words -/

def V : List Bool := [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def w0 : List Bool :=
  [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R]

def w1 : List Bool :=
  []

def w2 : List Bool :=
  [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L, R,
   R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R,
   L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L,
   R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def w3 : List Bool :=
  [R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R]

def w4 : List Bool :=
  [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L,
   L, L, R, L, R]

def w5 : List Bool :=
  [R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R,
   L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def w6 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L,
   L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L,
   L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def w7 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, L, R, R, R, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R,
   R, L, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, R, R, R, L, L, L, L, R, L, L, R, R, R, R, L, L, R, L, R]

def w8 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R,
   L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R,
   L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def w9 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R,
   R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R]

def w10 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, L, R, R, R, R, L, L, R, L, R]


/-- A run of `a + m` blocks `V` (on double lap `m`) followed by the fixed word `w`.
On double lap 0 it starts at `(px, py)` with heading `(hx, hy)`;
on each later double lap it starts `(sx, sy)` further out. -/
structure Seg where
  a : Nat
  w : List Bool
  px : Int
  py : Int
  hx : Int
  hy : Int
  sx : Int
  sy : Int

def segs : List Seg :=
  [⟨3, w0, 33, 4, 1, 0, 4, 0⟩,
   ⟨5, w1, 24, 30, 0, 1, 4, 4⟩,
   ⟨5, w2, 4, 30, 0, 1, 0, 4⟩,
   ⟨5, w3, -30, 21, -1, 0, -4, 4⟩,
   ⟨6, w4, -30, -5, -1, 0, -4, 0⟩,
   ⟨5, w5, -22, -34, 0, -1, -4, -4⟩,
   ⟨4, w6, 10, -34, 0, -1, 0, -4⟩,
   ⟨4, w7, 35, -26, 1, 0, 4, -4⟩,
   ⟨3, w8, 35, 2, 1, 0, 4, 0⟩,
   ⟨5, w1, 26, 32, 0, 1, 4, 4⟩,
   ⟨5, w9, 6, 32, 0, 1, 0, 4⟩,
   ⟨5, w10, -32, 23, -1, 0, -4, 4⟩,
   ⟨6, w6, -32, -3, -1, 0, -4, 0⟩,
   ⟨5, w7, -24, -36, 0, -1, -4, -4⟩,
   ⟨6, w4, 8, -36, 0, -1, 0, -4⟩,
   ⟨5, w5, 37, -28, 1, 0, 4, -4⟩]

def reps : Nat → List Bool
  | 0 => []
  | n + 1 => V ++ reps n

def segW (m : Nat) (g : Seg) : List Bool := reps (g.a + m) ++ g.w
def lapW (m : Nat) : List Bool := segs.flatMap (segW m)

/-- `V` moves the ant four squares to its left -/
def Seg.ux (g : Seg) : Int := -4 * g.hy
def Seg.uy (g : Seg) : Int := 4 * g.hx
def Seg.evV (g : Seg) := ev V g.px g.py g.hx g.hy
def Seg.evW (g : Seg) := ev g.w (g.px + g.a * g.ux) (g.py + g.a * g.uy) g.hx g.hy

def segE (m : Nat) (g : Seg) : List Ev :=
  ((List.range (g.a + m)).flatMap fun j : Nat =>
      g.evV.map (sh (m * g.sx + j * g.ux) (m * g.sy + j * g.uy)))
    ++ g.evW.map (sh (m * (g.sx + g.ux)) (m * (g.sy + g.uy)))

theorem reps_ev (ux uy hx hy : Int) (hV : ∀ x y, fin V x y hx hy = (x + ux, y + uy, hx, hy)) (n : Nat) :
    ∀ x y, ev (reps n) x y hx hy
        = (List.range n).flatMap (fun j : Nat => (ev V x y hx hy).map (sh (j * ux) (j * uy)))
      ∧ fin (reps n) x y hx hy = (x + n * ux, y + n * uy, hx, hy) := by
  induction n with
  | zero => intro x y; simp [reps, ev, fin]
  | succ n ih =>
    intro x y
    have h := ih (x + ux) (y + uy)
    constructor
    · rw [reps, ev_append, hV, List.range_succ_eq_map, List.flatMap_cons, h.1, List.flatMap_map]
      congr 1
      · have : sh ((0 : Nat) * ux) ((0 : Nat) * uy) = id := by funext e; simp [sh]
        rw [this, List.map_id]
      · congr 1; funext j
        rw [ev_shift, List.map_map]; congr 1; funext e
        simp only [Function.comp, sh, Nat.succ_eq_add_one, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
        congr 1
        · omega
        · congr 1; omega
    · rw [reps, fin_append, hV, h.2]
      simp only [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
      congr 1
      · omega
      · congr 1; omega

/-- consecutive segments fit together, on double lap 0 and in their outward shifts -/
def chain : List Seg → Int → Int → Int → Int → Int → Int → Int × Int × Int × Int × Int × Int → Bool
  | [], x, y, hx, hy, sx, sy, e => (x, y, hx, hy, sx, sy) == e
  | g :: l, x, y, hx, hy, sx, sy, e =>
    (g.px, g.py, g.hx, g.hy, g.sx, g.sy) == (x, y, hx, hy, sx, sy)
    && fin V 0 0 hx hy == (g.ux, g.uy, hx, hy)
    && (let q := fin g.w (g.px + g.a * g.ux) (g.py + g.a * g.uy) g.hx g.hy
        chain l q.1 q.2.1 q.2.2.1 q.2.2.2 (sx + g.ux) (sy + g.uy) e)

theorem chain_spec (m : Nat) (X Y HX HY SX SY : Int) (l : List Seg) : ∀ x y hx hy sx sy,
    chain l x y hx hy sx sy (X, Y, HX, HY, SX, SY) = true →
    ev (l.flatMap (segW m)) (x + m * sx) (y + m * sy) hx hy = l.flatMap (segE m)
    ∧ fin (l.flatMap (segW m)) (x + m * sx) (y + m * sy) hx hy = (X + m * SX, Y + m * SY, HX, HY) := by
  induction l with
  | nil =>
    intro x y hx hy sx sy h
    simp [chain] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | cons g l ih =>
    intro x y hx hy sx sy h
    simp only [chain, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h
    obtain ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hV⟩, hr⟩ := h
    have hV' : ∀ x y, fin V x y g.hx g.hy = (x + g.ux, y + g.uy, g.hx, g.hy) := by
      intro x y
      have := fin_shift V 0 0 g.hx g.hy x y
      rw [hV] at this
      simp only [Int.zero_add] at this
      rw [this, Int.add_comm x, Int.add_comm y]
    have h1 := reps_ev g.ux g.uy g.hx g.hy hV' (g.a + m) (g.px + m * g.sx) (g.py + m * g.sy)
    have ex : g.px + m * g.sx + ((g.a + m : Nat) : Int) * g.ux
        = (g.px + g.a * g.ux) + m * (g.sx + g.ux) := by
      simp only [Int.natCast_add, Int.add_mul, Int.mul_add]; omega
    have ey : g.py + m * g.sy + ((g.a + m : Nat) : Int) * g.uy
        = (g.py + g.a * g.uy) + m * (g.sy + g.uy) := by
      simp only [Int.natCast_add, Int.add_mul, Int.mul_add]; omega
    have h2 := ih _ _ _ _ _ _ hr
    simp only [List.flatMap_cons, segW, List.append_assoc]
    rw [ev_append, fin_append, h1.1, h1.2]
    simp only [ex, ey]
    rw [ev_append, fin_append, ev_shift, fin_shift]
    refine ⟨?_, h2.2⟩
    simp only [segE, List.append_assoc]
    congr 1
    · congr 1; funext j
      rw [Seg.evV, List.map_map]; congr 1; funext e
      simp only [Function.comp, sh]
      congr 1
      · omega
      · congr 1; omega
    · congr 1
      · rw [ev_shift]; rfl
      · exact h2.1

/-! ## Partner squares: the next double lap copies the previous one, square by square -/

/-- fold map in one coordinate, with cuts `lo` and `hi` -/
def fo (lo hi v : Int) : Int := if v < lo then v + 4 else if v < hi then v else v - 4

def okc (lo hi c s : Int) : Bool :=
  decide ((s = -4 ∧ c < lo) ∨ (s = 0 ∧ lo + 4 ≤ c ∧ c < hi - 4) ∨ (s = 4 ∧ hi ≤ c))

theorem okc_spec {lo hi c s : Int} (hl : lo + 8 ≤ hi) (h : okc lo hi c s = true) (m : Nat) (v : Int) :
    c + ((m + 1 : Nat) : Int) * s = v ↔ c + (m : Int) * s = fo lo hi v := by
  simp only [okc, decide_eq_true_eq] at h
  unfold fo
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> (repeat' split) <;> omega

def okr (lo hi c s u : Int) (a : Nat) : Bool :=
  decide ((u = -4 ∧ s = 0 ∧ lo ≤ c ∧ c < hi - 4 ∧ c - 4 * a < lo)
    ∨ (u = -4 ∧ s = 4 ∧ hi ≤ c + 4 ∧ c + 4 - 4 * a < hi ∧ lo ≤ c - 4 * a)
    ∨ (u = 4 ∧ s = 0 ∧ lo + 4 ≤ c ∧ c < hi ∧ hi ≤ c + 4 * a)
    ∨ (u = 4 ∧ s = -4 ∧ c - 4 < lo ∧ lo ≤ c - 4 + 4 * a ∧ c + 4 * a < hi))

def side (lo hi s u v : Int) : Bool :=
  if u = -4 then (if s = 0 then decide (lo ≤ v) else decide (hi ≤ v))
  else (if s = 0 then decide (v < hi) else decide (v < lo))

theorem okr_true {lo hi c s u : Int} {a : Nat} (hl : lo + 8 ≤ hi) (h : okr lo hi c s u a = true) (m : Nat) (v : Int)
    (hs : side lo hi s u v = true) :
    (∀ j : Nat, j < a + m → (c + (((m + 1 : Nat) : Int) * s + j * u) = v ↔ c + ((m : Int) * s + j * u) = fo lo hi v))
    ∧ c + (((m + 1 : Nat) : Int) * s + ((a + m : Nat) : Int) * u) ≠ v := by
  simp only [okr, decide_eq_true_eq] at h
  unfold fo
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;>
    simp [side] at hs <;> refine ⟨fun j hj => ?_, ?_⟩ <;> (repeat' split) <;> omega

theorem okr_false {lo hi c s u : Int} {a : Nat} (hl : lo + 8 ≤ hi) (h : okr lo hi c s u a = true) (m : Nat) (v : Int)
    (hs : side lo hi s u v = false) :
    (∀ j : Nat, j < a + m → (c + (((m + 1 : Nat) : Int) * s + ((j + 1 : Nat) : Int) * u) = v
        ↔ c + ((m : Int) * s + j * u) = fo lo hi v))
    ∧ c + (((m + 1 : Nat) : Int) * s + ((0 : Nat) : Int) * u) ≠ v := by
  simp only [okr, decide_eq_true_eq] at h
  unfold fo
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;>
    simp [side] at hs <;> refine ⟨fun j hj => ?_, ?_⟩ <;> (repeat' split) <;> omega

theorem vl_congr (l : List Ev) (u v u' v' a c a' c' : Int)
    (h : ∀ e ∈ l, (e.1 + u = a ∧ e.2.1 + v = c) ↔ (e.1 + u' = a' ∧ e.2.1 + v' = c')) :
    vl (l.map (sh u v)) a c = vl (l.map (sh u' v')) a' c' := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have h0 := h e (List.mem_cons_self ..)
    have h1 := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    simp only [List.map_cons, sh, vl_cons]
    by_cases hz : e.1 + u = a ∧ e.2.1 + v = c
    · rw [if_pos hz, if_pos (h0.1 hz)]; exact congrArg _ h1
    · rw [if_neg hz, if_neg (fun h' => hz (h0.2 h'))]; exact h1

theorem vl_nil (l : List Ev) (u v a c : Int) (h : ∀ e ∈ l, ¬ (e.1 + u = a ∧ e.2.1 + v = c)) :
    vl (l.map (sh u v)) a c = [] := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons, sh, vl_cons]
    rw [if_neg (h e (List.mem_cons_self ..))]
    exact ih fun e' he' => h e' (List.mem_cons_of_mem _ he')

theorem vl_flatMap {α} (l : List α) (f : α → List Ev) (a c) :
    vl (l.flatMap f) a c = l.flatMap fun x => vl (f x) a c := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, vl_append, ih, List.flatMap_cons]

theorem flatMap_congr' {α β} (l : List α) (f g : α → List β) (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x (List.mem_cons_self ..),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

def fx : Int → Int := fo (-12) 15
def fy : Int → Int := fo (-25) 9

def segOK (g : Seg) : Bool :=
  g.evW.all (fun e => okc (-12) 15 e.1 (g.sx + g.ux) && okc (-25) 9 e.2.1 (g.sy + g.uy))
  && ((g.uy == 0 && g.evV.all fun e => okr (-12) 15 e.1 g.sx g.ux g.a && okc (-25) 9 e.2.1 g.sy)
    || (g.ux == 0 && g.evV.all fun e => okc (-12) 15 e.1 g.sx && okr (-25) 9 e.2.1 g.sy g.uy g.a))

theorem seg_partner (g : Seg) (h : segOK g = true) (m : Nat) (a c : Int) :
    vl (segE (m + 1) g) a c = vl (segE m g) (fx a) (fy c) := by
  simp only [segOK, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hw, hv⟩ := h
  have hW : vl (g.evW.map (sh (((m + 1 : Nat) : Int) * (g.sx + g.ux)) (((m + 1 : Nat) : Int) * (g.sy + g.uy)))) a c
      = vl (g.evW.map (sh ((m : Int) * (g.sx + g.ux)) ((m : Int) * (g.sy + g.uy)))) (fx a) (fy c) := by
    apply vl_congr
    intro e he
    have := hw e he
    exact and_congr (okc_spec (by decide) this.1 m a) (okc_spec (by decide) this.2 m c)
  unfold segE
  rw [vl_append, vl_append, hW]
  congr 1
  rw [vl_flatMap, vl_flatMap]
  have key : ((∀ j : Nat, j < g.a + m → ∀ e ∈ g.evV,
        ((e.1 + (((m + 1 : Nat) : Int) * g.sx + j * g.ux) = a ∧ e.2.1 + (((m + 1 : Nat) : Int) * g.sy + j * g.uy) = c)
          ↔ (e.1 + ((m : Int) * g.sx + j * g.ux) = fx a ∧ e.2.1 + ((m : Int) * g.sy + j * g.uy) = fy c)))
      ∧ ∀ e ∈ g.evV, ¬ (e.1 + (((m + 1 : Nat) : Int) * g.sx + ((g.a + m : Nat) : Int) * g.ux) = a
          ∧ e.2.1 + (((m + 1 : Nat) : Int) * g.sy + ((g.a + m : Nat) : Int) * g.uy) = c))
    ∨ ((∀ j : Nat, j < g.a + m → ∀ e ∈ g.evV,
        ((e.1 + (((m + 1 : Nat) : Int) * g.sx + ((j + 1 : Nat) : Int) * g.ux) = a
            ∧ e.2.1 + (((m + 1 : Nat) : Int) * g.sy + ((j + 1 : Nat) : Int) * g.uy) = c)
          ↔ (e.1 + ((m : Int) * g.sx + j * g.ux) = fx a ∧ e.2.1 + ((m : Int) * g.sy + j * g.uy) = fy c)))
      ∧ ∀ e ∈ g.evV, ¬ (e.1 + (((m + 1 : Nat) : Int) * g.sx + ((0 : Nat) : Int) * g.ux) = a
          ∧ e.2.1 + (((m + 1 : Nat) : Int) * g.sy + ((0 : Nat) : Int) * g.uy) = c)) := by
    rcases hv with ⟨h0, hv⟩ | ⟨h0, hv⟩
    · rw [h0]
      simp only [Int.mul_zero, Int.add_zero]
      cases hs : side (-12) 15 g.sx g.ux a
      · right
        exact ⟨fun j hj e he => and_congr ((okr_false (by decide) (hv e he).1 m a hs).1 j hj) (okc_spec (by decide) (hv e he).2 m c),
          fun e he h' => (okr_false (by decide) (hv e he).1 m a hs).2 h'.1⟩
      · left
        exact ⟨fun j hj e he => and_congr ((okr_true (by decide) (hv e he).1 m a hs).1 j hj) (okc_spec (by decide) (hv e he).2 m c),
          fun e he h' => (okr_true (by decide) (hv e he).1 m a hs).2 h'.1⟩
    · rw [h0]
      simp only [Int.mul_zero, Int.add_zero]
      cases hs : side (-25) 9 g.sy g.uy c
      · right
        exact ⟨fun j hj e he => and_congr (okc_spec (by decide) (hv e he).1 m a) ((okr_false (by decide) (hv e he).2 m c hs).1 j hj),
          fun e he h' => (okr_false (by decide) (hv e he).2 m c hs).2 h'.2⟩
      · left
        exact ⟨fun j hj e he => and_congr (okc_spec (by decide) (hv e he).1 m a) ((okr_true (by decide) (hv e he).2 m c hs).1 j hj),
          fun e he h' => (okr_true (by decide) (hv e he).2 m c hs).2 h'.2⟩
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [show g.a + (m + 1) = (g.a + m) + 1 from rfl, List.range_succ, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, vl_nil _ _ _ _ _ h2, List.append_nil]
    exact flatMap_congr' _ _ _ fun j hj => vl_congr _ _ _ _ _ _ _ _ _ (h1 j (List.mem_range.1 hj))
  · rw [show g.a + (m + 1) = (g.a + m) + 1 from rfl, List.range_succ_eq_map, List.flatMap_cons,
      vl_nil _ _ _ _ _ h2, List.nil_append, List.flatMap_map]
    exact flatMap_congr' _ _ _ fun j hj => vl_congr _ _ _ _ _ _ _ _ _ (h1 j (List.mem_range.1 hj))

/-- turns made at `(a, c)` during double lap `m` -/
def T (m : Nat) (a c : Int) : List Bool := vl (segs.flatMap (segE m)) a c

theorem segs_ok : segs.all segOK = true := by decide +kernel

theorem segs_chain : chain segs 33 4 1 0 4 0 (37, 4, 1, 0, 4, 0) = true := by decide +kernel

theorem partner (m : Nat) (a c : Int) : T (m + 1) a c = T m (fx a) (fy c) := by
  unfold T
  rw [vl_flatMap, vl_flatMap]
  exact flatMap_congr' _ _ _ fun g hg => seg_partner g (List.all_eq_true.1 segs_ok g hg) m a c

/-! ## The induction over double laps -/

def tm : Nat → Nat
  | 0 => 16085
  | m + 1 => tm m + (lapW m).length

def Z (m : Nat) : State := run (tm m) start

theorem run_add (n k : Nat) : ∀ s, run (n + k) s = run k (run n s) := by
  induction n with
  | zero => intro s; rw [Nat.zero_add]; rfl
  | succ n ih => intro s; rw [Nat.succ_add]; exact ih _

theorem Z_succ (m) : Z (m + 1) = run (lapW m).length (Z m) := run_add _ _ _

def Pos (m : Nat) : Prop := (Z m).x = 33 + m * 4 ∧ (Z m).y = 4 + m * 0 ∧ (Z m).dx = 1 ∧ (Z m).dy = 0

structure Inv (m : Nat) : Prop where
  pos : Pos m
  fol : foll (lapW m) (Z m)
  col : ∀ a c, (∃ k, T (m + 1 + k) a c ≠ []) → (Z (m + 1)).black a c = (Z m).black (fx a) (fy c)

theorem evZ (m) (h : Pos m) : evS (lapW m) (Z m) = segs.flatMap (segE m) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [evS, h1, h2, h3, h4]
  exact (chain_spec m _ _ _ _ _ _ segs _ _ _ _ _ _ segs_chain).1

theorem finZ (m) (h : Pos m) : finS (lapW m) (Z m) = (37 + (m : Int) * 4, 4 + (m : Int) * 0, 1, 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [finS, h1, h2, h3, h4]
  exact (chain_spec m _ _ _ _ _ _ segs _ _ _ _ _ _ segs_chain).2

theorem Inv.succ {m} (h : Inv m) : Inv (m + 1) := by
  have hg := good_of_foll _ _ h.fol
  have hp : Pos (m + 1) := by
    have := hg.2
    rw [finZ m h.pos, ← Z_succ] at this
    simp only [Prod.mk.injEq] at this
    obtain ⟨h1, h2, h3, h4⟩ := this
    refine ⟨?_, ?_, h3, h4⟩
    · rw [h1]; omega
    · rw [h2]; omega
  have hf : foll (lapW (m + 1)) (Z (m + 1)) := by
    apply foll_of_good
    intro a c
    rw [evZ _ hp]
    change good _ (T (m + 1) a c) = true
    by_cases he : T (m + 1) a c = []
    · rw [he]; rfl
    · rw [h.col a c ⟨0, he⟩, partner]
      have := (hg.1 (fx a) (fy c)).1
      rwa [evZ _ h.pos] at this
  refine ⟨hp, hf, ?_⟩
  rintro a c ⟨k, hk⟩
  have h1 := ((good_of_foll _ _ hf).1 a c).2
  rw [← Z_succ, evZ _ hp] at h1
  have h2 := (hg.1 (fx a) (fy c)).2
  rw [← Z_succ, evZ _ h.pos] at h2
  rw [h1, h2, h.col a c ⟨k + 1, by rw [show m + 1 + (k + 1) = m + 1 + 1 + k by omega]; exact hk⟩]
  change par _ (T (m + 1) a c) = par _ (T m (fx a) (fy c))
  rw [partner]

/-! ## Double lap 0, checked by computation in the kernel

The board inside the window `[-64, 64) × [-64, 64)` is stored as the bits of one natural number. -/

def idx (a c : Int) : Nat := ((c + 64) * 128 + (a + 64)).toNat

def bd (N : Nat) (a c : Int) : Bool :=
  decide (-64 ≤ a ∧ a < 64 ∧ -64 ≤ c ∧ c < 64) && N.testBit (idx a c)

/-- evaluate a natural number before going on (keeps kernel terms small) -/
def force {α : Type} (n : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun m _ => k (m + 1)) n

theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by
  cases n <;> rfl

/-- headings 0,1,2,3 = north, east, south, west -/
def hdx (d : Nat) : Int := if d = 1 then 1 else if d = 3 then -1 else 0
def hdy (d : Nat) : Int := if d = 0 then 1 else if d = 2 then -1 else 0

structure Rel (N p d : Nat) (s : State) : Prop where
  b : ∀ a c, s.black a c = bd N a c
  x : s.x = (p % 128 : Nat) - 64
  y : s.y = (p / 128 : Nat) - 64
  hd : d < 4
  dx : s.dx = hdx d
  dy : s.dy = hdy d

def inside (p : Nat) : Bool :=
  Nat.ble 128 p && (Nat.ble p 16255 && (Nat.ble 1 (p % 128) && Nat.ble (p % 128) 126))

def nd (b : Bool) (d : Nat) : Nat := (d + cond b 3 1) % 4
/-- index after one move with heading `d`; the four offsets +128, +1, -128, -1 are packed in one number -/
def np (p d : Nat) : Nat := p + (Nat.shiftRight 17045717760 (9 * d)) % 512 - 128
def bit (N p : Nat) : Bool := Nat.beq (Nat.shiftRight N p % 2) 1

theorem bit_eq (N p) : bit N p = N.testBit p := by
  have h : N.testBit p = decide (N / 2 ^ p % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  rw [h, bit, show Nat.shiftRight N p = N >>> p from rfl, Nat.shiftRight_eq_div_pow]
  rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]

theorem inside_iff {p} : inside p = true → 128 ≤ p ∧ p ≤ 16255 ∧ 1 ≤ p % 128 ∧ p % 128 ≤ 126 := by
  simp only [inside, Bool.and_eq_true, Nat.ble_eq]; exact id

theorem idx_self {p : Nat} : idx ((p % 128 : Nat) - 64) ((p / 128 : Nat) - 64) = p := by
  unfold idx; omega

theorem Rel.read {N p d s} (h : Rel N p d s) (hp : inside p = true) : s.black s.x s.y = bit N p := by
  have := inside_iff hp
  rw [h.b, h.x, h.y, bd, idx_self, bit_eq]
  have : (-64 : Int) ≤ (p % 128 : Nat) - 64 ∧ ((p % 128 : Nat) : Int) - 64 < 64
      ∧ (-64 : Int) ≤ (p / 128 : Nat) - 64 ∧ ((p / 128 : Nat) : Int) - 64 < 64 := by omega
  rw [decide_eq_true this, Bool.true_and]

theorem Rel.step {N p d s} (h : Rel N p d s) (hp : inside p = true) :
    Rel (Nat.xor N (2 ^ p)) (np p (nd (bit N p) d)) (nd (bit N p) d) (step s) := by
  have hr := h.read hp
  have hi := inside_iff hp
  have hd := h.hd
  have hd4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  have e0 : Nat.shiftRight 17045717760 (9 * 0) % 512 = 256 := by decide
  have e1 : Nat.shiftRight 17045717760 (9 * 1) % 512 = 129 := by decide
  have e2 : Nat.shiftRight 17045717760 (9 * 2) % 512 = 0 := by decide
  have e3 : Nat.shiftRight 17045717760 (9 * 3) % 512 = 127 := by decide
  refine ⟨fun a c => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := h.b a c
    show (if a = s.x ∧ c = s.y then !(s.black s.x s.y) else s.black a c) = _
    rw [bd] at hb ⊢
    rw [show Nat.xor N (2 ^ p) = N ^^^ (2 ^ p) from rfl, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hz : a = s.x ∧ c = s.y
    · rw [if_pos hz, hr, bit_eq]
      obtain ⟨rfl, rfl⟩ := hz
      have hw : (-64 : Int) ≤ s.x ∧ s.x < 64 ∧ -64 ≤ s.y ∧ s.y < 64 := by rw [h.x, h.y]; omega
      have he : idx s.x s.y = p := by rw [h.x, h.y]; exact idx_self
      simp [hw, he]
    · rw [if_neg hz, hb]
      by_cases hw : -64 ≤ a ∧ a < 64 ∧ -64 ≤ c ∧ c < 64
      · have : ¬ p = idx a c := by
          intro he; apply hz; rw [h.x, h.y]; unfold idx at he; omega
        simp [this]
      · simp [hw]
  all_goals
    try simp only [Langton.step, hr]
    try simp only [h.x, h.y, h.dx, h.dy]
    rcases hd4 with rfl | rfl | rfl | rfl <;> cases bit N p <;>
      simp [nd, np, hdx, hdy, e0, e1, e2, e3] <;> omega

/-- run `n` steps, then ask `k` about the result -/
def sim : Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool
  | 0, N, p, d, k => k N p d
  | n + 1, N, p, d, k =>
    cond (inside p)
      (force (nd (bit N p) d) fun d' => force (np p d') fun p' => force (Nat.xor N (2 ^ p)) fun N' => sim n N' p' d' k)
      false

theorem sim_spec (k) (n : Nat) : ∀ {N p d s}, Rel N p d s → sim n N p d k = true →
    ∃ N' p' d', Rel N' p' d' (run n s) ∧ k N' p' d' = true := by
  induction n with
  | zero => intro N p d s h hk; exact ⟨N, p, d, h, hk⟩
  | succ n ih =>
    intro N p d s h hk
    simp only [sim, force_eq] at hk
    cases hp : inside p
    · rw [hp] at hk; cases hk
    · rw [hp] at hk; exact ih (h.step hp) hk

def sameB (a b : Bool) : Bool := cond a b (!b)

theorem sameB_eq {a b : Bool} : sameB a b = true → a = b := by cases a <;> cases b <;> decide

/-- follow the word `w`, recording the visited squares in `v` -/
noncomputable def simW (w : List Bool) : Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool)
    (fun N p d v k => k N p d v)
    (fun b _ ih N p d v k =>
      cond (inside p && sameB (bit N p) b)
        (force (nd b d) fun d' => force (np p d') fun p' => force (Nat.xor N (2 ^ p)) fun N' =>
          force (Nat.lor v (2 ^ p)) fun v' => ih N' p' d' v' k)
        false) w

theorem simW_nil (N p d v k) : simW [] N p d v k = k N p d v := rfl
theorem simW_cons (b w N p d v k) : simW (b :: w) N p d v k =
    cond (inside p && sameB (bit N p) b)
      (force (nd b d) fun d' => force (np p d') fun p' => force (Nat.xor N (2 ^ p)) fun N' =>
        force (Nat.lor v (2 ^ p)) fun v' => simW w N' p' d' v' k)
      false := rfl

theorem bd_lor {v p : Nat} {a c : Int} (h : bd v a c = true) : bd (Nat.lor v (2 ^ p)) a c = true := by
  rw [bd, show Nat.lor v (2 ^ p) = v ||| (2 ^ p) from rfl, Nat.testBit_or]
  simp only [bd, Bool.and_eq_true] at h
  simp [h.1, h.2]

theorem simW_spec (k) (w : List Bool) : ∀ {N p d v s}, Rel N p d s → simW w N p d v k = true →
    foll w s ∧ ∃ N' p' d' v', Rel N' p' d' (run w.length s) ∧ k N' p' d' v' = true
      ∧ (∀ a c, bd v a c = true → bd v' a c = true)
      ∧ ∀ a c, vl (evS w s) a c ≠ [] → bd v' a c = true := by
  induction w with
  | nil => intro N p d v s h hk; exact ⟨trivial, N, p, d, v, h, hk, fun _ _ => id, fun _ _ h => (h rfl).elim⟩
  | cons b w ih =>
    intro N p d v s h hk
    rw [simW_cons] at hk
    simp only [force_eq] at hk
    cases hc : (inside p && sameB (bit N p) b)
    · rw [hc] at hk; cases hk
    · rw [hc] at hk
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hp, hb⟩ := hc
      obtain rfl := sameB_eq hb
      have hr := h.read hp
      obtain ⟨hf, N', p', d', v', h1, h2, h3, h4⟩ := ih (h.step hp) hk
      refine ⟨⟨hr, hf⟩, N', p', d', v', h1, h2, fun a c ha => h3 a c (bd_lor ha), fun a c ha => ?_⟩
      rw [evS_cons _ w s hr, vl_cons] at ha
      by_cases hz : s.x = a ∧ s.y = c
      · apply h3
        obtain ⟨rfl, rfl⟩ := hz
        have hi := inside_iff hp
        have hw : (-64 : Int) ≤ s.x ∧ s.x < 64 ∧ -64 ≤ s.y ∧ s.y < 64 := by rw [h.x, h.y]; omega
        have he : idx s.x s.y = p := by rw [h.x, h.y]; exact idx_self
        rw [bd, he, show Nat.lor v (2 ^ p) = v ||| (2 ^ p) from rfl, Nat.testBit_or, Nat.testBit_two_pow]
        simp [hw]
      · rw [if_neg hz] at ha; exact h4 a c ha

/-- `Leg w`: whoever stands at board `N`, square `p`, heading `d` makes the turns `w`, reaches
`N'`, `p'`, `d'`, and visits only squares recorded in `v'` -/
def Leg (w : List Bool) (N p d v N' p' d' v' : Nat) : Prop :=
  ∀ s, Rel N p d s → foll w s ∧ Rel N' p' d' (run w.length s)
    ∧ (∀ a c, bd v a c = true → bd v' a c = true) ∧ ∀ a c, vl (evS w s) a c ≠ [] → bd v' a c = true

def isAtV (N p d v N' p' d' v' : Nat) : Bool :=
  Nat.beq N' N && (Nat.beq p' p && (Nat.beq d' d && Nat.beq v' v))

theorem Leg.of_sim {w N p d v N' p' d' v'} (hk : simW w N p d v (isAtV N' p' d' v') = true) :
    Leg w N p d v N' p' d' v' := by
  intro s h
  obtain ⟨hf, N₁, p₁, d₁, v₁, hr, h1, h2, h3⟩ := simW_spec _ _ h hk
  simp only [isAtV, Bool.and_eq_true] at h1
  obtain rfl := Nat.eq_of_beq_eq_true h1.1
  obtain rfl := Nat.eq_of_beq_eq_true h1.2.1
  obtain rfl := Nat.eq_of_beq_eq_true h1.2.2.1
  obtain rfl := Nat.eq_of_beq_eq_true h1.2.2.2
  exact ⟨hf, hr, h2, h3⟩

theorem foll_append (w₁ w₂ : List Bool) : ∀ s, foll w₁ s → foll w₂ (run w₁.length s) → foll (w₁ ++ w₂) s := by
  induction w₁ with
  | nil => intro s _ h; exact h
  | cons b w ih => intro s h1 h2; exact ⟨h1.1, ih _ h1.2 h2⟩

theorem evS_append (w₁ w₂ s) (h : foll w₁ s) :
    evS (w₁ ++ w₂) s = evS w₁ s ++ evS w₂ (run w₁.length s) := by
  have := (good_of_foll _ _ h).2
  rw [evS, ev_append]
  change _ ++ ev w₂ (finS w₁ s).1 (finS w₁ s).2.1 (finS w₁ s).2.2.1 (finS w₁ s).2.2.2 = _
  rw [← this]; rfl

theorem Leg.trans {w₁ w₂ N p d v N' p' d' v' M q e u} (h1 : Leg w₁ N p d v N' p' d' v')
    (h2 : Leg w₂ N' p' d' v' M q e u) : Leg (w₁ ++ w₂) N p d v M q e u := by
  intro s h
  obtain ⟨f1, r1, m1, z1⟩ := h1 s h
  obtain ⟨f2, r2, m2, z2⟩ := h2 _ r1
  refine ⟨foll_append _ _ _ f1 f2, by rw [List.length_append, run_add]; exact r2,
    fun a c h => m2 a c (m1 a c h), fun a c h => ?_⟩
  rw [evS_append _ _ _ f1, vl_append] at h
  by_cases h' : vl (evS w₁ s) a c = []
  · rw [h', List.nil_append] at h; exact z2 a c h
  · exact m2 a c (z1 a c h')

/-- the partners of `(a, c)` on all earlier double laps are never visited -/
def orb (v : Nat) : Nat → Int → Int → Bool
  | 0, _, _ => false
  | n + 1, a, c => !bd v (fx a) (fy c) && ((fx a == a && fy c == c) || orb v n (fx a) (fy c))

def itx : Nat → Int → Int
  | 0, a => a
  | n + 1, a => itx n (fx a)
def ity : Nat → Int → Int
  | 0, a => a
  | n + 1, a => ity n (fy a)

theorem itx_fix {a} (h : fx a = a) : ∀ k, itx k a = a
  | 0 => rfl
  | k + 1 => by rw [itx, h]; exact itx_fix h k
theorem ity_fix {a} (h : fy a = a) : ∀ k, ity k a = a
  | 0 => rfl
  | k + 1 => by rw [ity, h]; exact ity_fix h k

theorem orb_spec (v n) : ∀ a c, orb v n a c = true → ∀ k, bd v (itx (k + 1) a) (ity (k + 1) c) = false := by
  induction n with
  | zero => intro a c h; cases h
  | succ n ih =>
    intro a c h k
    simp only [orb, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    rcases h.2 with h2 | h2
    · have := h.1
      rw [itx_fix h2.1, ity_fix h2.2]; rwa [h2.1, h2.2] at this
    · cases k with
      | zero => exact h.1
      | succ k => exact ih _ _ h2 k

theorem T_iter (k : Nat) : ∀ a c, T k a c = T 0 (itx k a) (ity k c) := by
  induction k with
  | zero => intro a c; rfl
  | succ k ih => intro a c; rw [partner, ih]; rfl

/-- all squares of the window `[-68, 68)²`: the new colour equals the partner's old colour,
or no later double lap ever comes back to the square -/
def chkD (S0 S1 v : Nat) : Bool :=
  (List.range 136).all fun i => (List.range 136).all fun j =>
    (bd S1 ((i : Int) - 68) ((j : Int) - 68) == bd S0 (fx ((i : Int) - 68)) (fy ((j : Int) - 68)))
      || orb v 40 ((i : Int) - 68) ((j : Int) - 68)

theorem bd_out {N : Nat} {a c : Int} (h : ¬ (-64 ≤ a ∧ a < 64 ∧ -64 ≤ c ∧ c < 64)) : bd N a c = false := by
  simp [bd, h]

theorem chkD_spec {S0 S1 v} (h : chkD S0 S1 v = true) (a c : Int) :
    bd S1 a c = bd S0 (fx a) (fy c) ∨ ∀ k, bd v (itx (k + 1) a) (ity (k + 1) c) = false := by
  by_cases hw : -68 ≤ a ∧ a < 68 ∧ -68 ≤ c ∧ c < 68
  · have h1 := List.all_eq_true.1 h (a + 68).toNat (List.mem_range.2 (by omega))
    have h2 := List.all_eq_true.1 h1 (c + 68).toNat (List.mem_range.2 (by omega))
    rw [show (((a + 68).toNat : Nat) : Int) - 68 = a by omega,
      show (((c + 68).toNat : Nat) : Int) - 68 = c by omega] at h2
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    rcases h2 with h2 | h2
    · exact .inl h2
    · exact .inr (orb_spec _ _ _ _ h2)
  · left
    rw [bd_out (by omega), bd_out]
    unfold fx fy fo
    (repeat' split) <;> omega

def pack : List (Int × Int) → Nat
  | [] => 0
  | z :: l => Nat.lor (pack l) (2 ^ idx z.1 z.2)

theorem pack_spec (l : List (Int × Int))
    (h : l.all (fun z => decide (-64 ≤ z.1 ∧ z.1 < 64 ∧ -64 ≤ z.2 ∧ z.2 < 64)) = true) (a c : Int) :
    l.contains (a, c) = bd (pack l) a c := by
  induction l with
  | nil => simp [pack, bd]
  | cons z l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := ih h.2
    rw [List.contains_cons, ih, pack, bd, bd,
      show Nat.lor (pack l) (2 ^ idx z.1 z.2) = pack l ||| 2 ^ idx z.1 z.2 from rfl, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hw : -64 ≤ a ∧ a < 64 ∧ -64 ≤ c ∧ c < 64
    · by_cases he : (a, c) = z
      · subst he; simp [hw]
      · have : ¬ idx z.1 z.2 = idx a c := by
          intro h'; apply he; unfold idx at h'
          have : a = z.1 ∧ c = z.2 := by omega
          rw [this.1, this.2]
        have hb : ((a, c) == z) = false := by simpa using he
        simp [hw, this, hb]
    · have hb : ((a, c) == z) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; rintro rfl; exact hw h.1
      simp [hw, hb]

/-! ### Boards at intermediate times (each one is checked below, not trusted) -/

def B0 : Nat :=
  0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000200400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002300000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020008000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B1 : Nat :=
  0x60000000000000000000000000000000c33000000000000000000000000000016e4998000000000000000000000000012b1fe400000000000000000000000000a1898e000000000000000000000000002a7b3e00000000000000000000000001682c0400000000000000000000000001da09d8000000000000000000000000008e89080000000000000000000000000081145c00000000000000000000000001cd340400000000000000000000000042964120000000000000000000000000026301b80000000000000000000000000107d308000000000000000000000000011880080000000000000000000000002269c81c0000000000000000000000000216251c0000000000000000000000000130bb08000000000000000000000000018bc908000000000000000000000000022249dc00000000000000000000000017cc26b4000000000000000000000000071f24a0000000000000000000000000027a4828000000000000000000000000019e52a40000000000000000000000000200fbb40000000000000000000000000000861800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B2 : Nat :=
  0x60000000000000000000000000000000c33330000000000000000000000000016ffe49980000000000000000000000012b331fe40000000000000000000000006001898e000000000000000000000002aa007b3e000000000000000000000003e85a2c04000000000000000000000002daffc9d8000000000000000000000007023c890800000000000000000000000a8b3fb45c000000000000000000000008c802c01c000000000000000000000004a4a09d08000000000000000000000005bfe8918800000000000000000000000ee811471c00000000000000000000000f2cd34784000000000000000000000009a96417a000000000000000000000000856301b38000000000000000000000002307d318800000000000000000000000261880008000000000000000000000002469c801c0000000000000000000000031162501c00000000000000000000000fb30bb0080000000000000000000000089ebc978800000000000000000000000911e4991c000000000000000000000009083a609c000000000000000000000005f14446880000000000000000000000035b28820800000000000000000000000229332adc000000000000000000000006682420b40000000000000000000000080c0802a000000000000000000000001f3461802800000000000000000000001c664926a4000000000000000000000009ffcf3fb40000000000000000000000066618661800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B3 : Nat :=
  0x60000000000000000000000000000000c33333300000000000000000000000016ffffe499800000000000000000000012b33331fe40000000000000000000000a00001898e00000000000000000000002a00007b3e000000000000000000000168005a2c040000000000000000000001da807fc9d8000000000000000000000082003c890800000000000000000000008b201fb45c0000000000000000000001c805a2c01c0000000000000000000002a4affc9d0800000000000000000000023f23c89008000000000000000000000128b3fb441c00000000000000000000004c802c001c0000000000000000000002ca4a09d00800000000000000000000039bfe89198800000000000000000000010e8114731c000000000000000000000112cd347f840000000000000000000001da96417fa00000000000000000000000456301b33800000000000000000000004307d319880000000000000000000001c61880000800000000000000000000010469c8001c0000000000000000000001111625001c00000000000000000000013330bb0008000000000000000000000001ebc978080000000000000000000000511e49901c0000000000000000000000a083a6081c00000000000000000000000f14446808000000000000000000000115b28827880000000000000000000002a29332a91c0000000000000000000002268242009c000000000000000000000100c38c268800000000000000000000018b479e02080000000000000000000002240fff0adc0000000000000000000007f40b6d00b4000000000000000000000f1c000002a000000000000000000000103406180028000000000000000000001c66649266a40000000000000000000009fffcf3ffb40000000000000000000006666186661800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B4 : Nat :=
  0x60000000000000000000000000000000c33333300000000000000000000000016ffffffd0000000000000000000000012b333332c00000000000000000000000a00000012660000000000000000000002a0000007c90000000000000000000016800005a263800000000000000000001da80007fc3e8000000000000000000008200003c8400000000000000000000008b20001fb76000000000000000000001c80005a2c02000000000000000000002a4a807fc9d70000000000000000000023f2003c890700000000000000000000128b201fb4420000000000000000000004c805a2c002000000000000000000002ca4affc9d070000000000000000000039bf23c890070000000000000000000010e8b3fb44020000000000000000000011ec802c00020000000000000000000039ea4a09d0070000000000000000000038dbfe89199f00000000000000000000118e811473320000000000000000000011f2cd347ffa000000000000000000001cda96417ff90000000000000000000005f76301b3310000000000000000000021fd07d3199f0000000000000000000038e8188000070000000000000000000011d269c8000200000000000000000000104d16250002000000000000000000001c7b30bb0007000000000000000000000589ebc978070000000000000000000020091e499002000000000000000000003a9083a608020000000000000000000013ef14446807000000000000000000001615b2882787000000000000000000003ba29332a902000000000000000000003fa682420082000000000000000000001780c38c268700000000000000000000138b479e027f000000000000000000003e240fff0a92000000000000000000003ae40b6d000a00000000000000000000100c030c026f000000000000000000001bb4079e00270000000000000000000000800fff00a2000000000000000000005f000b6d000a000000000000000000007199986199a90000000000000000000024fff9e7ffed0000000000000000000019999e79999e0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B5 : Nat :=
  0x180000000000000000000000000000003cccccccccc0000000000000000000005bffffffff26600000000000000000004acccccccc7c90000000000000000000280000005a2638000000000000000000228000007fc3e8000000000000000000720000003c84000000000000000000007b2000001fb76000000000000000000028000005a2c02000000000000000000024a80007fc9d700000000000000000007f200003c89070000000000000000000a8b20001fb44200000000000000000008c80005a2c00200000000000000000004a4a807fc9d0700000000000000000005bf2003c890070000000000000000000ee8b201fb44020000000000000000000fec805a2c000200000000000000000005ea4affc9d00700000000000000000004dbf23c8900070000000000000000000f8e8b3fb440020000000000000000000e1ec802c00002000000000000000000041ea4a09d0007000000000000000000040dbfe891999f0000000000000000000e18e8114733320000000000000000000f9f2cd347fffa00000000000000000008cda96417fff900000000000000000009ff76301b333100000000000000000005ffd07d31999f00000000000000000004ce81880000070000000000000000000f9d269c8000020000000000000000000f84d16250000200000000000000000008c7b30bb0000700000000000000000009f89ebc97800700000000000000000005e091e499000200000000000000000004e9083a6080020000000000000000000fbef1444680070000000000000000000e615b28827807000000000000000000043a29332a9002000000000000000000047a68242008020000000000000000000e780c38c268070000000000000000000e38b479e02787000000000000000000046240fff0a902000000000000000000042e40b6d000820000000000000000000e00c030c026870000000000000000000e8b4079e0027f000000000000000000042400fff00a9200000000000000000006e400b6d0003a000000000000000000080c000000026f0000000000000000001f3400618000210000000000000000001c6666492666b600000000000000000009ffffcf3fffb40000000000000000000666661866667800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B6 : Nat :=
  0x60000000000000000000000000000000c33333333330000000000000000000016ffffffffe49980000000000000000012b333333331fe4000000000000000000a000000001898e0000000000000000002a000000007b3e000000000000000001680000005a2c04000000000000000001da8000007fc9d8000000000000000000820000003c89080000000000000000008b2000001fb45c000000000000000001c8000005a2c01c000000000000000002a4a80007fc9d080000000000000000023f200003c8900800000000000000000128b20001fb441c0000000000000000004c80005a2c001c000000000000000002ca4a807fc9d0080000000000000000039bf2003c8900080000000000000000010e8b201fb4401c0000000000000000011ec805a2c0001c0000000000000000039ea4affc9d00080000000000000000038dbf23c890000800000000000000000118e8b3fb44001c00000000000000000101ec802c00001c00000000000000000381ea4a09d0000800000000000000000380dbfe89199988000000000000000001018e811473331c00000000000000000119f2cd347fff84000000000000000001ccda96417fffa00000000000000000005ff76301b333380000000000000000021ffd07d31999880000000000000000038ce8188000000800000000000000000119d269c800001c000000000000000001184d162500001c000000000000000001cc7b30bb0000080000000000000000005f89ebc97800080000000000000000021e091e4990001c0000000000000000038e9083a608001c0000000000000000011bef14446800080000000000000000010615b28827800800000000000000000383a29332a9001c00000000000000000387a6824200801c0000000000000000010780c38c268008000000000000000001038b479e02780800000000000000000386240fff0a901c00000000000000000382e40b6d00081c000000000000000001000c030c02680800000000000000000408b4079e00278800000000000000000702400fff00a91c0000000000000000042e400b6d00009c00000000000000000e00c0030c00268800000000000000000e8b40079e00020800000000000000000424000fff000adc000000000000000006e4000b6d0000b40000000000000000080c0000000002a000000000000000001f3400061800002800000000000000001c666664926666a4000000000000000009fffffcf3ffffb40000000000000000066666618666661800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B7 : Nat :=
  0x180000000000000000000000000000003cccccccccccc00000000000000000005bffffffffff266000000000000000004acccccccccc7c90000000000000000028000000005a2638000000000000000022800000007fc3e8000000000000000072000000003c840000000000000000007b200000001fb76000000000000000002800000005a2c020000000000000000024a8000007fc9d7000000000000000007f20000003c890700000000000000000a8b2000001fb442000000000000000008c8000005a2c002000000000000000004a4a80007fc9d07000000000000000005bf200003c8900700000000000000000ee8b20001fb440200000000000000000fec80005a2c0002000000000000000005ea4a807fc9d007000000000000000004dbf2003c89000700000000000000000f8e8b201fb4400200000000000000000e1ec805a2c000020000000000000000041ea4affc9d00070000000000000000040dbf23c890000700000000000000000e18e8b3fb44000200000000000000000e01ec802c00000200000000000000001401ea4a09d0000700000000000000000800dbfe8919999f000000000000000010018e811473333200000000000000001199f2cd347ffffa00000000000000001cccda96417ffff9000000000000000005fff76301b33331000000000000000021fffd07d319999f000000000000000038cce8188000000700000000000000001199d269c8000002000000000000000011984d162500000200000000000000001ccc7b30bb000007000000000000000005ff89ebc9780007000000000000000021fe091e49900002000000000000000038ce9083a60800020000000000000000119bef14446800070000000000000000100615b28827800700000000000000003803a29332a9000200000000000000003807a682420080020000000000000000100780c38c268007000000000000000010038b479e02780700000000000000003806240fff0a900200000000000000003802e40b6d000802000000000000000010000c030c02680700000000000000001008b4079e00278700000000000000003802400fff00a9020000000000000000382e400b6d00008200000000000000001000c0030c0026870000000000000000108b40079e00027f00000000000000003824000fff000a9200000000000000003ae4000b6d00000a0000000000000000100c00030c00026f00000000000000001bb400079e00002700000000000000000080000fff0000a200000000000000005f00000b6d00000a000000000000000071999998619999a9000000000000000024fffff9e7ffffed00000000000000001999999e7999999e0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def E1 : Nat :=
  0x180000000000000000000000000000003cccccccccccccc000000000000000005bffffffffffff2660000000000000004acccccccccccc7c90000000000000002800000000005a2638000000000000002280000000007fc3e8000000000000007200000000003c8400000000000000007b20000000001fb76000000000000000280000000005a2c0200000000000000024a800000007fc9d70000000000000007f2000000003c8907000000000000000a8b200000001fb4420000000000000008c800000005a2c0020000000000000004a4a8000007fc9d070000000000000005bf20000003c89007000000000000000ee8b2000001fb4402000000000000000fec8000005a2c00020000000000000005ea4a80007fc9d0070000000000000004dbf200003c890007000000000000000f8e8b20001fb44002000000000000000e1ec80005a2c0000200000000000000041ea4a807fc9d000700000000000000040dbf2003c8900007000000000000000e18e8b201fb440002000000000000000e01ec805a2c000002000000000000000401ea4affc9d00007000000000000000400dbf23c89000007000000000000000e018e8b3fb4400002000000000000000e001ec802c00000020000000000000014001ea4a09d0000070000000000000008000dbfe89199999f00000000000000100018e811473333320000000000000011999f2cd347fffffa000000000000001ccccda96417fffff90000000000000005ffff76301b3333310000000000000021ffffd07d3199999f0000000000000038ccce8188000000070000000000000011999d269c8000000200000000000000119984d16250000002000000000000001cccc7b30bb00000070000000000000005fff89ebc978000070000000000000021ffe091e4990000020000000000000038cce9083a60800002000000000000001199bef14446800007000000000000001000615b28827800070000000000000038003a29332a9000020000000000000038007a682420080002000000000000001000780c38c268000700000000000000100038b479e02780070000000000000038006240fff0a900020000000000000038002e40b6d000800200000000000000100000c030c02680070000000000000010008b4079e00278070000000000000038002400fff00a9002000000000000003802e400b6d00008020000000000000010000c0030c0026807000000000000001008b40079e00027870000000000000038024000fff000a90200000000000000382e4000b6d0000082000000000000001000c00030c000268700000000000000108b400079e000027f0000000000000038240000fff0000a92000000000000003ae40000b6d000000a00000000000000100c000030c000026f000000000000001bb4000079e00000270000000000000000800000fff00000a2000000000000005f000000b6d000000a000000000000007199999986199999a90000000000000024ffffff9e7fffffed0000000000000019999999e79999999e0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- squares visited during double lap 0 -/
def Vis : Nat :=
  0x180000000000000000000000000000003cccccccccccccc000000000000000007fffffffffffffe660000000000000007ffffffffffffffef0000000000000003fffffffffffffbff8000000000000003f7ffffffffffffff8000000000000007ffffffffffffeffe0000000000000007f8cccccccccd8ffe0000000000000003f800000000000ffe0000000000000003f800000000000fff0000000000000007f000000000000fff000000000000000ef00000000000033e000000000000000fe00000000000003e0000000000000007800000000000007f0000000000000007c00000000000007f000000000000000fc00000000000003e000000000000000fe00000000000003e0000000000000007e00000000000007f0000000000000007c00000000000007f000000000000000fe00000000000003e000000000000000fe00000000000003e0000000000000007c00000000000007f0000000000000007c00000000000007f000000000000000fe00000000000003e000000000000000fe00000000000003e0000000000000007c00000000000007f0000000000000007c00000000000007f000000000000000fe00000000000003e000000000000000fe00000000000003e0000000000000017c00000000000007f000000000000001f800000000000007f000000000000001f000000000000003e000000000000001f800000000000007e000000000000001f800000000000007f000000000000000fe00000000000003f000000000000003fe00000000000007f000000000000003fc00000000000007f000000000000001f800000000000003e000000000000001f800000000000003e000000000000001f800000000000007f000000000000000fe00000000000007f000000000000003fe00000000000003e000000000000003fc00000000000003e000000000000001f800000000000007f000000000000001f000000000000007f000000000000003f800000000000003e000000000000003f800000000000003e000000000000001f000000000000007f000000000000001f000000000000007f000000000000003f800000000000003e000000000000003f800000000000003e000000000000001f000000000000007f000000000000001f000000000000007f000000000000003f800000000000003e000000000000003f800000000000003e000000000000001f000000000000007f000000000000001f000000000000007f000000000000003f800000000000003e000000000000003f800000000000003e000000000000001f000000000000007f000000000000001f300000000000007f000000000000003ffc000000000000fe000000000000003ffc000000000000fe000000000000001ffd9999b6d99998ff000000000000001fffffffffffffffff000000000000001fffffffffffffff7e000000000000007ffffffffffffffffe000000000000007fffffffffffffffff000000000000003dffffffffffffffff0000000000000019999999e79999999e0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def isAt (N p d : Nat) (N' p' d' : Nat) : Bool := Nat.beq N' N && (Nat.beq p' p && Nat.beq d' d)

def C1 : Nat :=
  0x60000000000000000000000000000000c33300000000000000000000000000016fffe0000000000000000000000000012b330cccccccc0000000000000000000a0001fffffff266000000000000000002a000ccccccc7c90000000000000000168000000005a26380000000000000001da800000007fc3e8000000000000000082000000003c840000000000000000008b200000001fb7600000000000000001c800000005a2c0200000000000000002a4a8000007fc9d7000000000000000023f20000003c89070000000000000000128b2000001fb442000000000000000004c8000005a2c00200000000000000002ca4a80007fc9d07000000000000000039bf200003c89007000000000000000010e8b20001fb4402000000000000000011ec80005a2c0002000000000000000039ea4a807fc9d007000000000000000038dbf2003c8900070000000000000000118e8b201fb440020000000000000000101ec805a2c000020000000000000000381ea4affc9d00070000000000000000380dbf23c890000700000000000000001018e8b3fb44000200000000000000001001ec802c00000200000000000000003801ea4a09d0000700000000000000003800dbfe8919999f000000000000000010018e811473333200000000000000001199f2cd347ffffa00000000000000001cccda96417ffff9000000000000000005fff76301b33331000000000000000021fffd07d319999f000000000000000038cce8188000000700000000000000001199d269c8000002000000000000000011984d162500000200000000000000001ccc7b30bb000007000000000000000005ff89ebc9780007000000000000000021fe091e49900002000000000000000038ce9083a60800020000000000000000119bef14446800070000000000000000100615b28827800700000000000000003803a29332a9000200000000000000003807a682420080020000000000000000100780c38c268007000000000000000010038b479e02780700000000000000003806240fff0a900200000000000000003802e40b6d000802000000000000000010000c030c02680700000000000000001008b4079e00278700000000000000003802400fff00a9020000000000000000382e400b6d00008200000000000000001000c0030c0026870000000000000000108b40079e00027f00000000000000003824000fff000a9200000000000000003ae4000b6d00000a0000000000000000100c00030c00026f00000000000000001bb400079e00002700000000000000000080000fff0000a200000000000000005f00000b6d00000a000000000000000071999998619999a9000000000000000024fffff9e7ffffed00000000000000001999999e7999999e0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U1 : Nat :=
  0x60000000000000000000000000000000e3330000000000000000000000000001f7ffe000000000000000000000000001f7ffe000000000000000000000000000ffffe00000000000000000000000000078ccc000000000000000000000000001d8000000000000000000000000000001f8000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e000000000000000000000000000000380000000000000000000000000000003c0000000000000000000000000000001c0000000000000000000000000000000c000000000000000000000000000000380000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C2 : Nat :=
  0x60000000000000000000000000000000c33333333333300000000000000000016ffffffffffe480000000000000000012b33333333331f000000000000000000a000000000018a6000000000000000002a000000000073d0000000000000000168000000005a22780000000000000001da800000007fcbf8000000000000000082000000003c8f1000000000000000008b200000001fb4600000000000000001c800000005a2c0200000000000000002a4a8000007fc9d7000000000000000023f20000003c89070000000000000000128b2000001fb442000000000000000004c8000005a2c00200000000000000002ca4a80007fc9d07000000000000000039bf200003c89007000000000000000010e8b20001fb4402000000000000000011ec80005a2c0002000000000000000039ea4a807fc9d007000000000000000038dbf2003c8900070000000000000000118e8b201fb440020000000000000000101ec805a2c000020000000000000000381ea4affc9d00070000000000000000380dbf23c890000700000000000000001018e8b3fb44000200000000000000001001ec802c00000200000000000000003801ea4a09d0000700000000000000003800dbfe8919999f000000000000000010018e811473333200000000000000001199f2cd347ffffa00000000000000001cccda96417ffff9000000000000000005fff76301b33331000000000000000021fffd07d319999f000000000000000038cce8188000000700000000000000001199d269c8000002000000000000000011984d162500000200000000000000001ccc7b30bb000007000000000000000005ff89ebc9780007000000000000000021fe091e49900002000000000000000038ce9083a60800020000000000000000119bef14446800070000000000000000100615b28827800700000000000000003803a29332a9000200000000000000003807a682420080020000000000000000100780c38c268007000000000000000010038b479e02780700000000000000003806240fff0a900200000000000000003802e40b6d000802000000000000000010000c030c02680700000000000000001008b4079e00278700000000000000003802400fff00a9020000000000000000382e400b6d00008200000000000000001000c0030c0026870000000000000000108b40079e00027f00000000000000003824000fff000a9200000000000000003ae4000b6d00000a0000000000000000100c00030c00026f00000000000000001bb400079e00002700000000000000000080000fff0000a200000000000000005f00000b6d00000a000000000000000071999998619999a9000000000000000024fffff9e7ffffed00000000000000001999999e7999999e0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U2 : Nat :=
  0x60000000000000000000000000000000e3333333333330000000000000000001f7ffffffffff78000000000000000001f7ffffffffffff000000000000000000fffffffffffeef00000000000000000078cccccccccc0fc00000000000000001d8000000000007c00000000000000001f800000000000ff00000000000000000f000000000000ff00000000000000000f0000000000003000000000000000001e000000000000000000000000000000380000000000000000000000000000003c0000000000000000000000000000001c0000000000000000000000000000000c000000000000000000000000000000380000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000003c000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C3 : Nat :=
  0x60000000000000000000000000000000c33333333333300000000000000000016ffffffffffe499800000000000000012b33333333331fe40000000000000000a00000000001898e00000000000000002a00000000007b3e000000000000000168000000005a2c040000000000000001da800000007fc9d8000000000000000082000000003c890800000000000000008b200000001fb45c0000000000000001c800000005a2c01c0000000000000002a4a8000007fc9d0800000000000000023f20000003c89008000000000000000128b2000001fb441c00000000000000004c8000005a2c001c0000000000000002ca4a80007fc9d00800000000000000039bf200003c89000800000000000000010e8b20001fb4401c00000000000000011ec80005a2c0001c00000000000000039ea4a807fc9d000800000000000000038dbf2003c8900008000000000000000118e8b201fb44001c000000000000000101ec805a2c00001c000000000000000381ea4affc9d00008000000000000000380dbf23c890000080000000000000001018e8b3fb440001c0000000000000001001ec802c000001c0000000000000003801ea4a09d0000080000000000000003800dbfe89199998800000000000000010018e8114733331c0000000000000001199f2cd347ffff840000000000000001cccda96417ffffa000000000000000005fff76301b33333800000000000000021fffd07d3199998800000000000000038cce8188000000080000000000000001199d269c8000001800000000000000011984d162500000200000000000000001ccc7b30bb000007000000000000000005ff89ebc9780007000000000000000021fe091e49900002000000000000000038ce9083a60800020000000000000000119bef14446800070000000000000000100615b28827800700000000000000003803a29332a9000200000000000000003807a682420080020000000000000000100780c38c268007000000000000000010038b479e02780700000000000000003806240fff0a900200000000000000003802e40b6d000802000000000000000010000c030c02680700000000000000001008b4079e00278700000000000000003802400fff00a9020000000000000000382e400b6d00008200000000000000001000c0030c0026870000000000000000108b40079e00027f00000000000000003824000fff000a9200000000000000003ae4000b6d00000a0000000000000000100c00030c00026f00000000000000001bb400079e00002700000000000000000080000fff0000a200000000000000005f00000b6d00000a000000000000000071999998619999a9000000000000000024fffff9e7ffffed00000000000000001999999e7999999e0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U3 : Nat :=
  0x60000000000000000000000000000000e3333333333330000000000000000001f7ffffffffff79980000000000000001f7fffffffffffffc0000000000000000fffffffffffeeffe000000000000000078cccccccccc0ffe0000000000000001d800000000000ffc0000000000000001f800000000000ff00000000000000000f000000000000ff80000000000000000f00000000000033c0000000000000001e00000000000003c000000000000000380000000000000780000000000000003c0000000000000780000000000000001c00000000000003c0000000000000000c00000000000003c000000000000000380000000000000780000000000000003c0000000000000780000000000000001e00000000000003c0000000000000001e00000000000003c0000000000000003c0000000000000780000000000000003c0000000000000780000000000000001e00000000000003c0000000000000001e00000000000003c0000000000000003c0000000000000780000000000000003c0000000000000780000000000000001e00000000000003c0000000000000001e00000000000003c0000000000000003c000000000000078000000000000000300000000000000780000000000000000000000000000003c0000000000000000000000000000003c000000000000000000000000000000300000000000000000000000000000003800000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C4 : Nat :=
  0x60000000000000000000000000000000c33333333333300000000000000000016ffffffffffe499800000000000000012b33333333331fe40000000000000000a00000000001898e00000000000000002a00000000007b3e000000000000000168000000005a2c040000000000000001da800000007fc9d8000000000000000082000000003c890800000000000000008b200000001fb45c0000000000000001c800000005a2c01c0000000000000002a4a8000007fc9d0800000000000000023f20000003c89008000000000000000128b2000001fb441c00000000000000004c8000005a2c001c0000000000000002ca4a80007fc9d00800000000000000039bf200003c89000800000000000000010e8b20001fb4401c00000000000000011ec80005a2c0001c00000000000000039ea4a807fc9d000800000000000000038dbf2003c8900008000000000000000118e8b201fb44001c000000000000000101ec805a2c00001c000000000000000381ea4affc9d00008000000000000000380dbf23c890000080000000000000001018e8b3fb440001c0000000000000001001ec802c000001c0000000000000003801ea4a09d0000080000000000000003800dbfe89199998800000000000000010018e8114733331c0000000000000001199f2cd347ffff840000000000000001cccda96417ffffa000000000000000005fff76301b33333800000000000000021fffd07d3199998800000000000000038cce8188000000080000000000000001199d269c8000001c00000000000000011984d1625000001c0000000000000001ccc7b30bb000000800000000000000005ff89ebc9780000800000000000000021fe091e49900001c00000000000000038ce9083a6080001c000000000000000119bef14446800008000000000000000100615b28827800080000000000000003803a29332a90001c0000000000000003807a68242008001c000000000000000100780c38c268000800000000000000010038b479e02780080000000000000003806240fff0a9001c0000000000000003802e40b6d000801c00000000000000010000c030c02680080000000000000001008b4079e00278080000000000000003802400fff00a901c000000000000000382e400b6d000081c0000000000000001000c0030c0026808000000000000000108b40079e00027880000000000000003824000fff000a91c0000000000000003ae4000b6d000009c000000000000000100c00030c00026880000000000000001bb400079e00002080000000000000000080000fff0000adc0000000000000005f00000b6d00000b4000000000000000719999986199802a000000000000000024fffff9e7fff00280000000000000001999999e7999b66a40000000000000000000000000003ffb40000000000000000000000000000661800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U4 : Nat :=
  0x60000000000000000000000000000000e3333333333330000000000000000001f7ffffffffff79980000000000000001f7fffffffffffffc0000000000000000fffffffffffeeffe000000000000000078cccccccccc0ffe0000000000000001d800000000000ffc0000000000000001f800000000000ff00000000000000000f000000000000ff80000000000000000f00000000000033c0000000000000001e00000000000003c000000000000000380000000000000780000000000000003c0000000000000780000000000000001c00000000000003c0000000000000000c00000000000003c000000000000000380000000000000780000000000000003c0000000000000780000000000000001e00000000000003c0000000000000001e00000000000003c0000000000000003c0000000000000780000000000000003c0000000000000780000000000000001e00000000000003c0000000000000001e00000000000003c0000000000000003c0000000000000780000000000000003c0000000000000780000000000000001e00000000000003c0000000000000001e00000000000003c0000000000000003c000000000000078000000000000000300000000000000780000000000000000000000000000003c0000000000000000000000000000003c000000000000000000000000000000300000000000000000000000000000003800000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000fc000000000000000000000000000000dc000000000000000000000000000198f00000000000000000000000000001fff80000000000000000000000000003ff7c0000000000000000000000000003ff7c0000000000000000000000000000663800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C5 : Nat :=
  0x60000000000000000000000000000000c33333333333300000000000000000016ffffffffffe499800000000000000012b33333333331fe40000000000000000a00000000001898e00000000000000002a00000000007b3e000000000000000168000000005a2c040000000000000001da800000007fc9d8000000000000000082000000003c890800000000000000008b200000001fb45c0000000000000001c800000005a2c01c0000000000000002a4a8000007fc9d0800000000000000023f20000003c89008000000000000000128b2000001fb441c00000000000000004c8000005a2c001c0000000000000002ca4a80007fc9d00800000000000000039bf200003c89000800000000000000010e8b20001fb4401c00000000000000011ec80005a2c0001c00000000000000039ea4a807fc9d000800000000000000038dbf2003c8900008000000000000000118e8b201fb44001c000000000000000101ec805a2c00001c000000000000000381ea4affc9d00008000000000000000380dbf23c890000080000000000000001018e8b3fb440001c0000000000000001001ec802c000001c0000000000000003801ea4a09d0000080000000000000003800dbfe89199998800000000000000010018e8114733331c0000000000000001199f2cd347ffff840000000000000001cccda96417ffffa000000000000000005fff76301b33333800000000000000021fffd07d3199998800000000000000038cce8188000000080000000000000001199d269c8000001c00000000000000011984d1625000001c0000000000000001ccc7b30bb000000800000000000000005ff89ebc9780000800000000000000021fe091e49900001c00000000000000038ce9083a6080001c000000000000000119bef14446800008000000000000000100615b28827800080000000000000003803a29332a90001c0000000000000003807a68242008001c000000000000000100780c38c268000800000000000000010038b479e02780080000000000000003806240fff0a9001c0000000000000003802e40b6d000801c00000000000000010000c030c02680080000000000000001008b4079e00278080000000000000003802400fff00a901c000000000000000382e400b6d000081c0000000000000001000c0030c0026808000000000000000108b40079e00027880000000000000003824000fff000a91c0000000000000003ae4000b6d000009c000000000000000100c00030c00026880000000000000001bb400079e00002080000000000000000080000fff0000adc0000000000000005f00000b6d00000b4000000000000000718000000000002a000000000000000024c0000618000002800000000000000019a666649266666a4000000000000000005ffffcf3fffffb40000000000000000046666186666661800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U5 : Nat :=
  0x60000000000000000000000000000000e3333333333330000000000000000001f7ffffffffff79980000000000000001f7fffffffffffffc0000000000000000fffffffffffeeffe000000000000000078cccccccccc0ffe0000000000000001d800000000000ffc0000000000000001f800000000000ff00000000000000000f000000000000ff80000000000000000f00000000000033c0000000000000001e00000000000003c000000000000000380000000000000780000000000000003c0000000000000780000000000000001c00000000000003c0000000000000000c00000000000003c000000000000000380000000000000780000000000000003c0000000000000780000000000000001e00000000000003c0000000000000001e00000000000003c0000000000000003c0000000000000780000000000000003c0000000000000780000000000000001e00000000000003c0000000000000001e00000000000003c0000000000000003c0000000000000780000000000000003c0000000000000780000000000000001e00000000000003c0000000000000001e00000000000003c0000000000000003c000000000000078000000000000000300000000000000780000000000000000000000000000003c0000000000000000000000000000003c000000000000000000000000000000300000000000000000000000000000003800000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c0000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000fc000000000000000000000000000000dc000000000000000001999986199998f0000000000000000003fffffffffffff8000000000000000003ffffffffffff7c000000000000000007ffffdf7fffff7c0000000000000000046666186666663800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C6 : Nat :=
  0x60000000000000000000000000000000c33333333333300000000000000000016ffffffffffe499800000000000000012b33333333331fe40000000000000000a00000000001898e00000000000000002a00000000007b3e000000000000000168000000005a2c040000000000000001da800000007fc9d8000000000000000082000000003c890800000000000000008b200000001fb45c0000000000000001c800000005a2c01c0000000000000002a4a8000007fc9d0800000000000000023f20000003c89008000000000000000128b2000001fb441c00000000000000004c8000005a2c001c0000000000000002ca4a80007fc9d00800000000000000039bf200003c89000800000000000000010e8b20001fb4401c00000000000000011ec80005a2c0001c00000000000000039ea4a807fc9d000800000000000000038dbf2003c8900008000000000000000118e8b201fb44001c000000000000000101ec805a2c00001c000000000000000381ea4affc9d00008000000000000000380dbf23c890000080000000000000001018e8b3fb440001c0000000000000001001ec802c000001c0000000000000003801ea4a09d0000080000000000000003800dbfe89199998800000000000000010018e8114733331c0000000000000001199f2cd347ffff840000000000000001cccda96417ffffa000000000000000005fff76301b33333800000000000000021fffd07d3199998800000000000000038cce8188000000080000000000000001199d269c8000001c00000000000000011984d1625000001c0000000000000001ccc7b30bb000000800000000000000005ff89ebc9780000800000000000000021fe091e49900001c00000000000000068ce9083a6080001c000000000000000c19bef14446800008000000000000000e00615b28827800080000000000000004003a29332a90001c0000000000000004007a68242008001c000000000000000e00780c38c2680008000000000000000e0038b479e02780080000000000000004006240fff0a9001c0000000000000004002e40b6d000801c000000000000000e0000c030c0268008000000000000000e008b4079e00278080000000000000004002400fff00a901c000000000000000402e400b6d000081c000000000000000e000c0030c0026808000000000000000e08b40079e00027880000000000000004024000fff000a91c00000000000000042e4000b6d000009c000000000000000e00c00030c0002688000000000000000e8b400079e00002080000000000000004240000fff0000adc0000000000000006e40000b6d00000b400000000000000080c000000000002a0000000000000001f3400006180000028000000000000001c66666649266666a40000000000000009ffffffcf3fffffb40000000000000006666666186666661800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U6 : Nat :=
  0x60000000000000000000000000000000e3333333333330000000000000000001f7ffffffffff79980000000000000001f7fffffffffffffc0000000000000000fffffffffffeeffe000000000000000078cccccccccc0ffe0000000000000001d800000000000ffc0000000000000001f800000000000ff00000000000000000f000000000000ff80000000000000000f00000000000033c0000000000000001e00000000000003c000000000000000380000000000000780000000000000003c0000000000000780000000000000001c00000000000003c0000000000000000c00000000000003c000000000000000380000000000000780000000000000003c0000000000000780000000000000001e00000000000003c0000000000000001e00000000000003c0000000000000003c0000000000000780000000000000003c0000000000000780000000000000001e00000000000003c0000000000000001e00000000000003c0000000000000003c0000000000000780000000000000003c0000000000000780000000000000001e00000000000003c0000000000000001e00000000000003c0000000000000003c000000000000078000000000000000300000000000000780000000000000000000000000000003c0000000000000000000000000000003c000000000000000000000000000000300000000000000000000000000000003800000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000007000000000000003c000000000000000f0000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f30000000000000780000000000000007fc000000000000fc0000000000000003fc000000000000dc000000000000000ffd999986199998f0000000000000001ffffffffffffffff8000000000000001fffffffffffffff7c000000000000000fffffffdf7fffff7c0000000000000006666666186666663800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C7 : Nat :=
  0x60000000000000000000000000000000c33333333333300000000000000000016ffffffffffe499800000000000000012b33333333331fe40000000000000000a00000000001898e00000000000000002a00000000007b3e000000000000000168000000005a2c040000000000000001da800000007fc9d8000000000000000082000000003c890800000000000000008b200000001fb45c0000000000000007c800000005a2c01c0000000000000005a4a8000007fc9d080000000000000005bf20000003c89008000000000000000ee8b2000001fb441c000000000000000fec8000005a2c001c0000000000000005ea4a80007fc9d0080000000000000004dbf200003c890008000000000000000f8e8b20001fb4401c000000000000000e1ec80005a2c0001c00000000000000041ea4a807fc9d000800000000000000040dbf2003c8900008000000000000000e18e8b201fb44001c000000000000000e01ec805a2c00001c000000000000000401ea4affc9d00008000000000000000400dbf23c89000008000000000000000e018e8b3fb440001c000000000000000e001ec802c000001c0000000000000004001ea4a09d0000080000000000000004000dbfe891999988000000000000000e0018e8114733331c000000000000000f999f2cd347ffff840000000000000008cccda96417ffffa00000000000000009ffff76301b3333380000000000000005ffffd07d319999880000000000000004ccce818800000008000000000000000f999d269c8000001c000000000000000f9984d1625000001c0000000000000008ccc7b30bb00000080000000000000009fff89ebc978000080000000000000005ffe091e49900001c0000000000000004cce9083a6080001c000000000000000f99bef14446800008000000000000000e00615b28827800080000000000000004003a29332a90001c0000000000000004007a68242008001c000000000000000e00780c38c2680008000000000000000e0038b479e02780080000000000000004006240fff0a9001c0000000000000004002e40b6d000801c000000000000000e0000c030c0268008000000000000000e008b4079e00278080000000000000004002400fff00a901c000000000000000402e400b6d000081c000000000000000e000c0030c0026808000000000000000e08b40079e00027880000000000000004024000fff000a91c00000000000000042e4000b6d000009c000000000000000e00c00030c0002688000000000000000e8b400079e00002080000000000000004240000fff0000adc0000000000000006e40000b6d00000b400000000000000080c000000000002a0000000000000001f3400006180000028000000000000001c66666649266666a40000000000000009ffffffcf3fffffb40000000000000006666666186666661800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U7 : Nat :=
  0x60000000000000000000000000000000e3333333333330000000000000000001f7ffffffffff79980000000000000001f7fffffffffffffc0000000000000000fffffffffffeeffe000000000000000078cccccccccc0ffe0000000000000001d800000000000ffc0000000000000001f800000000000ff00000000000000000f000000000000ff80000000000000000f00000000000033c0000000000000007e00000000000003c000000000000000780000000000000780000000000000007c000000000000078000000000000000fc00000000000003c000000000000000fe00000000000003c0000000000000007e0000000000000780000000000000007c000000000000078000000000000000fe00000000000003c000000000000000fe00000000000003c0000000000000007c0000000000000780000000000000007c000000000000078000000000000000fe00000000000003c000000000000000fe00000000000003c0000000000000007c0000000000000780000000000000007c000000000000078000000000000000fe00000000000003c000000000000000fe00000000000003c0000000000000007c00000000000007800000000000000078000000000000078000000000000000f000000000000003c000000000000000f800000000000003c000000000000000f8000000000000030000000000000000fe0000000000000380000000000000007e0000000000000780000000000000007c000000000000078000000000000000f800000000000003c000000000000000f800000000000003c000000000000000f8000000000000078000000000000000fe0000000000000780000000000000007e00000000000003c0000000000000007c00000000000003c000000000000000f8000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f30000000000000780000000000000007fc000000000000fc0000000000000003fc000000000000dc000000000000000ffd999986199998f0000000000000001ffffffffffffffff8000000000000001fffffffffffffff7c000000000000000fffffffdf7fffff7c0000000000000006666666186666663800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C8 : Nat :=
  0x180000000000000000000000000000003ccccc000000000000000000000000005bffff800000000000000000000000004acccdb3333333000000000000000000280001ffffffe499800000000000000022800033333331fe40000000000000007200000000001898e0000000000000007b200000000007b3e000000000000000280000000005a2c0400000000000000024a800000007fc9d80000000000000007f2000000003c8908000000000000000a8b200000001fb45c0000000000000008c800000005a2c01c0000000000000004a4a8000007fc9d080000000000000005bf20000003c89008000000000000000ee8b2000001fb441c000000000000000fec8000005a2c001c0000000000000005ea4a80007fc9d0080000000000000004dbf200003c890008000000000000000f8e8b20001fb4401c000000000000000e1ec80005a2c0001c00000000000000041ea4a807fc9d000800000000000000040dbf2003c8900008000000000000000e18e8b201fb44001c000000000000000e01ec805a2c00001c000000000000000401ea4affc9d00008000000000000000400dbf23c89000008000000000000000e018e8b3fb440001c000000000000000e001ec802c000001c0000000000000004001ea4a09d0000080000000000000004000dbfe891999988000000000000000e0018e8114733331c000000000000000f999f2cd347ffff840000000000000008cccda96417ffffa00000000000000009ffff76301b3333380000000000000005ffffd07d319999880000000000000004ccce818800000008000000000000000f999d269c8000001c000000000000000f9984d1625000001c0000000000000008ccc7b30bb00000080000000000000009fff89ebc978000080000000000000005ffe091e49900001c0000000000000004cce9083a6080001c000000000000000f99bef14446800008000000000000000e00615b28827800080000000000000004003a29332a90001c0000000000000004007a68242008001c000000000000000e00780c38c2680008000000000000000e0038b479e02780080000000000000004006240fff0a9001c0000000000000004002e40b6d000801c000000000000000e0000c030c0268008000000000000000e008b4079e00278080000000000000004002400fff00a901c000000000000000402e400b6d000081c000000000000000e000c0030c0026808000000000000000e08b40079e00027880000000000000004024000fff000a91c00000000000000042e4000b6d000009c000000000000000e00c00030c0002688000000000000000e8b400079e00002080000000000000004240000fff0000adc0000000000000006e40000b6d00000b400000000000000080c000000000002a0000000000000001f3400006180000028000000000000001c66666649266666a40000000000000009ffffffcf3fffffb40000000000000006666666186666661800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U8 : Nat :=
  0x180000000000000000000000000000003ccccc000000000000000000000000007fffff800000000000000000000000007fffffb33333330000000000000000003ffffffffffff79980000000000000003f7fffffffffffffc0000000000000007fffffffffffeeffe0000000000000007f8cccccccccc0ffe0000000000000003f800000000000ffc0000000000000003f800000000000ff00000000000000007f000000000000ff8000000000000000ef00000000000033c000000000000000fe00000000000003c000000000000000780000000000000780000000000000007c000000000000078000000000000000fc00000000000003c000000000000000fe00000000000003c0000000000000007e0000000000000780000000000000007c000000000000078000000000000000fe00000000000003c000000000000000fe00000000000003c0000000000000007c0000000000000780000000000000007c000000000000078000000000000000fe00000000000003c000000000000000fe00000000000003c0000000000000007c0000000000000780000000000000007c000000000000078000000000000000fe00000000000003c000000000000000fe00000000000003c0000000000000007c00000000000007800000000000000078000000000000078000000000000000f000000000000003c000000000000000f800000000000003c000000000000000f8000000000000030000000000000000fe0000000000000380000000000000007e0000000000000780000000000000007c000000000000078000000000000000f800000000000003c000000000000000f800000000000003c000000000000000f8000000000000078000000000000000fe0000000000000780000000000000007e00000000000003c0000000000000007c00000000000003c000000000000000f8000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f30000000000000780000000000000007fc000000000000fc0000000000000003fc000000000000dc000000000000000ffd999986199998f0000000000000001ffffffffffffffff8000000000000001fffffffffffffff7c000000000000000fffffffdf7fffff7c0000000000000006666666186666663800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C9 : Nat :=
  0x180000000000000000000000000000003cccccccccccccc000000000000000005bffffffffffff2000000000000000004acccccccccccc7000000000000000002800000000005a2980000000000000002280000000007fc640000000000000007200000000003c80e0000000000000007b20000000001fb3e000000000000000280000000005a2c0400000000000000024a800000007fc9d80000000000000007f2000000003c8908000000000000000a8b200000001fb45c0000000000000008c800000005a2c01c0000000000000004a4a8000007fc9d080000000000000005bf20000003c89008000000000000000ee8b2000001fb441c000000000000000fec8000005a2c001c0000000000000005ea4a80007fc9d0080000000000000004dbf200003c890008000000000000000f8e8b20001fb4401c000000000000000e1ec80005a2c0001c00000000000000041ea4a807fc9d000800000000000000040dbf2003c8900008000000000000000e18e8b201fb44001c000000000000000e01ec805a2c00001c000000000000000401ea4affc9d00008000000000000000400dbf23c89000008000000000000000e018e8b3fb440001c000000000000000e001ec802c000001c0000000000000004001ea4a09d0000080000000000000004000dbfe891999988000000000000000e0018e8114733331c000000000000000f999f2cd347ffff840000000000000008cccda96417ffffa00000000000000009ffff76301b3333380000000000000005ffffd07d319999880000000000000004ccce818800000008000000000000000f999d269c8000001c000000000000000f9984d1625000001c0000000000000008ccc7b30bb00000080000000000000009fff89ebc978000080000000000000005ffe091e49900001c0000000000000004cce9083a6080001c000000000000000f99bef14446800008000000000000000e00615b28827800080000000000000004003a29332a90001c0000000000000004007a68242008001c000000000000000e00780c38c2680008000000000000000e0038b479e02780080000000000000004006240fff0a9001c0000000000000004002e40b6d000801c000000000000000e0000c030c0268008000000000000000e008b4079e00278080000000000000004002400fff00a901c000000000000000402e400b6d000081c000000000000000e000c0030c0026808000000000000000e08b40079e00027880000000000000004024000fff000a91c00000000000000042e4000b6d000009c000000000000000e00c00030c0002688000000000000000e8b400079e00002080000000000000004240000fff0000adc0000000000000006e40000b6d00000b400000000000000080c000000000002a0000000000000001f3400006180000028000000000000001c66666649266666a40000000000000009ffffffcf3fffffb40000000000000006666666186666661800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U9 : Nat :=
  0x180000000000000000000000000000003cccccccccccccc000000000000000007fffffffffffffe000000000000000007ffffffffffffff000000000000000003fffffffffffffb980000000000000003f7fffffffffffffc0000000000000007ffffffffffffeffe0000000000000007f8cccccccccd8ffe0000000000000003f800000000000ffc0000000000000003f800000000000ff00000000000000007f000000000000ff8000000000000000ef00000000000033c000000000000000fe00000000000003c000000000000000780000000000000780000000000000007c000000000000078000000000000000fc00000000000003c000000000000000fe00000000000003c0000000000000007e0000000000000780000000000000007c000000000000078000000000000000fe00000000000003c000000000000000fe00000000000003c0000000000000007c0000000000000780000000000000007c000000000000078000000000000000fe00000000000003c000000000000000fe00000000000003c0000000000000007c0000000000000780000000000000007c000000000000078000000000000000fe00000000000003c000000000000000fe00000000000003c0000000000000007c00000000000007800000000000000078000000000000078000000000000000f000000000000003c000000000000000f800000000000003c000000000000000f8000000000000030000000000000000fe0000000000000380000000000000007e0000000000000780000000000000007c000000000000078000000000000000f800000000000003c000000000000000f800000000000003c000000000000000f8000000000000078000000000000000fe0000000000000780000000000000007e00000000000003c0000000000000007c00000000000003c000000000000000f8000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f30000000000000780000000000000007fc000000000000fc0000000000000003fc000000000000dc000000000000000ffd999986199998f0000000000000001ffffffffffffffff8000000000000001fffffffffffffff7c000000000000000fffffffdf7fffff7c0000000000000006666666186666663800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C10 : Nat :=
  0x180000000000000000000000000000003cccccccccccccc000000000000000005bffffffffffff2660000000000000004acccccccccccc7c90000000000000002800000000005a2638000000000000002280000000007fc3e8000000000000007200000000003c8400000000000000007b20000000001fb76000000000000000280000000005a2c0200000000000000024a800000007fc9d70000000000000007f2000000003c8907000000000000000a8b200000001fb4420000000000000008c800000005a2c0020000000000000004a4a8000007fc9d070000000000000005bf20000003c89007000000000000000ee8b2000001fb4402000000000000000fec8000005a2c00020000000000000005ea4a80007fc9d0070000000000000004dbf200003c890007000000000000000f8e8b20001fb44002000000000000000e1ec80005a2c0000200000000000000041ea4a807fc9d000700000000000000040dbf2003c8900007000000000000000e18e8b201fb440002000000000000000e01ec805a2c000002000000000000000401ea4affc9d00007000000000000000400dbf23c89000007000000000000000e018e8b3fb4400002000000000000000e001ec802c00000020000000000000004001ea4a09d0000070000000000000004000dbfe89199999f000000000000000e0018e81147333332000000000000000f999f2cd347fffffa0000000000000008cccda96417fffff90000000000000009ffff76301b3333310000000000000005ffffd07d3199999d0000000000000004ccce81880000000b000000000000000f999d269c8000001c000000000000000f9984d1625000001c0000000000000008ccc7b30bb00000080000000000000009fff89ebc978000080000000000000005ffe091e49900001c0000000000000004cce9083a6080001c000000000000000f99bef14446800008000000000000000e00615b28827800080000000000000004003a29332a90001c0000000000000004007a68242008001c000000000000000e00780c38c2680008000000000000000e0038b479e02780080000000000000004006240fff0a9001c0000000000000004002e40b6d000801c000000000000000e0000c030c0268008000000000000000e008b4079e00278080000000000000004002400fff00a901c000000000000000402e400b6d000081c000000000000000e000c0030c0026808000000000000000e08b40079e00027880000000000000004024000fff000a91c00000000000000042e4000b6d000009c000000000000000e00c00030c0002688000000000000000e8b400079e00002080000000000000004240000fff0000adc0000000000000006e40000b6d00000b400000000000000080c000000000002a0000000000000001f3400006180000028000000000000001c66666649266666a40000000000000009ffffffcf3fffffb40000000000000006666666186666661800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U10 : Nat :=
  0x180000000000000000000000000000003cccccccccccccc000000000000000007fffffffffffffe660000000000000007ffffffffffffffef0000000000000003fffffffffffffbff8000000000000003f7ffffffffffffff8000000000000007ffffffffffffeffe0000000000000007f8cccccccccd8ffe0000000000000003f800000000000ffe0000000000000003f800000000000fff0000000000000007f000000000000fff000000000000000ef00000000000033e000000000000000fe00000000000003e0000000000000007800000000000007f0000000000000007c00000000000007f000000000000000fc00000000000003e000000000000000fe00000000000003e0000000000000007e00000000000007f0000000000000007c00000000000007f000000000000000fe00000000000003e000000000000000fe00000000000003e0000000000000007c00000000000007f0000000000000007c00000000000007f000000000000000fe00000000000003e000000000000000fe00000000000003e0000000000000007c00000000000007f0000000000000007c00000000000007f000000000000000fe00000000000003e000000000000000fe00000000000003e0000000000000007c00000000000007f0000000000000007800000000000007f000000000000000f000000000000003e000000000000000f800000000000007e000000000000000f800000000000007f000000000000000fe00000000000003f0000000000000007e00000000000007f0000000000000007c00000000000007b000000000000000f800000000000003c000000000000000f800000000000003c000000000000000f8000000000000078000000000000000fe0000000000000780000000000000007e00000000000003c0000000000000007c00000000000003c000000000000000f8000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f00000000000000780000000000000007800000000000003c0000000000000007800000000000003c000000000000000f0000000000000078000000000000000f30000000000000780000000000000007fc000000000000fc0000000000000003fc000000000000dc000000000000000ffd999986199998f0000000000000001ffffffffffffffff8000000000000001fffffffffffffff7c000000000000000fffffffdf7fffff7c0000000000000006666666186666663800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C11 : Nat :=
  0x180000000000000000000000000000003cccccccccccccc000000000000000005bffffffffffff2660000000000000004acccccccccccc7c90000000000000002800000000005a2638000000000000002280000000007fc3e8000000000000007200000000003c8400000000000000007b20000000001fb76000000000000000280000000005a2c0200000000000000024a800000007fc9d70000000000000007f2000000003c8907000000000000000a8b200000001fb4420000000000000008c800000005a2c0020000000000000004a4a8000007fc9d070000000000000005bf20000003c89007000000000000000ee8b2000001fb4402000000000000000fec8000005a2c00020000000000000005ea4a80007fc9d0070000000000000004dbf200003c890007000000000000000f8e8b20001fb44002000000000000000e1ec80005a2c0000200000000000000041ea4a807fc9d000700000000000000040dbf2003c8900007000000000000000e18e8b201fb440002000000000000000e01ec805a2c000002000000000000000401ea4affc9d00007000000000000000400dbf23c89000007000000000000000e018e8b3fb4400002000000000000000e001ec802c00000020000000000000004001ea4a09d0000070000000000000004000dbfe89199999f000000000000000e0018e81147333332000000000000000f999f2cd347fffffa0000000000000008cccda96417fffff90000000000000009ffff76301b3333310000000000000005ffffd07d3199999f0000000000000004ccce818800000007000000000000000f999d269c80000002000000000000000f9984d162500000020000000000000008ccc7b30bb00000070000000000000009fff89ebc978000070000000000000005ffe091e4990000020000000000000004cce9083a60800002000000000000000f99bef14446800007000000000000000e00615b28827800070000000000000004003a29332a9000020000000000000004007a682420080002000000000000000e00780c38c2680007000000000000000e0038b479e02780070000000000000004006240fff0a900020000000000000004002e40b6d0008002000000000000000e0000c030c0268007000000000000000e008b4079e00278070000000000000004002400fff00a9002000000000000000402e400b6d0000802000000000000000e000c0030c0026807000000000000000e08b40079e00027870000000000000004024000fff000a90200000000000000042e4000b6d0000082000000000000000e00c00030c0002687000000000000000e8b400079e000027f0000000000000004240000fff0000a920000000000000006e40000b6d000003a00000000000000080c0000000000026f000000000000001f3400006180000027000000000000001c66666649266666ba0000000000000009ffffffcf3fffffb200000000000000066666661866666671000000000000000000000000000000350000000000000000000000000000000e0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U11 : Nat :=
  0x180000000000000000000000000000003cccccccccccccc000000000000000007fffffffffffffe660000000000000007ffffffffffffffef0000000000000003fffffffffffffbff8000000000000003f7ffffffffffffff8000000000000007ffffffffffffeffe0000000000000007f8cccccccccd8ffe0000000000000003f800000000000ffe0000000000000003f800000000000fff0000000000000007f000000000000fff000000000000000ef00000000000033e000000000000000fe00000000000003e0000000000000007800000000000007f0000000000000007c00000000000007f000000000000000fc00000000000003e000000000000000fe00000000000003e0000000000000007e00000000000007f0000000000000007c00000000000007f000000000000000fe00000000000003e000000000000000fe00000000000003e0000000000000007c00000000000007f0000000000000007c00000000000007f000000000000000fe00000000000003e000000000000000fe00000000000003e0000000000000007c00000000000007f0000000000000007c00000000000007f000000000000000fe00000000000003e000000000000000fe00000000000003e0000000000000007c00000000000007f0000000000000007800000000000007f000000000000000f000000000000003e000000000000000f800000000000007e000000000000000f800000000000007f000000000000000fe00000000000003f0000000000000007e00000000000007f0000000000000007c00000000000007f000000000000000f800000000000003e000000000000000f800000000000003e000000000000000f800000000000007f000000000000000fe00000000000007f0000000000000007e00000000000003e0000000000000007c00000000000003e000000000000000f800000000000007f000000000000000f000000000000007f0000000000000007800000000000003e0000000000000007800000000000003e000000000000000f000000000000007f000000000000000f000000000000007f0000000000000007800000000000003e0000000000000007800000000000003e000000000000000f000000000000007f000000000000000f000000000000007f0000000000000007800000000000003e0000000000000007800000000000003e000000000000000f000000000000007f000000000000000f000000000000007f0000000000000007800000000000003e0000000000000007800000000000003e000000000000000f000000000000007f000000000000000f300000000000007f0000000000000007fc000000000000fe0000000000000003fc000000000000fe000000000000000ffd999986199998ff000000000000001fffffffffffffffff000000000000001fffffffffffffff7e000000000000000fffffffdf7fffff7e0000000000000006666666186666667f000000000000000000000000000000370000000000000000000000000000000e0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C12 : Nat :=
  0x180000000000000000000000000000003cccccccccccccc000000000000000005bffffffffffff2660000000000000004acccccccccccc7c90000000000000002800000000005a2638000000000000002280000000007fc3e8000000000000007200000000003c8400000000000000007b20000000001fb76000000000000000280000000005a2c0200000000000000024a800000007fc9d70000000000000007f2000000003c8907000000000000000a8b200000001fb4420000000000000008c800000005a2c0020000000000000004a4a8000007fc9d070000000000000005bf20000003c89007000000000000000ee8b2000001fb4402000000000000000fec8000005a2c00020000000000000005ea4a80007fc9d0070000000000000004dbf200003c890007000000000000000f8e8b20001fb44002000000000000000e1ec80005a2c0000200000000000000041ea4a807fc9d000700000000000000040dbf2003c8900007000000000000000e18e8b201fb440002000000000000000e01ec805a2c000002000000000000000401ea4affc9d00007000000000000000400dbf23c89000007000000000000000e018e8b3fb4400002000000000000000e001ec802c00000020000000000000004001ea4a09d0000070000000000000004000dbfe89199999f000000000000000e0018e81147333332000000000000000f999f2cd347fffffa0000000000000008cccda96417fffff90000000000000009ffff76301b3333310000000000000005ffffd07d3199999f0000000000000004ccce818800000007000000000000000f999d269c80000002000000000000000f9984d162500000020000000000000008ccc7b30bb00000070000000000000009fff89ebc978000070000000000000005ffe091e4990000020000000000000004cce9083a60800002000000000000000f99bef14446800007000000000000000e00615b28827800070000000000000004003a29332a9000020000000000000004007a682420080002000000000000000e00780c38c2680007000000000000000e0038b479e02780070000000000000004006240fff0a900020000000000000004002e40b6d0008002000000000000000e0000c030c0268007000000000000000e008b4079e00278070000000000000004002400fff00a9002000000000000000402e400b6d0000802000000000000000e000c0030c0026807000000000000000e08b40079e00027870000000000000004024000fff000a90200000000000000042e4000b6d0000082000000000000000e00c00030c0002687000000000000000e8b400079e000027f0000000000000004240000fff0000a920000000000000006e40000b6d000000a00000000000000080c000030c000026f000000000000001f34000061e0000027000000000000001c6666663bf00000a20000000000000009ffffffbad000000a000000000000000666666616199999a900000000000000000000003e7fffffed0000000000000000000000079999999e0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U12 : Nat :=
  0x180000000000000000000000000000003cccccccccccccc000000000000000007fffffffffffffe660000000000000007ffffffffffffffef0000000000000003fffffffffffffbff8000000000000003f7ffffffffffffff8000000000000007ffffffffffffeffe0000000000000007f8cccccccccd8ffe0000000000000003f800000000000ffe0000000000000003f800000000000fff0000000000000007f000000000000fff000000000000000ef00000000000033e000000000000000fe00000000000003e0000000000000007800000000000007f0000000000000007c00000000000007f000000000000000fc00000000000003e000000000000000fe00000000000003e0000000000000007e00000000000007f0000000000000007c00000000000007f000000000000000fe00000000000003e000000000000000fe00000000000003e0000000000000007c00000000000007f0000000000000007c00000000000007f000000000000000fe00000000000003e000000000000000fe00000000000003e0000000000000007c00000000000007f0000000000000007c00000000000007f000000000000000fe00000000000003e000000000000000fe00000000000003e0000000000000007c00000000000007f0000000000000007800000000000007f000000000000000f000000000000003e000000000000000f800000000000007e000000000000000f800000000000007f000000000000000fe00000000000003f0000000000000007e00000000000007f0000000000000007c00000000000007f000000000000000f800000000000003e000000000000000f800000000000003e000000000000000f800000000000007f000000000000000fe00000000000007f0000000000000007e00000000000003e0000000000000007c00000000000003e000000000000000f800000000000007f000000000000000f000000000000007f0000000000000007800000000000003e0000000000000007800000000000003e000000000000000f000000000000007f000000000000000f000000000000007f0000000000000007800000000000003e0000000000000007800000000000003e000000000000000f000000000000007f000000000000000f000000000000007f0000000000000007800000000000003e0000000000000007800000000000003e000000000000000f000000000000007f000000000000000f000000000000007f0000000000000007800000000000003e0000000000000007800000000000003e000000000000000f000000000000007f000000000000000f300000000000007f0000000000000007fc000000000000fe0000000000000003fc000000000000fe000000000000000ffd9999b6d99998ff000000000000001fffffffffffffffff000000000000001fffffffffffffff7e000000000000000ffffffffffffffffe00000000000000066666663fffffffff00000000000000000000003fffffffff0000000000000000000000079999999e0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C13 : Nat :=
  0x180000000000000000000000000000003cccccccccccccc000000000000000005bffffffffffff2660000000000000004acccccccccccc7c90000000000000002800000000005a2638000000000000002280000000007fc3e8000000000000007200000000003c8400000000000000007b20000000001fb76000000000000000280000000005a2c0200000000000000024a800000007fc9d70000000000000007f2000000003c8907000000000000000a8b200000001fb4420000000000000008c800000005a2c0020000000000000004a4a8000007fc9d070000000000000005bf20000003c89007000000000000000ee8b2000001fb4402000000000000000fec8000005a2c00020000000000000005ea4a80007fc9d0070000000000000004dbf200003c890007000000000000000f8e8b20001fb44002000000000000000e1ec80005a2c0000200000000000000041ea4a807fc9d000700000000000000040dbf2003c8900007000000000000000e18e8b201fb440002000000000000000e01ec805a2c000002000000000000000401ea4affc9d00007000000000000000400dbf23c89000007000000000000000e018e8b3fb4400002000000000000000e001ec802c00000020000000000000004001ea4a09d0000070000000000000004000dbfe89199999f000000000000000e0018e81147333332000000000000000f999f2cd347fffffa0000000000000008cccda96417fffff90000000000000009ffff76301b3333310000000000000005ffffd07d3199999f0000000000000004ccce818800000007000000000000000f999d269c80000002000000000000000f9984d162500000020000000000000008ccc7b30bb00000070000000000000009fff89ebc978000070000000000000005ffe091e4990000020000000000000004cce9083a60800002000000000000000f99bef14446800007000000000000000e00615b28827800070000000000000004003a29332a9000020000000000000004007a682420080002000000000000000e00780c38c2680007000000000000000e0038b479e02780070000000000000004006240fff0a900020000000000000004002e40b6d0008002000000000000000e0000c030c0268007000000000000000e008b4079e00278070000000000000004002400fff00a9002000000000000000402e400b6d0000802000000000000000e000c0030c0026807000000000000000e08b40079e00027870000000000000004024000fff000a90200000000000000042e4000b6d0000082000000000000000a00c00030c000268700000000000000168b400079e000027f0000000000000038240000fff0000a92000000000000003ae40000b6d000000a00000000000000100c000030c000026f000000000000001bb4000079e00000270000000000000000800000fff00000a2000000000000005f000000b6d000000a000000000000007199999986199999a90000000000000024ffffff9e7fffffed0000000000000019999999e79999999e0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U13 : Nat :=
  0x180000000000000000000000000000003cccccccccccccc000000000000000007fffffffffffffe660000000000000007ffffffffffffffef0000000000000003fffffffffffffbff8000000000000003f7ffffffffffffff8000000000000007ffffffffffffeffe0000000000000007f8cccccccccd8ffe0000000000000003f800000000000ffe0000000000000003f800000000000fff0000000000000007f000000000000fff000000000000000ef00000000000033e000000000000000fe00000000000003e0000000000000007800000000000007f0000000000000007c00000000000007f000000000000000fc00000000000003e000000000000000fe00000000000003e0000000000000007e00000000000007f0000000000000007c00000000000007f000000000000000fe00000000000003e000000000000000fe00000000000003e0000000000000007c00000000000007f0000000000000007c00000000000007f000000000000000fe00000000000003e000000000000000fe00000000000003e0000000000000007c00000000000007f0000000000000007c00000000000007f000000000000000fe00000000000003e000000000000000fe00000000000003e0000000000000007c00000000000007f0000000000000007800000000000007f000000000000000f000000000000003e000000000000000f800000000000007e000000000000000f800000000000007f000000000000000fe00000000000003f0000000000000007e00000000000007f0000000000000007c00000000000007f000000000000000f800000000000003e000000000000000f800000000000003e000000000000000f800000000000007f000000000000000fe00000000000007f0000000000000007e00000000000003e0000000000000007c00000000000003e000000000000000f800000000000007f000000000000000f000000000000007f0000000000000007800000000000003e0000000000000007800000000000003e000000000000000f000000000000007f000000000000000f000000000000007f0000000000000007800000000000003e0000000000000007800000000000003e000000000000000f000000000000007f000000000000000f000000000000007f0000000000000007800000000000003e0000000000000007800000000000003e000000000000000f000000000000007f000000000000000f000000000000007f0000000000000007800000000000003e0000000000000007800000000000003e000000000000000f000000000000007f000000000000001f300000000000007f000000000000003ffc000000000000fe000000000000003ffc000000000000fe000000000000001ffd9999b6d99998ff000000000000001fffffffffffffffff000000000000001fffffffffffffff7e000000000000007ffffffffffffffffe000000000000007fffffffffffffffff000000000000003dffffffffffffffff0000000000000019999999e79999999e0000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-! The word of double lap 0, written out in pieces. -/

def W0 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L]

def W1 : List Bool :=
  [R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L,
   L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L]

def W2 : List Bool :=
  [L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L,
   L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, L,
   L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R]

def W3 : List Bool :=
  [L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R]

def W4 : List Bool :=
  [L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, L, L, L, R,
   R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R]

def W5 : List Bool :=
  [R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L,
   L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L,
   R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L,
   L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R]

def W6 : List Bool :=
  [R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R,
   R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, L, R, R, R, R, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, L, R, R, R, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R,
   R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R]

def W7 : List Bool :=
  [R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L,
   R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L,
   R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R,
   L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R,
   L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R]

def W8 : List Bool :=
  [L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R,
   R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L]

def W9 : List Bool :=
  [R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R,
   R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R,
   L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, L, R, R, R, R, L, L, R, L, R, R, R]

def W10 : List Bool :=
  [R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L, R,
   R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R]

def W11 : List Bool :=
  [L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L,
   R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R,
   R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, L, R, R, R, R, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L, R]

def W12 : List Bool :=
  [L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R,
   L, L, R, R, R, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L,
   L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L]

def W13 : List Bool :=
  [L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L,
   L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R,
   R, L, L, L, L, R, L, R]

def LW : List Bool :=
  W0 ++ (W1 ++ (W2 ++ (W3 ++ (W4 ++ (W5 ++ (W6 ++ (W7 ++ (W8 ++ (W9 ++ (W10 ++ (W11 ++ (W12 ++ (W13)))))))))))))

theorem hop0 : sim 2298 B0 8256 0 (isAt B1 7369 0) = true := by decide +kernel
theorem hop1 : sim 2298 B1 7369 0 (isAt B2 9806 0) = true := by decide +kernel
theorem hop2 : sim 2298 B2 9806 0 (isAt B3 5847 2) = true := by decide +kernel
theorem hop3 : sim 2298 B3 5847 2 (isAt B4 11064 0) = true := by decide +kernel
theorem hop4 : sim 2298 B4 11064 0 (isAt B5 5289 0) = true := by decide +kernel
theorem hop5 : sim 2298 B5 5289 0 (isAt B6 5724 2) = true := by decide +kernel
theorem hop6 : sim 2297 B6 5724 2 (isAt B7 8801 1) = true := by decide +kernel
theorem LW_eq : LW = lapW 0 := by decide +kernel

theorem leg0 : simW W0 B7 8801 1 0 (isAtV C1 11853 3 U1) = true := by decide +kernel
theorem leg1 : simW W1 C1 11853 3 U1 (isAtV C2 11561 3 U2) = true := by decide +kernel
theorem leg2 : simW W2 C2 11561 3 U2 (isAtV C3 7715 3 U3) = true := by decide +kernel
theorem leg3 : simW W3 C3 7715 3 U3 (isAtV C4 4145 1 U4) = true := by decide +kernel
theorem leg4 : simW W4 C4 4145 1 U4 (isAtV C5 3929 3 U5) = true := by decide +kernel
theorem leg5 : simW W5 C5 3929 3 U5 (isAtV C6 7009 3 U6) = true := by decide +kernel
theorem leg6 : simW W6 C6 7009 3 U6 (isAtV C7 10849 3 U7) = true := by decide +kernel
theorem leg7 : simW W7 C7 10849 3 U7 (isAtV C8 12107 3 U8) = true := by decide +kernel
theorem leg8 : simW W8 C8 12107 3 U8 (isAtV C9 11815 3 U9) = true := by decide +kernel
theorem leg9 : simW W9 C9 11815 3 U9 (isAtV C10 7969 1 U10) = true := by decide +kernel
theorem leg10 : simW W10 C10 7969 1 U10 (isAtV C11 3619 1 U11) = true := by decide +kernel
theorem leg11 : simW W11 C11 3619 1 U11 (isAtV C12 4163 3 U12) = true := by decide +kernel
theorem leg12 : simW W12 C12 4163 3 U12 (isAtV C13 4961 3 U13) = true := by decide +kernel
theorem leg13 : simW W13 C13 4961 3 U13 (isAtV E1 8805 1 Vis) = true := by decide +kernel

/-- double lap 0 follows the predicted word -/
theorem lap0 : Leg LW B7 8801 1 0 E1 8805 1 Vis :=
  (Leg.of_sim leg0).trans ((Leg.of_sim leg1).trans ((Leg.of_sim leg2).trans ((Leg.of_sim leg3).trans ((Leg.of_sim leg4).trans ((Leg.of_sim leg5).trans ((Leg.of_sim leg6).trans ((Leg.of_sim leg7).trans ((Leg.of_sim leg8).trans ((Leg.of_sim leg9).trans ((Leg.of_sim leg10).trans ((Leg.of_sim leg11).trans ((Leg.of_sim leg12).trans ((Leg.of_sim leg13))))))))))))))

def chkRow (S0 S1 v : Nat) (i : Nat) : Bool :=
  (List.range 136).all fun j =>
    (bd S1 ((i : Int) - 68) ((j : Int) - 68) == bd S0 (fx ((i : Int) - 68)) (fy ((j : Int) - 68)))
      || orb v 40 ((i : Int) - 68) ((j : Int) - 68)

theorem rows0 : (List.range 17).all (fun i => chkRow B7 E1 Vis (0 + i)) = true := by decide +kernel
theorem rows1 : (List.range 17).all (fun i => chkRow B7 E1 Vis (17 + i)) = true := by decide +kernel
theorem rows2 : (List.range 17).all (fun i => chkRow B7 E1 Vis (34 + i)) = true := by decide +kernel
theorem rows3 : (List.range 17).all (fun i => chkRow B7 E1 Vis (51 + i)) = true := by decide +kernel
theorem rows4 : (List.range 17).all (fun i => chkRow B7 E1 Vis (68 + i)) = true := by decide +kernel
theorem rows5 : (List.range 17).all (fun i => chkRow B7 E1 Vis (85 + i)) = true := by decide +kernel
theorem rows6 : (List.range 17).all (fun i => chkRow B7 E1 Vis (102 + i)) = true := by decide +kernel
theorem rows7 : (List.range 17).all (fun i => chkRow B7 E1 Vis (119 + i)) = true := by decide +kernel

theorem chk_all : chkD B7 E1 Vis = true := by
  rw [chkD, List.all_eq_true]
  intro i hi
  have hi := List.mem_range.1 hi
  have key : ∀ k, (List.range 17).all (fun i => chkRow B7 E1 Vis (17 * k + i)) = true → 17 * k ≤ i → i < 17 * k + 17 →
      chkRow B7 E1 Vis i = true := by
    intro k h h1 h2
    have := List.all_eq_true.1 h (i - 17 * k) (List.mem_range.2 (by omega))
    rwa [show 17 * k + (i - 17 * k) = i by omega] at this
  have : i / 17 < 8 := by omega
  rcases (by omega : i / 17 = 0 ∨ i / 17 = 1 ∨ i / 17 = 2 ∨ i / 17 = 3 ∨ i / 17 = 4 ∨ i / 17 = 5 ∨ i / 17 = 6 ∨ i / 17 = 7)
    with h | h | h | h | h | h | h | h
  · exact key 0 rows0 (by omega) (by omega)
  · exact key 1 rows1 (by omega) (by omega)
  · exact key 2 rows2 (by omega) (by omega)
  · exact key 3 rows3 (by omega) (by omega)
  · exact key 4 rows4 (by omega) (by omega)
  · exact key 5 rows5 (by omega) (by omega)
  · exact key 6 rows6 (by omega) (by omega)
  · exact key 7 rows7 (by omega) (by omega)

theorem hop {n N p d N' p' d' s} (h : Rel N p d s) (hk : sim n N p d (isAt N' p' d') = true) :
    Rel N' p' d' (run n s) := by
  obtain ⟨N₁, p₁, d₁, hr, h1⟩ := sim_spec _ _ h hk
  simp only [isAt, Bool.and_eq_true] at h1
  rw [← Nat.eq_of_beq_eq_true h1.1, ← Nat.eq_of_beq_eq_true h1.2.1, ← Nat.eq_of_beq_eq_true h1.2.2]
  exact hr

theorem pack_cells : pack cells = B0 := by decide +kernel

theorem inv0 : Inv 0 := by
  have h0 : Rel B0 8256 0 start :=
    ⟨fun a c => by rw [← pack_cells]; exact pack_spec cells (by decide +kernel) a c,
      by decide, by decide, by decide, by decide, by decide⟩
  have h1 := hop h0 hop0
  have h2 := hop h1 hop1
  have h3 := hop h2 hop2
  have h4 := hop h3 hop3
  have h5 := hop h4 hop4
  have h6 := hop h5 hop5
  have h7 := hop h6 hop6
  simp only [← run_add] at h7
  have hS : Rel B7 8801 1 (Z 0) := h7
  have hp : Pos 0 := ⟨by rw [hS.x]; decide, by rw [hS.y]; decide, by rw [hS.dx]; decide, by rw [hS.dy]; decide⟩
  obtain ⟨hf, hS', _, hv⟩ := lap0 _ hS
  rw [LW_eq] at hf hS' hv
  refine ⟨hp, hf, ?_⟩
  rintro a c ⟨k, hT⟩
  rw [Z_succ, hS'.b, hS.b]
  rcases chkD_spec chk_all a c with h1 | h1
  · exact h1
  · exfalso
    rw [T_iter, show 0 + 1 + k = k + 1 by omega] at hT
    have := hv (itx (k + 1) a) (ity (k + 1) c) (by rw [evZ 0 hp]; exact hT)
    rw [h1 k] at this; cases this

theorem inv : ∀ m, Inv m
  | 0 => inv0
  | m + 1 => (inv m).succ

/-! ## Consequences -/

theorem foll_get (w : List Bool) : ∀ s, foll w s → ∀ i (h : i < w.length),
    (run i s).black (run i s).x (run i s).y = w[i] := by
  induction w with
  | nil => intro s _ i h; cases h
  | cons b w ih =>
    intro s h i hi
    cases i with
    | zero => exact h.1
    | succ i => exact ih _ h.2 i (by simpa using hi)

theorem turn_lap (m i : Nat) (h : i < (lapW m).length) : turn (tm m + i) = (lapW m)[i] := by
  have := foll_get _ _ (inv m).fol i h
  simp only [Z, ← run_add] at this
  exact this

theorem V_length : V.length = 32 := by decide

theorem reps_length : ∀ n, (reps n).length = 32 * n
  | 0 => rfl
  | n + 1 => by rw [reps, List.length_append, reps_length n, V_length]; omega

theorem reps_get (n : Nat) (rest : List Bool) : ∀ q r, q < n → r < 32 →
    (reps n ++ rest)[32 * q + r]? = V[r]? := by
  induction n with
  | zero => intro q r h; cases h
  | succ n ih =>
    intro q r hq hr
    rw [reps, List.append_assoc]
    cases q with
    | zero => rw [List.getElem?_append_left (by rw [V_length]; omega)]; congr 1; omega
    | succ q =>
      rw [List.getElem?_append_right (by rw [V_length]; omega), V_length,
        show 32 * (q + 1) + r - 32 = 32 * q + r by omega]
      exact ih q r (by omega) hr

theorem lapW_head (m : Nat) : ∃ rest, lapW m = reps (3 + m) ++ (w0 ++ rest) := by
  refine ⟨(segs.tail).flatMap (segW m), ?_⟩
  rw [← List.append_assoc]; rfl

theorem tm_ge : ∀ m, m ≤ tm m
  | 0 => Nat.zero_le _
  | m + 1 => by
    have := tm_ge m
    obtain ⟨rest, h⟩ := lapW_head m
    have hl : (lapW m).length ≥ 32 * (3 + m) := by rw [h, List.length_append, reps_length]; omega
    rw [tm]; omega

/-- For no period `P > 0` does the sequence of turns ever become periodic. -/
theorem never_periodic (P : Nat) (hP : 0 < P) : ¬ ∃ N, ∀ t, N ≤ t → turn (t + P) = turn t := by
  rintro ⟨N, h⟩
  have h32 : ∀ q t, N ≤ t → turn (t + q * P) = turn t := by
    intro q
    induction q with
    | zero => intro t _; simp
    | succ q ih => intro t ht; rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih t ht]
  obtain ⟨rest, hw⟩ := lapW_head (N + P)
  have hm := tm_ge (N + P)
  have hlen : (lapW (N + P)).length = 32 * (3 + (N + P)) + (w0.length + rest.length) := by
    rw [hw, List.length_append, reps_length, List.length_append]
  have hw0 : 32 < w0.length := by decide +kernel
  have h1 := turn_lap (N + P) (32 * (3 + N) + 6) (by omega)
  have h2 := turn_lap (N + P) (32 * (3 + (N + P)) + 6) (by omega)
  have e1 : some (lapW (N + P))[32 * (3 + N) + 6]? = some V[6]? := by
    rw [hw, reps_get _ _ _ _ (by omega) (by decide)]
  have e2 : (lapW (N + P))[32 * (3 + (N + P)) + 6]? = w0[6]? := by
    rw [hw, List.getElem?_append_right (by rw [reps_length]; omega), reps_length,
      show 32 * (3 + (N + P)) + 6 - 32 * (3 + (N + P)) = 6 by omega,
      List.getElem?_append_left (by decide +kernel)]
  have h3 := h32 32 (tm (N + P) + (32 * (3 + N) + 6)) (by omega)
  rw [show tm (N + P) + (32 * (3 + N) + 6) + 32 * P = tm (N + P) + (32 * (3 + (N + P)) + 6) by omega,
    h1, h2] at h3
  have e1 := Option.some.inj e1
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at e1
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at e2
  rw [h3] at e2
  have : V[6]? = w0[6]? := e1.symm.trans e2
  exact absurd this (by decide +kernel)

/-- The highway is the case `P = 104`: the ant never settles into it. -/
theorem no_highway : ¬ ∃ N, ∀ t, N ≤ t → turn (t + 104) = turn t := never_periodic 104 (by decide)

theorem cells_count : cells.length = 11 ∧ cells.Nodup := by decide +kernel

end Langton

#print axioms Langton.never_periodic
#print axioms Langton.no_highway
#print axioms Langton.cells_count
