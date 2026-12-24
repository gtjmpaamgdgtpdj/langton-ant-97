/-
Langton's ant: a board with 12 black squares from which the ant never builds a highway.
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

/-- The 12 initially black squares, as (x, y); x grows to the east, y to the north. -/
def cells : List (Int × Int) :=
  [(-2, 1), (1, 9), (1, 11), (2, -3), (2, 0), (3, 12), (4, -12), (4, 11), (5, -12), (9, -2),
   (9, 4), (16, -3)]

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
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L,
   L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L,
   L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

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
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R]

def w5 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, L, R, R, R, R, L, L, R, L, R]

def w6 : List Bool :=
  [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L,
   L, L, R, L, R]

def w7 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R,
   R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R]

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
  [⟨6, w0, 1, 31, 0, 1, 0, 4⟩,
   ⟨5, w1, -32, 23, -1, 0, -4, 4⟩,
   ⟨5, w2, -32, 3, -1, 0, -4, 0⟩,
   ⟨6, w3, -23, -31, 0, -1, -4, -4⟩,
   ⟨3, w4, 7, -31, 0, -1, 0, -4⟩,
   ⟨5, w5, 33, -22, 1, 0, 4, -4⟩,
   ⟨6, w6, 33, 4, 1, 0, 4, 0⟩,
   ⟨5, w3, 25, 33, 0, 1, 4, 4⟩,
   ⟨7, w6, -1, 33, 0, 1, 0, 4⟩,
   ⟨5, w1, -34, 25, -1, 0, -4, 4⟩,
   ⟨5, w7, -34, 5, -1, 0, -4, 0⟩,
   ⟨6, w5, -25, -33, 0, -1, -4, -4⟩,
   ⟨3, w8, 5, -33, 0, -1, 0, -4⟩,
   ⟨6, w3, 35, -24, 1, 0, 4, -4⟩,
   ⟨5, w0, 35, 6, 1, 0, 4, 0⟩,
   ⟨5, w5, 27, 35, 0, 1, 4, 4⟩]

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

def fx : Int → Int := fo (-21) 13
def fy : Int → Int := fo (-13) 11

def segOK (g : Seg) : Bool :=
  g.evW.all (fun e => okc (-21) 13 e.1 (g.sx + g.ux) && okc (-13) 11 e.2.1 (g.sy + g.uy))
  && ((g.uy == 0 && g.evV.all fun e => okr (-21) 13 e.1 g.sx g.ux g.a && okc (-13) 11 e.2.1 g.sy)
    || (g.ux == 0 && g.evV.all fun e => okc (-21) 13 e.1 g.sx && okr (-13) 11 e.2.1 g.sy g.uy g.a))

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
      cases hs : side (-21) 13 g.sx g.ux a
      · right
        exact ⟨fun j hj e he => and_congr ((okr_false (by decide) (hv e he).1 m a hs).1 j hj) (okc_spec (by decide) (hv e he).2 m c),
          fun e he h' => (okr_false (by decide) (hv e he).1 m a hs).2 h'.1⟩
      · left
        exact ⟨fun j hj e he => and_congr ((okr_true (by decide) (hv e he).1 m a hs).1 j hj) (okc_spec (by decide) (hv e he).2 m c),
          fun e he h' => (okr_true (by decide) (hv e he).1 m a hs).2 h'.1⟩
    · rw [h0]
      simp only [Int.mul_zero, Int.add_zero]
      cases hs : side (-13) 11 g.sy g.uy c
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

theorem segs_chain : chain segs 1 31 0 1 0 4 (1, 35, 0, 1, 0, 4) = true := by decide +kernel

theorem partner (m : Nat) (a c : Int) : T (m + 1) a c = T m (fx a) (fy c) := by
  unfold T
  rw [vl_flatMap, vl_flatMap]
  exact flatMap_congr' _ _ _ fun g hg => seg_partner g (List.all_eq_true.1 segs_ok g hg) m a c

/-! ## The induction over double laps -/

def tm : Nat → Nat
  | 0 => 15794
  | m + 1 => tm m + (lapW m).length

def Z (m : Nat) : State := run (tm m) start

theorem run_add (n k : Nat) : ∀ s, run (n + k) s = run k (run n s) := by
  induction n with
  | zero => intro s; rw [Nat.zero_add]; rfl
  | succ n ih => intro s; rw [Nat.succ_add]; exact ih _

theorem Z_succ (m) : Z (m + 1) = run (lapW m).length (Z m) := run_add _ _ _

def Pos (m : Nat) : Prop := (Z m).x = 1 + m * 0 ∧ (Z m).y = 31 + m * 4 ∧ (Z m).dx = 0 ∧ (Z m).dy = 1

structure Inv (m : Nat) : Prop where
  pos : Pos m
  fol : foll (lapW m) (Z m)
  col : ∀ a c, (∃ k, T (m + 1 + k) a c ≠ []) → (Z (m + 1)).black a c = (Z m).black (fx a) (fy c)

theorem evZ (m) (h : Pos m) : evS (lapW m) (Z m) = segs.flatMap (segE m) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [evS, h1, h2, h3, h4]
  exact (chain_spec m _ _ _ _ _ _ segs _ _ _ _ _ _ segs_chain).1

theorem finZ (m) (h : Pos m) : finS (lapW m) (Z m) = (1 + (m : Int) * 0, 35 + (m : Int) * 4, 0, 1) := by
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
  0x8000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B1 : Nat :=
  0x1e00000000000000000000000000000c210000000000000000000000000000185b99980000000000000000000000002d80ff3800000000000000000000000025259990000000000000000000000000149c00c000000000000000000000000005f600380000000000000000000000002d002cf80000000000000000000000003b8b3010000000000000000000000000101c27600000000000000000000000001195a42000000000000000000000000039dd1170000000000000000000000000383af0d0000000000000000000000000233c488000000000000000000000000020d0812000000000000000000000000022c12310000000000000000000000000228db150000000000000000000000000204f0fe000000000000000000000000120be324000000000000000000000000010c701400000000000000000000000001bbdcde0000000000000000000000000008104e00000000000000000000000005f1894400000000000000000000000007190614000000000000000000000000024f2352000000000000000000000000019849da0000000000000000000000000000333c00000000000000000000000000030018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B2 : Nat :=
  0xc000000000000000000000000000000186619999800000000000000000000002dffffff240000000000000000000000256799998e0000000000000000000000142dc000fa0000000000000000000000057c00010000000000000000000000002d2de02dd800000000000000000000003b6440300800000000000000000000001043c0275c0000000000000000000000116f60241c0000000000000000000000390002d10800000000000000000000003898b30008000000000000000000000011e1c2741c000000000000000000000010195a461c0000000000000000000000381dd11c0800000000000000000000003983af1e0800000000000000000000002333c49e1c0000000000000000000000266d081c7c0000000000000000000000101c1236c800000000000000000000001618db15e8000000000000000000000027e4f0fdfc0000000000000000000000378be325dc00000000000000000000001d8c7013680000000000000000000000198bdcd14800000000000000000000003e24104fc400000000000000000000003ae58f52540000000000000000000000100d0f013800000000000000000000001bb73fcd100000000000000000000000008416841000000000000000000000005f0ce015b800000000000000000000007190f001680000000000000000000000243cf8054000000000000000000000001944680050000000000000000000000000e30ccd480000000000000000000000004f3fff6800000000000000000000000033cccc30000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B3 : Nat :=
  0xc000000000000000000000000000000186661999998000000000000000000002dffcfffff240000000000000000000025664999998e000000000000000000001400180000fa00000000000000000000054000000100000000000000000000002d0000002dd8000000000000000000003b5018003008000000000000000000001042dc00275c000000000000000000001167c000241c000000000000000000003902de02d108000000000000000000003896440300080000000000000000000011e43c02741c000000000000000000001016f602401c000000000000000000003810002d10080000000000000000000038098b30000800000000000000000000101e1c27401c00000000000000000000100195a4601c000000000000000000003801dd11c008000000000000000000003e183af1e0080000000000000000000023333c49e01c0000000000000000000027e6d081c61c000000000000000000001781c1236c080000000000000000000013618db15e08000000000000000000003e7e4f0fde1c000000000000000000003978be325c7c0000000000000000000010d8c70136c8000000000000000000001098bdcd15e80000000000000000000038624104fdfc00000000000000000000382e58f525dc000000000000000000001000d0f0136800000000000000000000108b73fcd14800000000000000000000382441684fc4000000000000000000003ae4ce01525400000000000000000000100d0f000138000000000000000000001bb7cf804d1000000000000000000000008446800410000000000000000000005f0f860015b8000000000000000000007193cf0001680000000000000000000024ffff800540000000000000000000001997b680005000000000000000000000000d30cccd48000000000000000000000002f3ffff680000000000000000000000003ccccc30000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B4 : Nat :=
  0xc000000000000000000000000000000186666199999980000000000000000002dfffcffffff240000000000000000002566649999998e000000000000000000140001800000fa000000000000000000054000000001000000000000000000002d000b40002dd80000000000000000003b500fc00030080000000000000000001040078000275c0000000000000000001164030000241c0000000000000000003900000002d1080000000000000000003895018003000800000000000000000011e42dc002741c00000000000000000010167c0002401c00000000000000000038102de02d100800000000000000000038096440300008000000000000000000101e43c027401c00000000000000000010016f6024001c00000000000000000038010002d10008000000000000000000380098b30000080000000000000000001001e1c274001c0000000000000000001000195a46003400000000000000000038001dd11c00400000000000000000003e6183af1e0070000000000000000000233333c49e002000000000000000000027fe6d081c602000000000000000000017f81c1236c070000000000000000000133618db15e0700000000000000000003e67e4f0fde02000000000000000000038178be325c620000000000000000000100d8c70136c7000000000000000000010098bdcd15e70000000000000000000380624104fde200000000000000000003802e58f525c2000000000000000000010000d0f0136700000000000000000001008b73fcd14d00000000000000000003802441684fc80000000000000000000382e4ce01525200000000000000000001000d0f0001310000000000000000000108b7cf804d15000000000000000000038244468004fe00000000000000000003ae4f860015240000000000000000000100d3cf00001400000000000000000001bb7fff8004de000000000000000000000845b680004e00000000000000000005f0e0000001440000000000000000000719180c000014000000000000000000024f8cc9333352000000000000000000019927f9ffffda0000000000000000000000ccc333333c00000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B5 : Nat :=
  0x30000000000000000000000000000000799999e6666666000000000000000000b7fffe7ffffff90000000000000000009599986666666380000000000000000050000b400002cf80000000000000000045000fc0000301000000000000000000e4000780000276000000000000000000f640030000024200000000000000000050000b40002d1700000000000000000049500fc0003007000000000000000000fe400780002742000000000000000000e16403000024020000000000000000004100000002d10700000000000000000040950180030007000000000000000000e1e42dc0027402000000000000000000e0167c0002400200000000000000000040102de02d100700000000000000000040096440300007000000000000000000e01e43c0274002000000000000000000e0016f6024000200000000000000000040010002d10007000000000000000000400098b3000007000000000000000000e001e1c2740002000000000000000000e000195a46000200000000000000000040001dd11c0007000000000000000000466183af1e0007000000000000000000733333c49e000200000000000000000017fe6d081c600200000000000000000087f81c1236c007000000000000000000e33618db15e0070000000000000000004667e4f0fde00200000000000000000040178be325c602000000000000000000e00d8c70136c07000000000000000000e0098bdcd15e07000000000000000000400624104fde020000000000000000004002e58f525c62000000000000000000e0000d0f0136c7000000000000000000e008b73fcd15e70000000000000000004002441684fde2000000000000000000402e4ce01525c2000000000000000000e000d0f0001367000000000000000000e08b7cf804d14d00000000000000000040244468004fc800000000000000000042e4f860015252000000000000000000e00d3cf0000131000000000000000000e8b7fff8004d1500000000000000000042445b680004fe000000000000000001ee4f8060001524000000000000000001c0d3c0f0000014000000000000000001bb7fe1f80004de0000000000000000000845a16800004e000000000000000005f0e00000000144000000000000000007191800c00000140000000000000000024f8ccc933333520000000000000000019927ff9fffffda00000000000000000000cccc3333333c00000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B6 : Nat :=
  0x3000000000000000000000000000000079999998000000000000000000000000b7ffffe200000000000000000000000095999985999999980000000000000000500000b7ffffff240000000000000000450000fd9999998e0000000000000000e4000078000000fa0000000000000000f6400030000001000000000000000000500000b400002dd80000000000000000495000fc000030080000000000000000fe4000780000275c0000000000000000e16400300000241c0000000000000000410000b40002d1080000000000000000409500fc000300080000000000000000e1e400780002741c0000000000000000e01640300002401c000000000000000040100000002d1008000000000000000040095018003000080000000000000000e01e42dc0027401c0000000000000000e00167c00024001c0000000000000000400102de02d10008000000000000000040009644030000080000000000000000e001e43c0274001c0000000000000000e00016f60240001c0000000000000000400010002d10000800000000000000004000098b300000080000000000000000e0001e1c2740001c0000000000000000e0000195a460001c0000000000000000400001dd11c0000800000000000000004666183af1e0000800000000000000007333333c49e0001c000000000000000017ffe6d081c6001c000000000000000087ff81c1236c00080000000000000000e333618db15e0008000000000000000046667e4f0fde001c0000000000000000400178be325c601c0000000000000000e000d8c70136c0080000000000000000e00098bdcd15e00800000000000000004000624104fde01c000000000000000040002e58f525c61c0000000000000000e00000d0f0136c080000000000000000e0008b73fcd15e08000000000000000040002441684fde1c00000000000000004002e4ce01525c7c0000000000000000e0000d0f000136c80000000000000000e008b7cf804d15e80000000000000000400244468004fdfc0000000000000000402e4f86001525dc0000000000000000e000d3cf000013680000000000000000e08b7fff8004d1480000000000000000402445b680004fc4000000000000000042e4f806000152540000000000000000e00d3c0f000001380000000000000000e8b7fe1f80004d10000000000000000042445a168000041000000000000000006e4f8006000015b8000000000000000080d3c00f000001680000000000000001f37fe01f800005400000000000000001c645a0168000005000000000000000009fe33330cccccd480000000000000000664ffff3ffffff6800000000000000000033333ccccccc30000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def E1 : Nat :=
  0x3000000000000000000000000000000079999999800000000000000000000000b7fffffe200000000000000000000000959999985999999998000000000000005000000b7fffffff24000000000000004500000fd99999998e00000000000000e400000780000000fa00000000000000f64000030000000100000000000000005000000b4000002dd8000000000000004950000fc00000300800000000000000fe400007800000275c00000000000000e1640003000000241c000000000000004100000b400002d108000000000000004095000fc00003000800000000000000e1e40007800002741c00000000000000e0164003000002401c000000000000004010000b40002d1008000000000000004009500fc00030000800000000000000e01e4007800027401c00000000000000e0016403000024001c00000000000000400100000002d100080000000000000040009501800300000800000000000000e001e42dc00274001c00000000000000e000167c000240001c000000000000004000102de02d1000080000000000000040000964403000000800000000000000e0001e43c02740001c00000000000000e000016f602400001c000000000000004000010002d10000080000000000000040000098b30000000800000000000000e00001e1c27400001c00000000000000e00000195a4600001c000000000000004000001dd11c0000080000000000000046666183af1e0000080000000000000073333333c49e00001c0000000000000017fffe6d081c60001c0000000000000087fff81c1236c0000800000000000000e3333618db15e0000800000000000000466667e4f0fde0001c000000000000004000178be325c6001c00000000000000e0000d8c70136c000800000000000000e000098bdcd15e00080000000000000040000624104fde001c00000000000000400002e58f525c601c00000000000000e000000d0f0136c00800000000000000e00008b73fcd15e00800000000000000400002441684fde01c0000000000000040002e4ce01525c61c00000000000000e00000d0f000136c0800000000000000e0008b7cf804d15e08000000000000004000244468004fde1c000000000000004002e4f86001525c7c00000000000000e0000d3cf0000136c800000000000000e008b7fff8004d15e8000000000000004002445b680004fdfc00000000000000402e4f8060001525dc00000000000000e000d3c0f00000136800000000000000e08b7fe1f80004d14800000000000000402445a16800004fc40000000000000042e4f800600001525400000000000000e00d3c00f00000013800000000000000e8b7fe01f800004d100000000000000042445a016800000410000000000000006e4f800060000015b80000000000000080d3c000f00000016800000000000001f37fe001f80000054000000000000001c645a0016800000050000000000000009fe333330ccccccd4800000000000000664fffff3fffffff680000000000000000333333cccccccc30000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- squares visited during double lap 0 -/
def Vis : Nat :=
  0x3000000000000000000000000000000079999999800000000000000000000000ffffffffe00000000000000000000000ffffffffd999999998000000000000007fffffffffffffffbc000000000000007efffffffffffffffe00000000000000fffffffffffffffffe00000000000000ff19999b7ffffffff8000000000000007f0000003ffffffff8000000000000007f000000199999bff800000000000000fe0000000000003ffc00000000000000fe0000000000003ffc000000000000007c0000000000000cf8000000000000007c00000000000000f800000000000000fe00000000000001fc00000000000000fe00000000000001fc000000000000007c00000000000000f8000000000000007c00000000000000f800000000000000fe00000000000001fc00000000000000fe00000000000001fc000000000000007c00000000000000f8000000000000007c00000000000000f800000000000000fe00000000000001fc00000000000000fe00000000000001fc000000000000007c00000000000000f8000000000000007c00000000000000f800000000000000fe00000000000001fc00000000000000fe00000000000001fc000000000000007c00000000000000f8000000000000007c00000000000000f800000000000000fe00000000000001fc00000000000000fe00000000000001fc000000000000007c00000000000000f8000000000000007e00000000000000f8000000000000007e00000000000001fc000000000000003f80000000000001fc00000000000000ff80000000000000f800000000000000ff00000000000000f8000000000000007e00000000000001fc000000000000007c00000000000001fc00000000000000fe00000000000000f800000000000000fe00000000000000f8000000000000007c00000000000001fc000000000000007c00000000000001fc00000000000000fe00000000000000f800000000000000fe00000000000000f8000000000000007c00000000000001fc000000000000007c00000000000001fc00000000000000fe00000000000000f800000000000000fe00000000000000f8000000000000007c00000000000001fc000000000000007c00000000000001fc00000000000000fe00000000000000f800000000000000fe00000000000001f8000000000000007c00000000000001fc000000000000007c00000000000000fc00000000000000fe00000000000000f800000000000000fe0000000000000078000000000000007c0000000000000ffc000000000000007c0000000000000fdc00000000000000fc0000000000001ff800000000000000f78000000000001ff0000000000000007fe000000000000ff0000000000000007ff1b3336ccccccff800000000000000fff7fffffffffffff800000000000001ffffffffffffffffe000000000000001ffdffffffffffffff000000000000000fffffffffffffffff800000000000000667ffffffffffffff80000000000000000333333cccccccc70000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def isAt (N p d : Nat) (N' p' d' : Nat) : Bool := Nat.beq N' N && (Nat.beq p' p && Nat.beq d' d)

def C1 : Nat :=
  0x300000000000000000000000000000007999999e666666660000000000000000b7ffffe7fffffff9000000000000000095999986666666620000000000000000500000b4000002d18000000000000000450000fc0000039e0000000000000000e4000078000002fe0000000000000000f6400030000002440000000000000000500000b400002d180000000000000000495000fc000030080000000000000000fe4000780000275c0000000000000000e16400300000241c0000000000000000410000b40002d1080000000000000000409500fc000300080000000000000000e1e400780002741c0000000000000000e01640300002401c000000000000000040100000002d1008000000000000000040095018003000080000000000000000e01e42dc0027401c0000000000000000e00167c00024001c0000000000000000400102de02d10008000000000000000040009644030000080000000000000000e001e43c0274001c0000000000000000e00016f60240001c0000000000000000400010002d10000800000000000000004000098b300000080000000000000000e0001e1c2740001c0000000000000000e0000195a460001c0000000000000000400001dd11c0000800000000000000004666183af1e0000800000000000000007333333c49e0001c000000000000000017ffe6d081c6001c000000000000000087ff81c1236c00080000000000000000e333618db15e0008000000000000000046667e4f0fde001c0000000000000000400178be325c601c0000000000000000e000d8c70136c0080000000000000000e00098bdcd15e00800000000000000004000624104fde01c000000000000000040002e58f525c61c0000000000000000e00000d0f0136c080000000000000000e0008b73fcd15e08000000000000000040002441684fde1c00000000000000004002e4ce01525c7c0000000000000000e0000d0f000136c80000000000000000e008b7cf804d15e80000000000000000400244468004fdfc0000000000000000402e4f86001525dc0000000000000000e000d3cf000013680000000000000000e08b7fff8004d1480000000000000000402445b680004fc4000000000000000042e4f806000152540000000000000000e00d3c0f000001380000000000000000e8b7fe1f80004d10000000000000000042445a168000041000000000000000006e4f8006000015b8000000000000000080d3c00f000001680000000000000001f37fe01f800005400000000000000001c645a0168000005000000000000000009fe33330cccccd480000000000000000664ffff3ffffff6800000000000000000033333ccccccc30000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U1 : Nat :=
  0x666666666000000000000000000000007ffffffff000000000000000000000003ffffffff000000000000000000000003fffffffd80000000000000000000000199999bf0000000000000000000000000000003fc000000000000000000000000000003fc000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C2 : Nat :=
  0x300000000000000000000000000000007999999e666666660000000000000000b7ffffe7fffffff9000000000000000095999986666666638000000000000000500000b4000002cf8000000000000000450000fc000003010000000000000000e4000078000002760000000000000000f6400030000002420000000000000000500000b400002d170000000000000000495000fc000030070000000000000000fe400078000027420000000000000000e1640030000024020000000000000000410000b40002d1070000000000000000409500fc000300070000000000000000e1e40078000274020000000000000000e016403000024002000000000000000040100000002d1007000000000000000040095018003000070000000000000000e01e42dc002740020000000000000000e00167c0002400020000000000000000400102de02d10007000000000000000040009644030000070000000000000000e001e43c027400020000000000000000e00016f6024000020000000000000000400010002d10000700000000000000004000098b300000070000000000000000e0001e1c274000020000000000000000e0000195a46000020000000000000000400001dd11c0000700000000000000004666183af1e0000700000000000000007333333c49e00002000000000000000017ffe6d081c60002000000000000000087ff81c1236c00070000000000000000e333618db15e0007000000000000000046667e4f0fde00020000000000000000400178be325c60020000000000000000e000d8c70136c0070000000000000000e00098bdcd15e00700000000000000004000624104fde002000000000000000040002e58f525c6020000000000000000e00000d0f0136c070000000000000000e0008b73fcd15e01000000000000000040002441684fde1600000000000000004002e4ce01525c7c0000000000000000e0000d0f000136c80000000000000000e008b7cf804d15e80000000000000000400244468004fdfc0000000000000000402e4f86001525dc0000000000000000e000d3cf000013680000000000000000e08b7fff8004d1480000000000000000402445b680004fc4000000000000000042e4f806000152540000000000000000e00d3c0f000001380000000000000000e8b7fe1f80004d10000000000000000042445a168000041000000000000000006e4f8006000015b8000000000000000080d3c00f000001680000000000000001f37fe01f800005400000000000000001c645a0168000005000000000000000009fe33330cccccd480000000000000000664ffff3ffffff6800000000000000000033333ccccccc30000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U2 : Nat :=
  0x666666666000000000000000000000007ffffffff000000000000000000000003ffffffff800000000000000000000003ffffffff80000000000000000000000199999bff000000000000000000000000000003fc000000000000000000000000000003fe000000000000000000000000000000cf0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C3 : Nat :=
  0x300000000000000000000000000000007999999e666666660000000000000000b7ffffe7fffffff9000000000000000095999986666666638000000000000000500000b4000002cf8000000000000000450000fc000003010000000000000000e4000078000002760000000000000000f6400030000002420000000000000000500000b400002d170000000000000000495000fc000030070000000000000000fe400078000027420000000000000000e1640030000024020000000000000000410000b40002d1070000000000000000409500fc000300070000000000000000e1e40078000274020000000000000000e016403000024002000000000000000040100000002d1007000000000000000040095018003000070000000000000000e01e42dc002740020000000000000000e00167c0002400020000000000000000400102de02d10007000000000000000040009644030000070000000000000000e001e43c027400020000000000000000e00016f6024000020000000000000000400010002d10000700000000000000004000098b300000070000000000000000e0001e1c274000020000000000000000e0000195a46000020000000000000000400001dd11c0000700000000000000004666183af1e0000700000000000000007333333c49e00002000000000000000017ffe6d081c60002000000000000000087ff81c1236c00070000000000000000e333618db15e0007000000000000000046667e4f0fde00020000000000000000400178be325c60020000000000000000e000d8c70136c0070000000000000000e00098bdcd15e00700000000000000004000624104fde002000000000000000040002e58f525c6020000000000000000e00000d0f0136c070000000000000000e0008b73fcd15e07000000000000000040002441684fde0200000000000000004002e4ce01525c620000000000000000e0000d0f000136c70000000000000000e008b7cf804d15e70000000000000000400244468004fde20000000000000000402e4f86001525c20000000000000000e000d3cf000013670000000000000000e08b7fff8004d14d0000000000000000402445b680004fc8000000000000000042e4f806000152520000000000000000e00d3c0f000001310000000000000000e8b7fe1f80004d15000000000000000042445a16800004fe00000000000000006e4f800600001524000000000000000080d3c00f000000140000000000000001f37fe01f800004de0000000000000001c645a0168000004e00000000000000009fe33330cccc01440000000000000000664ffff3ffff801400000000000000000033333ccccd33520000000000000000000000000001ffda0000000000000000000000000000333c00000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U3 : Nat :=
  0x666666666000000000000000000000007ffffffff000000000000000000000003ffffffff800000000000000000000003ffffffff80000000000000000000000199999bff000000000000000000000000000003fc000000000000000000000000000003fe000000000000000000000000000000cf0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f000000000000000000000000000000070000000000000000000000000000000c0000000000000000000000000000000e0000000000000000000000000000000f00000000000000000000000000000007000000000000000000000000000000fe000000000000000000000000000000fc000000000000000000000000000001fc000000000000000000000000000001fe000000000000000000000000000000fe0000000000000000000000000000ccfc0000000000000000000000000000fffc0000000000000000000000000001fffe0000000000000000000000000001ffbe0000000000000000000000000000333c00000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C4 : Nat :=
  0x300000000000000000000000000000007999999e666666660000000000000000b7ffffe7fffffff9000000000000000095999986666666638000000000000000500000b4000002cf8000000000000000450000fc000003010000000000000000e4000078000002760000000000000000f6400030000002420000000000000000500000b400002d170000000000000000495000fc000030070000000000000000fe400078000027420000000000000000e1640030000024020000000000000000410000b40002d1070000000000000000409500fc000300070000000000000000e1e40078000274020000000000000000e016403000024002000000000000000040100000002d1007000000000000000040095018003000070000000000000000e01e42dc002740020000000000000000e00167c0002400020000000000000000400102de02d10007000000000000000040009644030000070000000000000000e001e43c027400020000000000000000e00016f6024000020000000000000000400010002d10000700000000000000004000098b300000070000000000000000e0001e1c274000020000000000000000e0000195a46000020000000000000000400001dd11c0000700000000000000004666183af1e0000700000000000000007333333c49e00002000000000000000017ffe6d081c60002000000000000000087ff81c1236c00070000000000000000e333618db15e0007000000000000000046667e4f0fde00020000000000000000400178be325c60020000000000000000e000d8c70136c0070000000000000000e00098bdcd15e00700000000000000004000624104fde002000000000000000040002e58f525c6020000000000000000e00000d0f0136c070000000000000000e0008b73fcd15e07000000000000000040002441684fde0200000000000000004002e4ce01525c620000000000000000e0000d0f000136c70000000000000000e008b7cf804d15e70000000000000000400244468004fde20000000000000000402e4f86001525c20000000000000000e000d3cf000013670000000000000000e08b7fff8004d14d0000000000000000402445b680004fc8000000000000000042e4f806000152520000000000000000e00d3c0f000001310000000000000000e8b7fe1f80004d15000000000000000042445a16800004fe00000000000000006e4f800600001524000000000000000080d3c00f000000140000000000000001f37fe01f800004de0000000000000001c645a0168000004e00000000000000009ce000000000014400000000000000006518000c000000140000000000000000038cccc93333335200000000000000000127fff9ffffffda000000000000000000ccccc33333333c00000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U4 : Nat :=
  0x666666666000000000000000000000007ffffffff000000000000000000000003ffffffff800000000000000000000003ffffffff80000000000000000000000199999bff000000000000000000000000000003fc000000000000000000000000000003fe000000000000000000000000000000cf0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f000000000000000000000000000000070000000000000000000000000000000c0000000000000000000000000000000e0000000000000000000000000000000f00000000000000000000000000000007000000000000000000000000000000fe000000000000000000000000000000fc000000000000000000000000000001fc000000000000000000000000000001fe000000000000000000000000000000fe000000000000000003033330ccccccfc00000000000000000377fffffffffffc000000000000000003fffffffffffffe000000000000000001effffbffffffbe000000000000000000ccccc33333333c00000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C5 : Nat :=
  0x300000000000000000000000000000007999999e666666660000000000000000b7ffffe7fffffff9000000000000000095999986666666638000000000000000500000b4000002cf8000000000000000450000fc000003010000000000000000e4000078000002760000000000000000f6400030000002420000000000000000500000b400002d170000000000000000495000fc000030070000000000000000fe400078000027420000000000000000e1640030000024020000000000000000410000b40002d1070000000000000000409500fc000300070000000000000000e1e40078000274020000000000000000e016403000024002000000000000000040100000002d1007000000000000000040095018003000070000000000000000e01e42dc002740020000000000000000e00167c0002400020000000000000000400102de02d10007000000000000000040009644030000070000000000000000e001e43c027400020000000000000000e00016f6024000020000000000000000400010002d10000700000000000000004000098b300000070000000000000000e0001e1c274000020000000000000000e0000195a46000020000000000000000400001dd11c0000700000000000000016666183af1e0000700000000000000023333333c49e0000200000000000000027fffe6d081c6000200000000000000017fff81c1236c000700000000000000013333618db15e00070000000000000003e6667e4f0fde00020000000000000003800178be325c600200000000000000010000d8c70136c0070000000000000001000098bdcd15e00700000000000000038000624104fde002000000000000000380002e58f525c6020000000000000001000000d0f0136c07000000000000000100008b73fcd15e07000000000000000380002441684fde0200000000000000038002e4ce01525c62000000000000000100000d0f000136c700000000000000010008b7cf804d15e70000000000000003800244468004fde20000000000000003802e4f86001525c200000000000000010000d3cf000013670000000000000001008b7fff8004d14d0000000000000003802445b680004fc8000000000000000382e4f806000152520000000000000001000d3c0f00000131000000000000000108b7fe1f80004d15000000000000000382445a16800004fe0000000000000003ae4f800600001524000000000000000100d3c00f000000140000000000000001bb7fe01f800004de00000000000000000845a0168000004e0000000000000005f0e000000000014400000000000000071918000c0000001400000000000000024f8cccc93333335200000000000000019927fff9ffffffda000000000000000000ccccc33333333c00000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U5 : Nat :=
  0x666666666000000000000000000000007ffffffff000000000000000000000003ffffffff800000000000000000000003ffffffff80000000000000000000000199999bff000000000000000000000000000003fc000000000000000000000000000003fe000000000000000000000000000000cf0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000001e00000000000000f0000000000000003e00000000000001e0000000000000003f80000000000001e0000000000000001f80000000000000f0000000000000001f00000000000000f0000000000000003e00000000000001e0000000000000003c00000000000001e0000000000000001e00000000000000f0000000000000001e00000000000000f0000000000000003c00000000000001e0000000000000003c00000000000001e0000000000000001e00000000000000f0000000000000001e00000000000000f0000000000000003c00000000000001e0000000000000003c00000000000001e0000000000000001e00000000000000f0000000000000001e00000000000000f0000000000000003c00000000000001e0000000000000003c00000000000001e0000000000000001e00000000000000f0000000000000001e0000000000000070000000000000003c00000000000000c0000000000000003c00000000000000e0000000000000001e00000000000000f0000000000000001e0000000000000070000000000000003c0000000000000fe0000000000000003c0000000000000fc0000000000000001c0000000000001fc000000000000000078000000000001fe0000000000000001fe000000000000fe0000000000000007ef033330ccccccfc0000000000000007ff77fffffffffffc0000000000000003dffffffffffffffe000000000000000199effffbffffffbe000000000000000000ccccc33333333c00000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C6 : Nat :=
  0xc000000000000000000000000000000186600000000000000000000000000002dffc00000000000000000000000000025665999e666666660000000000000001400fffe7fffffff9000000000000000054019986666666638000000000000002d00000b4000002cf8000000000000003b50000fc0000030100000000000000010400007800000276000000000000000116400030000002420000000000000003900000b400002d170000000000000003895000fc0000300700000000000000011e40007800002742000000000000000101640030000024020000000000000003810000b40002d1070000000000000003809500fc00030007000000000000000101e400780002740200000000000000010016403000024002000000000000000380100000002d1007000000000000000380095018003000070000000000000001001e42dc002740020000000000000001000167c0002400020000000000000003800102de02d100070000000000000003800096440300000700000000000000010001e43c027400020000000000000001000016f6024000020000000000000003800010002d10000700000000000000038000098b30000007000000000000000100001e1c27400002000000000000000100000195a46000020000000000000003800001dd11c000070000000000000003e666183af1e0000700000000000000023333333c49e0000200000000000000027fffe6d081c6000200000000000000017fff81c1236c000700000000000000013333618db15e00070000000000000003e6667e4f0fde00020000000000000003800178be325c600200000000000000010000d8c70136c0070000000000000001000098bdcd15e00700000000000000038000624104fde002000000000000000380002e58f525c6020000000000000001000000d0f0136c07000000000000000100008b73fcd15e07000000000000000380002441684fde0200000000000000038002e4ce01525c62000000000000000100000d0f000136c700000000000000010008b7cf804d15e70000000000000003800244468004fde20000000000000003802e4f86001525c200000000000000010000d3cf000013670000000000000001008b7fff8004d14d0000000000000003802445b680004fc8000000000000000382e4f806000152520000000000000001000d3c0f00000131000000000000000108b7fe1f80004d15000000000000000382445a16800004fe0000000000000003ae4f800600001524000000000000000100d3c00f000000140000000000000001bb7fe01f800004de00000000000000000845a0168000004e0000000000000005f0e000000000014400000000000000071918000c0000001400000000000000024f8cccc93333335200000000000000019927fff9ffffffda000000000000000000ccccc33333333c00000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U6 : Nat :=
  0xc0000000000000000000000000000001c6600000000000000000000000000003effc0000000000000000000000000003effc0006666666660000000000000001fff80007ffffffff0000000000000000f1980003ffffffff8000000000000003b0000003ffffffff8000000000000003f000000199999bff0000000000000001e0000000000003fc0000000000000001e0000000000003fe0000000000000003c0000000000000cf0000000000000003c00000000000000f0000000000000001e00000000000001e0000000000000001e00000000000001e0000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e00000000000001e0000000000000001e00000000000001e0000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e00000000000001e0000000000000001e00000000000001e0000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e00000000000001e0000000000000001e00000000000001e0000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e00000000000001e0000000000000001e00000000000001e0000000000000003c00000000000000f0000000000000003e00000000000000f0000000000000003e00000000000001e0000000000000003f80000000000001e0000000000000001f80000000000000f0000000000000001f00000000000000f0000000000000003e00000000000001e0000000000000003c00000000000001e0000000000000001e00000000000000f0000000000000001e00000000000000f0000000000000003c00000000000001e0000000000000003c00000000000001e0000000000000001e00000000000000f0000000000000001e00000000000000f0000000000000003c00000000000001e0000000000000003c00000000000001e0000000000000001e00000000000000f0000000000000001e00000000000000f0000000000000003c00000000000001e0000000000000003c00000000000001e0000000000000001e00000000000000f0000000000000001e0000000000000070000000000000003c00000000000000c0000000000000003c00000000000000e0000000000000001e00000000000000f0000000000000001e0000000000000070000000000000003c0000000000000fe0000000000000003c0000000000000fc0000000000000001c0000000000001fc000000000000000078000000000001fe0000000000000001fe000000000000fe0000000000000007ef033330ccccccfc0000000000000007ff77fffffffffffc0000000000000003dffffffffffffffe000000000000000199effffbffffffbe000000000000000000ccccc33333333c00000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C7 : Nat :=
  0xc000000000000000000000000000000186666661999998000000000000000002dfffffcffffffc0000000000000000025666664999999666000000000000000140000018000003f9000000000000000054000000000006638000000000000002d00000b4000002cf8000000000000003b50000fc0000030100000000000000010400007800000276000000000000000116400030000002420000000000000003900000b400002d170000000000000003895000fc0000300700000000000000011e40007800002742000000000000000101640030000024020000000000000003810000b40002d1070000000000000003809500fc00030007000000000000000101e400780002740200000000000000010016403000024002000000000000000380100000002d1007000000000000000380095018003000070000000000000001001e42dc002740020000000000000001000167c0002400020000000000000003800102de02d100070000000000000003800096440300000700000000000000010001e43c027400020000000000000001000016f6024000020000000000000003800010002d10000700000000000000038000098b30000007000000000000000100001e1c27400002000000000000000100000195a46000020000000000000003800001dd11c000070000000000000003e666183af1e0000700000000000000023333333c49e0000200000000000000027fffe6d081c6000200000000000000017fff81c1236c000700000000000000013333618db15e00070000000000000003e6667e4f0fde00020000000000000003800178be325c600200000000000000010000d8c70136c0070000000000000001000098bdcd15e00700000000000000038000624104fde002000000000000000380002e58f525c6020000000000000001000000d0f0136c07000000000000000100008b73fcd15e07000000000000000380002441684fde0200000000000000038002e4ce01525c62000000000000000100000d0f000136c700000000000000010008b7cf804d15e70000000000000003800244468004fde20000000000000003802e4f86001525c200000000000000010000d3cf000013670000000000000001008b7fff8004d14d0000000000000003802445b680004fc8000000000000000382e4f806000152520000000000000001000d3c0f00000131000000000000000108b7fe1f80004d15000000000000000382445a16800004fe0000000000000003ae4f800600001524000000000000000100d3c00f000000140000000000000001bb7fe01f800004de00000000000000000845a0168000004e0000000000000005f0e000000000014400000000000000071918000c0000001400000000000000024f8cccc93333335200000000000000019927fff9ffffffda000000000000000000ccccc33333333c00000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U7 : Nat :=
  0xc0000000000000000000000000000001c6666661999998000000000000000003efffffeffffffc000000000000000003effffffffffffe660000000000000001ffffffffffffffff0000000000000000f1999987ffffffff8000000000000003b0000003ffffffff8000000000000003f000000199999bff0000000000000001e0000000000003fc0000000000000001e0000000000003fe0000000000000003c0000000000000cf0000000000000003c00000000000000f0000000000000001e00000000000001e0000000000000001e00000000000001e0000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e00000000000001e0000000000000001e00000000000001e0000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e00000000000001e0000000000000001e00000000000001e0000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e00000000000001e0000000000000001e00000000000001e0000000000000003c00000000000000f0000000000000003c00000000000000f0000000000000001e00000000000001e0000000000000001e00000000000001e0000000000000003c00000000000000f0000000000000003e00000000000000f0000000000000003e00000000000001e0000000000000003f80000000000001e0000000000000001f80000000000000f0000000000000001f00000000000000f0000000000000003e00000000000001e0000000000000003c00000000000001e0000000000000001e00000000000000f0000000000000001e00000000000000f0000000000000003c00000000000001e0000000000000003c00000000000001e0000000000000001e00000000000000f0000000000000001e00000000000000f0000000000000003c00000000000001e0000000000000003c00000000000001e0000000000000001e00000000000000f0000000000000001e00000000000000f0000000000000003c00000000000001e0000000000000003c00000000000001e0000000000000001e00000000000000f0000000000000001e0000000000000070000000000000003c00000000000000c0000000000000003c00000000000000e0000000000000001e00000000000000f0000000000000001e0000000000000070000000000000003c0000000000000fe0000000000000003c0000000000000fc0000000000000001c0000000000001fc000000000000000078000000000001fe0000000000000001fe000000000000fe0000000000000007ef033330ccccccfc0000000000000007ff77fffffffffffc0000000000000003dffffffffffffffe000000000000000199effffbffffffbe000000000000000000ccccc33333333c00000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C8 : Nat :=
  0xc000000000000000000000000000000186666661999999998000000000000002dfffffcffffffff240000000000000025666664999999998e000000000000001400000180000000fa00000000000000054000000000000100000000000000002d00000b4000002dd8000000000000003b50000fc0000030080000000000000010400007800000275c0000000000000011640003000000241c000000000000003900000b400002d108000000000000003895000fc0000300080000000000000011e40007800002741c0000000000000010164003000002401c000000000000003810000b40002d1008000000000000003809500fc00030000800000000000000101e4007800027401c0000000000000010016403000024001c00000000000000380100000002d1000800000000000000380095018003000008000000000000001001e42dc00274001c000000000000001000167c000240001c000000000000003800102de02d100008000000000000003800096440300000080000000000000010001e43c02740001c000000000000001000016f602400001c000000000000003800010002d10000080000000000000038000098b30000000800000000000000100001e1c27400001c00000000000000100000195a4600001c000000000000003800001dd11c000008000000000000003e666183af1e0000080000000000000023333333c49e00001c0000000000000027fffe6d081c6000340000000000000017fff81c1236c000400000000000000013333618db15e00070000000000000003e6667e4f0fde00020000000000000003800178be325c600200000000000000010000d8c70136c0070000000000000001000098bdcd15e00700000000000000038000624104fde002000000000000000380002e58f525c6020000000000000001000000d0f0136c07000000000000000100008b73fcd15e07000000000000000380002441684fde0200000000000000038002e4ce01525c62000000000000000100000d0f000136c700000000000000010008b7cf804d15e70000000000000003800244468004fde20000000000000003802e4f86001525c200000000000000010000d3cf000013670000000000000001008b7fff8004d14d0000000000000003802445b680004fc8000000000000000382e4f806000152520000000000000001000d3c0f00000131000000000000000108b7fe1f80004d15000000000000000382445a16800004fe0000000000000003ae4f800600001524000000000000000100d3c00f000000140000000000000001bb7fe01f800004de00000000000000000845a0168000004e0000000000000005f0e000000000014400000000000000071918000c0000001400000000000000024f8cccc93333335200000000000000019927fff9ffffffda000000000000000000ccccc33333333c00000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U8 : Nat :=
  0xc0000000000000000000000000000001c6666661999999998000000000000003efffffeffffffffbc000000000000003efffffffffffffffe000000000000001ffffffffffffffffe000000000000000f1999987ffffffff8000000000000003b0000003ffffffff8000000000000003f000000199999bff8000000000000001e0000000000003ffc000000000000001e0000000000003ffc000000000000003c0000000000000cf8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003e00000000000000f8000000000000003e00000000000001fc000000000000003f80000000000001fc000000000000001f80000000000000f0000000000000001f00000000000000f0000000000000003e00000000000001e0000000000000003c00000000000001e0000000000000001e00000000000000f0000000000000001e00000000000000f0000000000000003c00000000000001e0000000000000003c00000000000001e0000000000000001e00000000000000f0000000000000001e00000000000000f0000000000000003c00000000000001e0000000000000003c00000000000001e0000000000000001e00000000000000f0000000000000001e00000000000000f0000000000000003c00000000000001e0000000000000003c00000000000001e0000000000000001e00000000000000f0000000000000001e0000000000000070000000000000003c00000000000000c0000000000000003c00000000000000e0000000000000001e00000000000000f0000000000000001e0000000000000070000000000000003c0000000000000fe0000000000000003c0000000000000fc0000000000000001c0000000000001fc000000000000000078000000000001fe0000000000000001fe000000000000fe0000000000000007ef033330ccccccfc0000000000000007ff77fffffffffffc0000000000000003dffffffffffffffe000000000000000199effffbffffffbe000000000000000000ccccc33333333c00000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C9 : Nat :=
  0xc000000000000000000000000000000186666661999999998000000000000002dfffffcffffffff240000000000000025666664999999998e000000000000001400000180000000fa00000000000000054000000000000100000000000000002d00000b4000002dd8000000000000003b50000fc0000030080000000000000010400007800000275c0000000000000011640003000000241c000000000000003900000b400002d108000000000000003895000fc0000300080000000000000011e40007800002741c0000000000000010164003000002401c000000000000003810000b40002d1008000000000000003809500fc00030000800000000000000101e4007800027401c0000000000000010016403000024001c00000000000000380100000002d1000800000000000000380095018003000008000000000000001001e42dc00274001c000000000000001000167c000240001c000000000000003800102de02d100008000000000000003800096440300000080000000000000010001e43c02740001c000000000000001000016f602400001c000000000000003800010002d10000080000000000000038000098b30000000800000000000000100001e1c27400001c00000000000000100000195a4600001c000000000000003800001dd11c000008000000000000003e666183af1e0000080000000000000023333333c49e00001c0000000000000027fffe6d081c60001c0000000000000017fff81c1236c000080000000000000013333618db15e00008000000000000003e6667e4f0fde0001c000000000000003800178be325c6001c0000000000000010000d8c70136c0008000000000000001000098bdcd15e00080000000000000038000624104fde001c00000000000000380002e58f525c601c000000000000001000000d0f0136c00800000000000000100008b73fcd15e00800000000000000380002441684fde01c0000000000000038002e4ce01525c61c00000000000000100000d0f000136c080000000000000010008b7cf804d15e08000000000000003800244468004fde1c000000000000003802e4f86001525c7c0000000000000010000d3cf0000136c8000000000000001008b7fff8004d15e8000000000000003802445b680004fdfc00000000000000382e4f8060001525dc000000000000001000d3c0f00000136800000000000000108b7fe1f80004d14800000000000000382445a16800004fc4000000000000003ae4f800600001525400000000000000100d3c00f000000138000000000000001bb7fe01f800004d100000000000000000845a016800000410000000000000005f0e000000000015b80000000000000071918000c0000001680000000000000024f8cccc93333335400000000000000019927fff9ffffff85000000000000000000ccccc33333333480000000000000000000000000000076800000000000000000000000000000030000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U9 : Nat :=
  0xc0000000000000000000000000000001c6666661999999998000000000000003efffffeffffffffbc000000000000003efffffffffffffffe000000000000001ffffffffffffffffe000000000000000f1999987ffffffff8000000000000003b0000003ffffffff8000000000000003f000000199999bff8000000000000001e0000000000003ffc000000000000001e0000000000003ffc000000000000003c0000000000000cf8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003e00000000000000f8000000000000003e00000000000001fc000000000000003f80000000000001fc000000000000001f80000000000000f8000000000000001f00000000000000f8000000000000003e00000000000001fc000000000000003c00000000000001fc000000000000001e00000000000000f8000000000000001e00000000000000f8000000000000003c00000000000001fc000000000000003c00000000000001fc000000000000001e00000000000000f8000000000000001e00000000000000f8000000000000003c00000000000001fc000000000000003c00000000000001fc000000000000001e00000000000000f8000000000000001e00000000000000f8000000000000003c00000000000001fc000000000000003c00000000000001fc000000000000001e00000000000000f8000000000000001e00000000000001f8000000000000003c00000000000001fc000000000000003c00000000000000fc000000000000001e00000000000000f8000000000000001e0000000000000078000000000000003c0000000000000ffc000000000000003c0000000000000fdc000000000000001c0000000000001ff800000000000000078000000000001ff0000000000000001fe000000000000ff0000000000000007ef033330ccccccff8000000000000007ff77ffffffffffff8000000000000003dffffffffffffffe000000000000000199effffbffffffff000000000000000000ccccc33333337f8000000000000000000000000000007f800000000000000000000000000000070000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C10 : Nat :=
  0xc000000000000000000000000000000186666661999999998000000000000002dfffffcffffffff240000000000000025666664999999998e000000000000001400000180000000fa00000000000000054000000000000100000000000000002d00000b4000002dd8000000000000003b50000fc0000030080000000000000010400007800000275c0000000000000011640003000000241c000000000000003900000b400002d108000000000000003895000fc0000300080000000000000011e40007800002741c0000000000000010164003000002401c000000000000003810000b40002d1008000000000000003809500fc00030000800000000000000101e4007800027401c0000000000000010016403000024001c00000000000000380100000002d1000800000000000000380095018003000008000000000000001001e42dc00274001c000000000000001000167c000240001c000000000000003800102de02d100008000000000000003800096440300000080000000000000010001e43c02740001c000000000000001000016f602400001c000000000000003800010002d10000080000000000000038000098b30000000800000000000000100001e1c27400001c00000000000000100000195a4600001c000000000000003800001dd11c000008000000000000003e666183af1e0000080000000000000023333333c49e00001c0000000000000027fffe6d081c60001c0000000000000017fff81c1236c000080000000000000013333618db15e00008000000000000003e6667e4f0fde0001c000000000000003800178be325c6001c0000000000000010000d8c70136c0008000000000000001000098bdcd15e00080000000000000038000624104fde001c00000000000000380002e58f525c601c000000000000001000000d0f0136c00800000000000000100008b73fcd15e00800000000000000380002441684fde01c0000000000000038002e4ce01525c61c00000000000000100000d0f000136c080000000000000010008b7cf804d15e08000000000000003800244468004fde1c000000000000003802e4f86001525c7c0000000000000010000d3cf0000136c8000000000000001008b7fff8004d15e8000000000000003802445b680004fdfc00000000000000382e4f8060001525dc000000000000001000d3c0f00000136800000000000000108b7fe1f80004d14800000000000000382445a16800004fc4000000000000003ae4f800600001525400000000000000100d3c00f000000138000000000000001bb7fe01f800004d100000000000000000845a016800000410000000000000005f0e000060000015b80000000000000071918000f0000001680000000000000024f8ccc1f8000005400000000000000019927f41680000005000000000000000000cccb30ccccccd48000000000000000000007f3fffffff680000000000000000000033cccccccc30000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U10 : Nat :=
  0xc0000000000000000000000000000001c6666661999999998000000000000003efffffeffffffffbc000000000000003efffffffffffffffe000000000000001ffffffffffffffffe000000000000000f1999987ffffffff8000000000000003b0000003ffffffff8000000000000003f000000199999bff8000000000000001e0000000000003ffc000000000000001e0000000000003ffc000000000000003c0000000000000cf8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003e00000000000000f8000000000000003e00000000000001fc000000000000003f80000000000001fc000000000000001f80000000000000f8000000000000001f00000000000000f8000000000000003e00000000000001fc000000000000003c00000000000001fc000000000000001e00000000000000f8000000000000001e00000000000000f8000000000000003c00000000000001fc000000000000003c00000000000001fc000000000000001e00000000000000f8000000000000001e00000000000000f8000000000000003c00000000000001fc000000000000003c00000000000001fc000000000000001e00000000000000f8000000000000001e00000000000000f8000000000000003c00000000000001fc000000000000003c00000000000001fc000000000000001e00000000000000f8000000000000001e00000000000001f8000000000000003c00000000000001fc000000000000003c00000000000000fc000000000000001e00000000000000f8000000000000001e0000000000000078000000000000003c0000000000000ffc000000000000003c0000000000000fdc000000000000001c0000000000001ff800000000000000078000000000001ff0000000000000001fe000000000000ff0000000000000007ef033336ccccccff8000000000000007ff77ffffffffffff8000000000000003dffffffffffffffe000000000000000199efffffffffffff000000000000000000cccfffffffffff8000000000000000000007ffffffffff80000000000000000000033cccccccc70000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C11 : Nat :=
  0xc000000000000000000000000000000186666661999999998000000000000002dfffffcffffffff240000000000000025666664999999998e000000000000001400000180000000fa00000000000000054000000000000100000000000000002d00000b4000002dd8000000000000003b50000fc0000030080000000000000010400007800000275c0000000000000011640003000000241c000000000000003900000b400002d108000000000000003895000fc0000300080000000000000011e40007800002741c0000000000000010164003000002401c000000000000003810000b40002d1008000000000000003809500fc00030000800000000000000101e4007800027401c0000000000000010016403000024001c00000000000000380100000002d1000800000000000000380095018003000008000000000000001001e42dc00274001c000000000000001000167c000240001c000000000000003800102de02d100008000000000000003800096440300000080000000000000010001e43c02740001c000000000000001000016f602400001c000000000000003800010002d10000080000000000000038000098b30000000800000000000000100001e1c27400001c00000000000000100000195a4600001c000000000000003800001dd11c000008000000000000003e666183af1e0000080000000000000023333333c49e00001c0000000000000027fffe6d081c60001c0000000000000017fff81c1236c000080000000000000013333618db15e00008000000000000003e6667e4f0fde0001c000000000000003800178be325c6001c0000000000000010000d8c70136c0008000000000000001000098bdcd15e00080000000000000038000624104fde001c00000000000000380002e58f525c601c000000000000001000000d0f0136c00800000000000000100008b73fcd15e00800000000000000380002441684fde01c0000000000000038002e4ce01525c61c00000000000000100000d0f000136c080000000000000010008b7cf804d15e08000000000000003800244468004fde1c000000000000003802e4f86001525c7c0000000000000010000d3cf0000136c8000000000000001008b7fff8004d15e8000000000000003802445b680004fdfc00000000000000382e4f8060001525dc000000000000001000d3c0f00000136800000000000000108b7fe1f80004d14800000000000000382445a16800004fc4000000000000003ae4f800600001525400000000000000100d3c00f0000001380000000000000018b7fe01f800004d100000000000000012445a016800000410000000000000006e4f800060000015b80000000000000080d3c000f00000016800000000000001f37fe001f80000054000000000000001c645a0016800000050000000000000009fe333330ccccccd4800000000000000664fffff3fffffff680000000000000000333333cccccccc30000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U11 : Nat :=
  0xc0000000000000000000000000000001c6666661999999998000000000000003efffffeffffffffbc000000000000003efffffffffffffffe000000000000001ffffffffffffffffe000000000000000f1999987ffffffff8000000000000003b0000003ffffffff8000000000000003f000000199999bff8000000000000001e0000000000003ffc000000000000001e0000000000003ffc000000000000003c0000000000000cf8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003e00000000000000f8000000000000003e00000000000001fc000000000000003f80000000000001fc000000000000001f80000000000000f8000000000000001f00000000000000f8000000000000003e00000000000001fc000000000000003c00000000000001fc000000000000001e00000000000000f8000000000000001e00000000000000f8000000000000003c00000000000001fc000000000000003c00000000000001fc000000000000001e00000000000000f8000000000000001e00000000000000f8000000000000003c00000000000001fc000000000000003c00000000000001fc000000000000001e00000000000000f8000000000000001e00000000000000f8000000000000003c00000000000001fc000000000000003c00000000000001fc000000000000001e00000000000000f8000000000000001e00000000000001f8000000000000003c00000000000001fc000000000000003c00000000000000fc000000000000001e00000000000000f8000000000000001e0000000000000078000000000000003c0000000000000ffc000000000000003c0000000000000fdc000000000000001c0000000000001ff800000000000000078000000000001ff0000000000000003fe000000000000ff0000000000000007ff1b3336ccccccff800000000000000fff7fffffffffffff800000000000001ffffffffffffffffe000000000000001ffdffffffffffffff000000000000000fffffffffffffffff800000000000000667ffffffffffffff80000000000000000333333cccccccc70000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C12 : Nat :=
  0xc000000000000000000000000000000186666661999999998000000000000002dfffffcffffffff240000000000000025666664999999998e000000000000001400000180000000fa00000000000000054000000000000100000000000000002d00000b4000002dd8000000000000003b50000fc0000030080000000000000010400007800000275c0000000000000011640003000000241c000000000000003900000b400002d108000000000000003895000fc0000300080000000000000011e40007800002741c0000000000000010164003000002401c000000000000003810000b40002d1008000000000000003809500fc00030000800000000000000101e4007800027401c0000000000000010016403000024001c00000000000000380100000002d1000800000000000000080095018003000008000000000000008001e42dc00274001c00000000000000e000167c000240001c000000000000004000102de02d1000080000000000000040000964403000000800000000000000e0001e43c02740001c00000000000000e000016f602400001c000000000000004000010002d10000080000000000000040000098b30000000800000000000000e00001e1c27400001c00000000000000e00000195a4600001c000000000000004000001dd11c0000080000000000000046666183af1e0000080000000000000073333333c49e00001c0000000000000017fffe6d081c60001c0000000000000087fff81c1236c0000800000000000000e3333618db15e0000800000000000000466667e4f0fde0001c000000000000004000178be325c6001c00000000000000e0000d8c70136c000800000000000000e000098bdcd15e00080000000000000040000624104fde001c00000000000000400002e58f525c601c00000000000000e000000d0f0136c00800000000000000e00008b73fcd15e00800000000000000400002441684fde01c0000000000000040002e4ce01525c61c00000000000000e00000d0f000136c0800000000000000e0008b7cf804d15e08000000000000004000244468004fde1c000000000000004002e4f86001525c7c00000000000000e0000d3cf0000136c800000000000000e008b7fff8004d15e8000000000000004002445b680004fdfc00000000000000402e4f8060001525dc00000000000000e000d3c0f00000136800000000000000e08b7fe1f80004d14800000000000000402445a16800004fc40000000000000042e4f800600001525400000000000000e00d3c00f00000013800000000000000e8b7fe01f800004d100000000000000042445a016800000410000000000000006e4f800060000015b80000000000000080d3c000f00000016800000000000001f37fe001f80000054000000000000001c645a0016800000050000000000000009fe333330ccccccd4800000000000000664fffff3fffffff680000000000000000333333cccccccc30000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U12 : Nat :=
  0xc0000000000000000000000000000001c6666661999999998000000000000003efffffeffffffffbc000000000000003efffffffffffffffe000000000000001ffffffffffffffffe000000000000000f1999987ffffffff8000000000000003b0000003ffffffff8000000000000003f000000199999bff8000000000000001e0000000000003ffc000000000000001e0000000000003ffc000000000000003c0000000000000cf8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f8000000000000001e00000000000001fc000000000000001e00000000000001fc000000000000003c00000000000000f8000000000000003c00000000000000f800000000000000fe00000000000001fc00000000000000fe00000000000001fc000000000000007c00000000000000f8000000000000007c00000000000000f800000000000000fe00000000000001fc00000000000000fe00000000000001fc000000000000007c00000000000000f8000000000000007c00000000000000f800000000000000fe00000000000001fc00000000000000fe00000000000001fc000000000000007c00000000000000f8000000000000007e00000000000000f8000000000000007e00000000000001fc000000000000003f80000000000001fc00000000000000ff80000000000000f800000000000000ff00000000000000f8000000000000007e00000000000001fc000000000000007c00000000000001fc00000000000000fe00000000000000f800000000000000fe00000000000000f8000000000000007c00000000000001fc000000000000007c00000000000001fc00000000000000fe00000000000000f800000000000000fe00000000000000f8000000000000007c00000000000001fc000000000000007c00000000000001fc00000000000000fe00000000000000f800000000000000fe00000000000000f8000000000000007c00000000000001fc000000000000007c00000000000001fc00000000000000fe00000000000000f800000000000000fe00000000000001f8000000000000007c00000000000001fc000000000000007c00000000000000fc00000000000000fe00000000000000f800000000000000fe0000000000000078000000000000007c0000000000000ffc000000000000007c0000000000000fdc00000000000000fc0000000000001ff800000000000000f78000000000001ff0000000000000007fe000000000000ff0000000000000007ff1b3336ccccccff800000000000000fff7fffffffffffff800000000000001ffffffffffffffffe000000000000001ffdffffffffffffff000000000000000fffffffffffffffff800000000000000667ffffffffffffff80000000000000000333333cccccccc70000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C13 : Nat :=
  0x3000000000000000000000000000000079980000000000000000000000000000b7fc0000000000000000000000000000959a66661999999998000000000000005003fffcffffffff240000000000000045006664999999998e00000000000000e400000180000000fa00000000000000f64000000000000100000000000000005000000b4000002dd8000000000000004950000fc00000300800000000000000fe400007800000275c00000000000000e1640003000000241c000000000000004100000b400002d108000000000000004095000fc00003000800000000000000e1e40007800002741c00000000000000e0164003000002401c000000000000004010000b40002d1008000000000000004009500fc00030000800000000000000e01e4007800027401c00000000000000e0016403000024001c00000000000000400100000002d100080000000000000040009501800300000800000000000000e001e42dc00274001c00000000000000e000167c000240001c000000000000004000102de02d1000080000000000000040000964403000000800000000000000e0001e43c02740001c00000000000000e000016f602400001c000000000000004000010002d10000080000000000000040000098b30000000800000000000000e00001e1c27400001c00000000000000e00000195a4600001c000000000000004000001dd11c0000080000000000000046666183af1e0000080000000000000073333333c49e00001c0000000000000017fffe6d081c60001c0000000000000087fff81c1236c0000800000000000000e3333618db15e0000800000000000000466667e4f0fde0001c000000000000004000178be325c6001c00000000000000e0000d8c70136c000800000000000000e000098bdcd15e00080000000000000040000624104fde001c00000000000000400002e58f525c601c00000000000000e000000d0f0136c00800000000000000e00008b73fcd15e00800000000000000400002441684fde01c0000000000000040002e4ce01525c61c00000000000000e00000d0f000136c0800000000000000e0008b7cf804d15e08000000000000004000244468004fde1c000000000000004002e4f86001525c7c00000000000000e0000d3cf0000136c800000000000000e008b7fff8004d15e8000000000000004002445b680004fdfc00000000000000402e4f8060001525dc00000000000000e000d3c0f00000136800000000000000e08b7fe1f80004d14800000000000000402445a16800004fc40000000000000042e4f800600001525400000000000000e00d3c00f00000013800000000000000e8b7fe01f800004d100000000000000042445a016800000410000000000000006e4f800060000015b80000000000000080d3c000f00000016800000000000001f37fe001f80000054000000000000001c645a0016800000050000000000000009fe333330ccccccd4800000000000000664fffff3fffffff680000000000000000333333cccccccc30000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U13 : Nat :=
  0x3000000000000000000000000000000079980000000000000000000000000000fffc0000000000000000000000000000fffe66661999999998000000000000007ffffffeffffffffbc000000000000007efffffffffffffffe00000000000000fffffffffffffffffe00000000000000ff1999987ffffffff8000000000000007f0000003ffffffff8000000000000007f000000199999bff800000000000000fe0000000000003ffc00000000000000fe0000000000003ffc000000000000007c0000000000000cf8000000000000007c00000000000000f800000000000000fe00000000000001fc00000000000000fe00000000000001fc000000000000007c00000000000000f8000000000000007c00000000000000f800000000000000fe00000000000001fc00000000000000fe00000000000001fc000000000000007c00000000000000f8000000000000007c00000000000000f800000000000000fe00000000000001fc00000000000000fe00000000000001fc000000000000007c00000000000000f8000000000000007c00000000000000f800000000000000fe00000000000001fc00000000000000fe00000000000001fc000000000000007c00000000000000f8000000000000007c00000000000000f800000000000000fe00000000000001fc00000000000000fe00000000000001fc000000000000007c00000000000000f8000000000000007e00000000000000f8000000000000007e00000000000001fc000000000000003f80000000000001fc00000000000000ff80000000000000f800000000000000ff00000000000000f8000000000000007e00000000000001fc000000000000007c00000000000001fc00000000000000fe00000000000000f800000000000000fe00000000000000f8000000000000007c00000000000001fc000000000000007c00000000000001fc00000000000000fe00000000000000f800000000000000fe00000000000000f8000000000000007c00000000000001fc000000000000007c00000000000001fc00000000000000fe00000000000000f800000000000000fe00000000000000f8000000000000007c00000000000001fc000000000000007c00000000000001fc00000000000000fe00000000000000f800000000000000fe00000000000001f8000000000000007c00000000000001fc000000000000007c00000000000000fc00000000000000fe00000000000000f800000000000000fe0000000000000078000000000000007c0000000000000ffc000000000000007c0000000000000fdc00000000000000fc0000000000001ff800000000000000f78000000000001ff0000000000000007fe000000000000ff0000000000000007ff1b3336ccccccff800000000000000fff7fffffffffffff800000000000001ffffffffffffffffe000000000000001ffdffffffffffffff000000000000000fffffffffffffffff800000000000000667ffffffffffffff80000000000000000333333cccccccc70000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-! The word of double lap 0, written out in pieces. -/

def W0 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L,
   L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R]

def W1 : List Bool :=
  [R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L,
   L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R]

def W2 : List Bool :=
  [R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R,
   R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R,
   L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L,
   L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R,
   R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R,
   R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R,
   R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R,
   R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R]

def W3 : List Bool :=
  [R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R,
   R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R,
   R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R,
   R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R,
   R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R,
   R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L]

def W4 : List Bool :=
  [R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R,
   L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, L, R, R, R, R, L, L]

def W5 : List Bool :=
  [R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R,
   R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R,
   R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R]

def W6 : List Bool :=
  [R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R,
   R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R,
   R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R,
   R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R]

def W7 : List Bool :=
  [R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R,
   R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R,
   L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L]

def W8 : List Bool :=
  [L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L,
   L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L]

def W9 : List Bool :=
  [L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R,
   L, L, L, L, R, L, L, R, R, R, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L]

def W10 : List Bool :=
  [L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R,
   L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L,
   L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R,
   R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R,
   R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L,
   R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L,
   L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L]

def W11 : List Bool :=
  [R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L,
   R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L]

def W12 : List Bool :=
  [R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, L, L, R,
   R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R,
   L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L,
   L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R]

def W13 : List Bool :=
  [L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R,
   R, L, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, R, R, R, L, L, L, L, R, L, L, R, R, R, R, L, L, R, L, R]

def LW : List Bool :=
  W0 ++ (W1 ++ (W2 ++ (W3 ++ (W4 ++ (W5 ++ (W6 ++ (W7 ++ (W8 ++ (W9 ++ (W10 ++ (W11 ++ (W12 ++ (W13)))))))))))))

theorem hop0 : sim 2633 B0 8256 0 (isAt B1 9779 3) = true := by decide +kernel
theorem hop1 : sim 2633 B1 9779 3 (isAt B2 6603 0) = true := by decide +kernel
theorem hop2 : sim 2632 B2 6603 0 (isAt B3 5577 2) = true := by decide +kernel
theorem hop3 : sim 2632 B3 5577 2 (isAt B4 8873 0) = true := by decide +kernel
theorem hop4 : sim 2632 B4 8873 0 (isAt B5 5851 0) = true := by decide +kernel
theorem hop5 : sim 2632 B5 5851 0 (isAt B6 12225 0) = true := by decide +kernel
theorem LW_eq : LW = lapW 0 := by decide +kernel

theorem leg0 : simW W0 B6 12225 0 0 (isAtV C1 11935 0 U1) = true := by decide +kernel
theorem leg1 : simW W1 C1 11935 0 U1 (isAtV C2 7073 0 U2) = true := by decide +kernel
theorem leg2 : simW W2 C2 7073 0 U2 (isAtV C3 4527 0 U3) = true := by decide +kernel
theorem leg3 : simW W3 C3 4527 0 U3 (isAtV C4 4825 0 U4) = true := by decide +kernel
theorem leg4 : simW W4 C4 4825 0 U4 (isAtV C5 8671 0 U5) = true := by decide +kernel
theorem leg5 : simW W5 C5 8671 0 U5 (isAtV C6 12243 2 U6) = true := by decide +kernel
theorem leg6 : simW W6 C6 12243 2 U6 (isAtV C7 12203 2 U7) = true := by decide +kernel
theorem leg7 : simW W7 C7 12203 2 U7 (isAtV C8 8353 0 U8) = true := by decide +kernel
theorem leg8 : simW W8 C8 8353 0 U8 (isAtV C9 4261 2 U9) = true := by decide +kernel
theorem leg9 : simW W9 C9 4261 2 U9 (isAtV C10 4555 0 U10) = true := by decide +kernel
theorem leg10 : simW W10 C10 4555 0 U10 (isAtV C11 5089 0 U11) = true := by decide +kernel
theorem leg11 : simW W11 C11 5089 0 U11 (isAtV C12 10209 0 U12) = true := by decide +kernel
theorem leg12 : simW W12 C12 10209 0 U12 (isAtV C13 12501 0 U13) = true := by decide +kernel
theorem leg13 : simW W13 C13 12501 0 U13 (isAtV E1 12737 0 Vis) = true := by decide +kernel

/-- double lap 0 follows the predicted word -/
theorem lap0 : Leg LW B6 12225 0 0 E1 12737 0 Vis :=
  (Leg.of_sim leg0).trans ((Leg.of_sim leg1).trans ((Leg.of_sim leg2).trans ((Leg.of_sim leg3).trans ((Leg.of_sim leg4).trans ((Leg.of_sim leg5).trans ((Leg.of_sim leg6).trans ((Leg.of_sim leg7).trans ((Leg.of_sim leg8).trans ((Leg.of_sim leg9).trans ((Leg.of_sim leg10).trans ((Leg.of_sim leg11).trans ((Leg.of_sim leg12).trans ((Leg.of_sim leg13))))))))))))))

def chkRow (S0 S1 v : Nat) (i : Nat) : Bool :=
  (List.range 136).all fun j =>
    (bd S1 ((i : Int) - 68) ((j : Int) - 68) == bd S0 (fx ((i : Int) - 68)) (fy ((j : Int) - 68)))
      || orb v 40 ((i : Int) - 68) ((j : Int) - 68)

theorem rows0 : (List.range 17).all (fun i => chkRow B6 E1 Vis (0 + i)) = true := by decide +kernel
theorem rows1 : (List.range 17).all (fun i => chkRow B6 E1 Vis (17 + i)) = true := by decide +kernel
theorem rows2 : (List.range 17).all (fun i => chkRow B6 E1 Vis (34 + i)) = true := by decide +kernel
theorem rows3 : (List.range 17).all (fun i => chkRow B6 E1 Vis (51 + i)) = true := by decide +kernel
theorem rows4 : (List.range 17).all (fun i => chkRow B6 E1 Vis (68 + i)) = true := by decide +kernel
theorem rows5 : (List.range 17).all (fun i => chkRow B6 E1 Vis (85 + i)) = true := by decide +kernel
theorem rows6 : (List.range 17).all (fun i => chkRow B6 E1 Vis (102 + i)) = true := by decide +kernel
theorem rows7 : (List.range 17).all (fun i => chkRow B6 E1 Vis (119 + i)) = true := by decide +kernel

theorem chk_all : chkD B6 E1 Vis = true := by
  rw [chkD, List.all_eq_true]
  intro i hi
  have hi := List.mem_range.1 hi
  have key : ∀ k, (List.range 17).all (fun i => chkRow B6 E1 Vis (17 * k + i)) = true → 17 * k ≤ i → i < 17 * k + 17 →
      chkRow B6 E1 Vis i = true := by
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
  simp only [← run_add] at h6
  have hS : Rel B6 12225 0 (Z 0) := h6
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

theorem lapW_head (m : Nat) : ∃ rest, lapW m = reps (6 + m) ++ (w0 ++ rest) := by
  refine ⟨(segs.tail).flatMap (segW m), ?_⟩
  rw [← List.append_assoc]; rfl

theorem tm_ge : ∀ m, m ≤ tm m
  | 0 => Nat.zero_le _
  | m + 1 => by
    have := tm_ge m
    obtain ⟨rest, h⟩ := lapW_head m
    have hl : (lapW m).length ≥ 32 * (6 + m) := by rw [h, List.length_append, reps_length]; omega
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
  have hlen : (lapW (N + P)).length = 32 * (6 + (N + P)) + (w0.length + rest.length) := by
    rw [hw, List.length_append, reps_length, List.length_append]
  have hw0 : 32 < w0.length := by decide +kernel
  have h1 := turn_lap (N + P) (32 * (6 + N) + 15) (by omega)
  have h2 := turn_lap (N + P) (32 * (6 + (N + P)) + 15) (by omega)
  have e1 : some (lapW (N + P))[32 * (6 + N) + 15]? = some V[15]? := by
    rw [hw, reps_get _ _ _ _ (by omega) (by decide)]
  have e2 : (lapW (N + P))[32 * (6 + (N + P)) + 15]? = w0[15]? := by
    rw [hw, List.getElem?_append_right (by rw [reps_length]; omega), reps_length,
      show 32 * (6 + (N + P)) + 15 - 32 * (6 + (N + P)) = 15 by omega,
      List.getElem?_append_left (by decide +kernel)]
  have h3 := h32 32 (tm (N + P) + (32 * (6 + N) + 15)) (by omega)
  rw [show tm (N + P) + (32 * (6 + N) + 15) + 32 * P = tm (N + P) + (32 * (6 + (N + P)) + 15) by omega,
    h1, h2] at h3
  have e1 := Option.some.inj e1
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at e1
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at e2
  rw [h3] at e2
  have : V[15]? = w0[15]? := e1.symm.trans e2
  exact absurd this (by decide +kernel)

/-- The highway is the case `P = 104`: the ant never settles into it. -/
theorem no_highway : ¬ ∃ N, ∀ t, N ≤ t → turn (t + 104) = turn t := never_periodic 104 (by decide)

theorem cells_count : cells.length = 12 ∧ cells.Nodup := by decide +kernel

end Langton

#print axioms Langton.never_periodic
#print axioms Langton.no_highway
#print axioms Langton.cells_count
