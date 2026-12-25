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
  [(-13, -6), (-8, -11), (-8, -6), (-6, -9), (-5, -1), (-4, -15), (-4, -2), (-3, -2), (-3, 1), (0, 6),
   (4, 1)]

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
  [R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R]

def w2 : List Bool :=
  [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L,
   L, L, R, L, R]

def w3 : List Bool :=
  []

def w4 : List Bool :=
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
  [⟨3, w0, -3, -23, 0, -1, 0, -4⟩,
   ⟨3, w1, 18, -15, 1, 0, 4, -4⟩,
   ⟨3, w2, 18, 3, 1, 0, 4, 0⟩,
   ⟨3, w3, 10, 20, 0, 1, 4, 4⟩,
   ⟨4, w0, -2, 20, 0, 1, 0, 4⟩,
   ⟨3, w3, -27, 12, -1, 0, -4, 4⟩,
   ⟨4, w0, -27, 0, -1, 0, -4, 0⟩,
   ⟨2, w4, -19, -25, 0, -1, -4, -4⟩,
   ⟨5, w2, -5, -25, 0, -1, 0, -4⟩,
   ⟨3, w4, 20, -17, 1, 0, 4, -4⟩,
   ⟨3, w0, 20, 1, 1, 0, 4, 0⟩,
   ⟨4, w3, 12, 22, 0, 1, 4, 4⟩,
   ⟨5, w2, -4, 22, 0, 1, 0, 4⟩,
   ⟨4, w3, -29, 14, -1, 0, -4, 4⟩,
   ⟨5, w2, -29, -2, -1, 0, -4, 0⟩,
   ⟨3, w1, -21, -27, 0, -1, -4, -4⟩]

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

def fx : Int → Int := fo (-16) 4
def fy : Int → Int := fo (-14) 8

def segOK (g : Seg) : Bool :=
  g.evW.all (fun e => okc (-16) 4 e.1 (g.sx + g.ux) && okc (-14) 8 e.2.1 (g.sy + g.uy))
  && ((g.uy == 0 && g.evV.all fun e => okr (-16) 4 e.1 g.sx g.ux g.a && okc (-14) 8 e.2.1 g.sy)
    || (g.ux == 0 && g.evV.all fun e => okc (-16) 4 e.1 g.sx && okr (-14) 8 e.2.1 g.sy g.uy g.a))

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
      cases hs : side (-16) 4 g.sx g.ux a
      · right
        exact ⟨fun j hj e he => and_congr ((okr_false (by decide) (hv e he).1 m a hs).1 j hj) (okc_spec (by decide) (hv e he).2 m c),
          fun e he h' => (okr_false (by decide) (hv e he).1 m a hs).2 h'.1⟩
      · left
        exact ⟨fun j hj e he => and_congr ((okr_true (by decide) (hv e he).1 m a hs).1 j hj) (okc_spec (by decide) (hv e he).2 m c),
          fun e he h' => (okr_true (by decide) (hv e he).1 m a hs).2 h'.1⟩
    · rw [h0]
      simp only [Int.mul_zero, Int.add_zero]
      cases hs : side (-14) 8 g.sy g.uy c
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

theorem segs_chain : chain segs (-3) (-23) 0 (-1) 0 (-4) (-3, -27, 0, -1, 0, -4) = true := by decide +kernel

theorem partner (m : Nat) (a c : Int) : T (m + 1) a c = T m (fx a) (fy c) := by
  unfold T
  rw [vl_flatMap, vl_flatMap]
  exact flatMap_congr' _ _ _ fun g hg => seg_partner g (List.all_eq_true.1 segs_ok g hg) m a c

/-! ## The induction over double laps -/

def tm : Nat → Nat
  | 0 => 7302
  | m + 1 => tm m + (lapW m).length

def Z (m : Nat) : State := run (tm m) start

theorem run_add (n k : Nat) : ∀ s, run (n + k) s = run k (run n s) := by
  induction n with
  | zero => intro s; rw [Nat.zero_add]; rfl
  | succ n ih => intro s; rw [Nat.succ_add]; exact ih _

theorem Z_succ (m) : Z (m + 1) = run (lapW m).length (Z m) := run_add _ _ _

def Pos (m : Nat) : Prop := (Z m).x = -3 + m * 0 ∧ (Z m).y = -23 + m * (-4) ∧ (Z m).dx = 0 ∧ (Z m).dy = -1

structure Inv (m : Nat) : Prop where
  pos : Pos m
  fol : foll (lapW m) (Z m)
  col : ∀ a c, (∃ k, T (m + 1 + k) a c ≠ []) → (Z (m + 1)).black a c = (Z m).black (fx a) (fy c)

theorem evZ (m) (h : Pos m) : evS (lapW m) (Z m) = segs.flatMap (segE m) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [evS, h1, h2, h3, h4]
  exact (chain_spec m _ _ _ _ _ _ segs _ _ _ _ _ _ segs_chain).1

theorem finZ (m) (h : Pos m) : finS (lapW m) (Z m) = (-3 + (m : Int) * 0, -27 + (m : Int) * (-4), 0, -1) := by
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
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001020000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B1 : Nat :=
  0x60000000000000000000000000000000f30333000000000000000000000000016c9fe480000000000000000000000001289331c0000000000000000000000000a6001f4000000000000000000000000086382000000000000000000000000001d45dbb00000000000000000000000001faf60100000000000000000000000000ae44eb8000000000000000000000000094c48f80000000000000000000000001f04a3500000000000000000000000001c2da3b0000000000000000000000000118a0bd000000000000000000000000010d053c000000000000000000000000008059ce0000000000000000000000000084527a00000000000000000000000001c1256400000000000000000000000001d724f400000000000000000000000000807d3e00000000000000000000000000ddb30e000000000000000000000000000430e400000000000000000000000002f86fd4000000000000000000000000038c91520000000000000000000000000127c0da00000000000000000000000000cc993c000000000000000000000000000066180000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B2 : Nat :=
  0x60000000000000000000000000000000f33333330000000000000000000000016fffffe48000000000000000000000012b333331c00000000000000000000000a168001f4000000000000000000000008bfe0020000000000000000000000001c8f005bb000000000000000000000001ece90601000000000000000000000000a06484eb80000000000000000000000092668483800000000000000000000001fd475a21000000000000000000000001c3ac600100000000000000000000000082e44e83800000000000000000000000814c48c3800000000000000000000001c304a381000000000000000000000001f02da3c1000000000000000000000001198a0bc38000000000000000000000013cd05383800000000000000000000000bc059cc100000000000000000000000098452781000000000000000000000001f0125603800000000000000000000001c1724f038000000000000000000000008007d301000000000000000000000000845b30f1000000000000000000000001c1230f23800000000000000000000001d7269c1380000000000000000000000080665cd1000000000000000000000000c5a27c410000000000000000000000011801ff5b800000000000000000000003f001ce16800000000000000000000003c40064540000000000000000000000017c003005000000000000000000000000cb3324d48000000000000000000000001fffe7f680000000000000000000000003330cc300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B3 : Nat :=
  0x60000000000000000000000000000000f33333333300000000000000000000016fffffffe480000000000000000000012b33333331c000000000000000000000a00000001f40000000000000000000008a000000200000000000000000000001c8000005bb0000000000000000000001ec800006010000000000000000000000a0168004eb800000000000000000000092bfe004838000000000000000000001fc8f005a210000000000000000000001c2ce90600100000000000000000000008206484e83800000000000000000000081266848038000000000000000000001c3d475a2010000000000000000000001c03ac600010000000000000000000000802e44e80380000000000000000000008014c48c038000000000000000000001c0304a38010000000000000000000001f302da3c0100000000000000000000011998a0bc0380000000000000000000013fcd0538038000000000000000000000bfc059cc01000000000000000000000099845278010000000000000000000001f3012560038000000000000000000001c01724f003800000000000000000000080007d300100000000000000000000008045b30f010000000000000000000001c01230f2038000000000000000000001c17269c1038000000000000000000000800665cd010000000000000000000000845a27c4f10000000000000000000001c1201ff5238000000000000000000001d7201ce0138000000000000000000000806007c4d10000000000000000000000dda003c0410000000000000000000000040007e15b8000000000000000000002f80005a01680000000000000000000038cccc00054000000000000000000000127ffe300050000000000000000000000ccccd24cd4800000000000000000000000002e7ff68000000000000000000000000000ccc300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def E1 : Nat :=
  0x60000000000000000000000000000000f33333333333000000000000000000016fffffffffe4800000000000000000012b3333333331c0000000000000000000a0000000001f400000000000000000008a000000002000000000000000000001c800000005bb00000000000000000001ec800000060100000000000000000000a000000004eb8000000000000000000092a00000048380000000000000000001fc8000005a2100000000000000000001c2c80000600100000000000000000000820168004e8380000000000000000000812bfe00480380000000000000000001c3c8f005a20100000000000000000001c02ce90600010000000000000000000080206484e8038000000000000000000080126684800380000000000000000001c03d475a200100000000000000000001c003ac600001000000000000000000008002e44e80038000000000000000000080014c48c00380000000000000000001c00304a3800100000000000000000001f3302da3c0010000000000000000000119998a0bc003800000000000000000013ffcd053800380000000000000000000bffc059cc0010000000000000000000099984527800100000000000000000001f3301256000380000000000000000001c001724f000380000000000000000000800007d300010000000000000000000080045b30f00100000000000000000001c001230f200380000000000000000001c017269c1003800000000000000000008000665cd001000000000000000000008045a27c4f0100000000000000000001c01201ff520380000000000000000001c17201ce0103800000000000000000008006007c4d0100000000000000000000845a003c04f100000000000000000001c120007e152380000000000000000001d720005a0013800000000000000000008060001804d100000000000000000000dda0003c0041000000000000000000000400007e015b80000000000000000002f800005a0016800000000000000000038ccccc0000540000000000000000000127fffe30000500000000000000000000cccccd24ccd480000000000000000000000002e7fff6800000000000000000000000000cccc300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- squares visited during double lap 0 -/
def Vis : Nat :=
  0x60000000000000000000000000000000f3333333333300000000000000000001fffffffffff780000000000000000001ffffffffffffc0000000000000000000ffffffffffffc0000000000000000000fdffffffffff00000000000000000001ffffffffffff00000000000000000001fe33333337ff00000000000000000000fe00000007ff80000000000000000000fe00000007ff80000000000000000001fc000000019f00000000000000000001fc000000001f00000000000000000000f8000000003f80000000000000000000f8000000003f80000000000000000001fc000000001f00000000000000000001fc000000001f00000000000000000000f8000000003f80000000000000000000f8000000003f80000000000000000001fc000000001f00000000000000000001fc000000001f00000000000000000000f8000000003f80000000000000000000f8000000003f80000000000000000001fc000000001f00000000000000000001fc000000001f00000000000000000001f8000000003f80000000000000000001fc000000003f80000000000000000000fc000000001f00000000000000000000f8000000001f00000000000000000001fc000000003f80000000000000000001fc000000003f80000000000000000000f8000000001f00000000000000000000f8000000001f00000000000000000001fc000000003f80000000000000000001fc000000003f80000000000000000000f8000000001f00000000000000000000f8000000001f00000000000000000001fc000000003f80000000000000000001fc000000003f80000000000000000000f8000000001f00000000000000000000f980000000ff00000000000000000001ffe0000000ff80000000000000000001ffe0000001ff80000000000000000000ffeccc1801ff00000000000000000000fffffe1c00ff00000000000000000000ffffff7eccff80000000000000000003ffffffffffff80000000000000000003fffffffffffe00000000000000000001efffffffffff00000000000000000000cccccdffffff80000000000000000000000003efffff800000000000000000000000000cccc700000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def isAt (N p d : Nat) (N' p' d' : Nat) : Bool := Nat.beq N' N && (Nat.beq p' p && Nat.beq d' d)

def C1 : Nat :=
  0x60000000000000000000000000000000f33333333300000000000000000000016fffffffe480000000000000000000012b33333331c000000000000000000000a00000001f40000000000000000000008a000000200000000000000000000001c8000005bb0000000000000000000001ec800006010000000000000000000000a0168004eb800000000000000000000092bfe004838000000000000000000001fc8f005a210000000000000000000001c2ce90600100000000000000000000008206484e83800000000000000000000081266848038000000000000000000001c3d475a2010000000000000000000001c03ac600010000000000000000000000802e44e80380000000000000000000008014c48c038000000000000000000001c0304a38010000000000000000000001f302da3c0100000000000000000000011998a0bc0380000000000000000000013fcd0538038000000000000000000000bfc059cc01000000000000000000000099845278010000000000000000000001f3012560038000000000000000000001c01724f003800000000000000000000080007d300100000000000000000000008045b30f010000000000000000000001c01230f2038000000000000000000003417269c1038000000000000000000004000665cd010000000000000000000007045a27c4f1000000000000000000000201201ff523800000000000000000000217201ce0138000000000000000000007006007c4d1000000000000000000000745a003c0410000000000000000000002120007e15b8000000000000000000003720005a01680000000000000000000040600000054000000000000000000000f9a00030005000000000000000000000e3333324cd48000000000000000000004fffffe7ff68000000000000000000003333330ccc300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U1 : Nat :=
  0x3800000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000798000000000000000000000000000003fe000000000000000000000000000001fe000000000000000000000000000007feccc00000000000000000000000000fffffe00000000000000000000000000fffffe000000000000000000000000007fffff000000000000000000000000003333330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C2 : Nat :=
  0x1800000000000000000000000000000030cc00000000000000000000000000005bff80000000000000000000000000004acd33333330000000000000000000002801fffffe48000000000000000000000a803333331c000000000000000000005a00000001f40000000000000000000076a00000020000000000000000000000208000005bb00000000000000000000022c80000601000000000000000000000720168004eb800000000000000000000712bfe0048380000000000000000000023c8f005a21000000000000000000000202ce90600100000000000000000000070206484e8380000000000000000000070126684803800000000000000000000203d475a2010000000000000000000002003ac600010000000000000000000007002e44e80380000000000000000000070014c48c03800000000000000000000200304a380100000000000000000000023302da3c0100000000000000000000039998a0bc038000000000000000000000bfcd05380380000000000000000000043fc059cc0100000000000000000000071984527801000000000000000000000233012560038000000000000000000002001724f003800000000000000000000700007d300100000000000000000000070045b30f010000000000000000000002001230f2038000000000000000000002017269c1038000000000000000000007000665cd010000000000000000000007045a27c4f1000000000000000000000201201ff523800000000000000000000217201ce0138000000000000000000007006007c4d1000000000000000000000745a003c0410000000000000000000002120007e15b8000000000000000000003720005a01680000000000000000000040600000054000000000000000000000f9a00030005000000000000000000000e3333324cd48000000000000000000004fffffe7ff68000000000000000000003333330ccc300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U2 : Nat :=
  0x1800000000000000000000000000000038cc00000000000000000000000000007dff80000000000000000000000000007dff80000000000000000000000000003fff00000000000000000000000000001e330000000000000000000000000000760000000000000000000000000000007e0000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c000000000000000000000000000000380000000000000000000000000000001800000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000798000000000000000000000000000003fe000000000000000000000000000001fe000000000000000000000000000007feccc00000000000000000000000000fffffe00000000000000000000000000fffffe000000000000000000000000007fffff000000000000000000000000003333330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C3 : Nat :=
  0x1800000000000000000000000000000030cccccccccc000000000000000000005bfffffffff2000000000000000000004accccccccc70000000000000000000028000000059f000000000000000000000a8000000722000000000000000000005a00000005fc0000000000000000000076a00000048800000000000000000000208000005a300000000000000000000022c80000601000000000000000000000720168004eb800000000000000000000712bfe0048380000000000000000000023c8f005a21000000000000000000000202ce90600100000000000000000000070206484e8380000000000000000000070126684803800000000000000000000203d475a2010000000000000000000002003ac600010000000000000000000007002e44e80380000000000000000000070014c48c03800000000000000000000200304a380100000000000000000000023302da3c0100000000000000000000039998a0bc038000000000000000000000bfcd05380380000000000000000000043fc059cc0100000000000000000000071984527801000000000000000000000233012560038000000000000000000002001724f003800000000000000000000700007d300100000000000000000000070045b30f010000000000000000000002001230f2038000000000000000000002017269c1038000000000000000000007000665cd010000000000000000000007045a27c4f1000000000000000000000201201ff523800000000000000000000217201ce0138000000000000000000007006007c4d1000000000000000000000745a003c0410000000000000000000002120007e15b8000000000000000000003720005a01680000000000000000000040600000054000000000000000000000f9a00030005000000000000000000000e3333324cd48000000000000000000004fffffe7ff68000000000000000000003333330ccc300000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U3 : Nat :=
  0x1800000000000000000000000000000038cccccccccc000000000000000000007dfffffffffe000000000000000000007dffffffffff000000000000000000003fffffffffff000000000000000000001e33333337fe000000000000000000007600000007f8000000000000000000007e00000007f8000000000000000000003c0000000180000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c000000000000000000000000000000380000000000000000000000000000001800000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000780000000000000000000000000000003c0000000000000000000000000000003c00000000000000000000000000000078000000000000000000000000000000798000000000000000000000000000003fe000000000000000000000000000001fe000000000000000000000000000007feccc00000000000000000000000000fffffe00000000000000000000000000fffffe000000000000000000000000007fffff000000000000000000000000003333330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C4 : Nat :=
  0x1800000000000000000000000000000030cccccccccc000000000000000000005bfffffffff2000000000000000000004accccccccc70000000000000000000028000000059f000000000000000000000a8000000602000000000000000000005a00000004ec0000000000000000000076a00000048400000000000000000000208000005a2e0000000000000000000022c80000600e00000000000000000000720168004e8400000000000000000000712bfe0048040000000000000000000023c8f005a20e00000000000000000000202ce906000e0000000000000000000070206484e8040000000000000000000070126684800400000000000000000000203d475a200e000000000000000000002003ac60000e000000000000000000007002e44e80040000000000000000000070014c48c00400000000000000000000200304a3800e0000000000000000000023302da3c00e0000000000000000000039998a0bc004000000000000000000000bfcd05380040000000000000000000043fc059cc00e0000000000000000000071984527800e00000000000000000000233012560004000000000000000000002001724f000400000000000000000000700007d3000e0000000000000000000070045b30f00e000000000000000000002001230f2004000000000000000000002017269c1004000000000000000000007000665cd00e000000000000000000007045a27c4f0e00000000000000000000201201ff520400000000000000000000217201ce0104000000000000000000007006007c4d0e00000000000000000000745a003c04ce000000000000000000002120007e15e4000000000000000000003720005a000c000000000000000000004060000004d400000000000000000000f9a00030005000000000000000000000e3333324cd78000000000000000000004fffffe7ff68000000000000000000003333330cccf00000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U4 : Nat :=
  0x1800000000000000000000000000000038cccccccccc000000000000000000007dfffffffffe000000000000000000007dffffffffff000000000000000000003fffffffffff000000000000000000001e33333337fe000000000000000000007600000007f8000000000000000000007e00000007fc000000000000000000003c000000019e000000000000000000003c000000001e0000000000000000000078000000003c0000000000000000000078000000003c000000000000000000003c000000001e000000000000000000003c000000001e0000000000000000000078000000003c0000000000000000000078000000003c000000000000000000003c000000001e000000000000000000003c000000001e0000000000000000000078000000003c0000000000000000000078000000003c000000000000000000003c000000001e000000000000000000003c000000001e0000000000000000000038000000003c0000000000000000000018000000003c0000000000000000000078000000001e0000000000000000000078000000001e000000000000000000003c000000003c000000000000000000003c000000003c0000000000000000000078000000001e0000000000000000000078000000001e000000000000000000003c000000003c000000000000000000003c000000003c0000000000000000000078000000001e0000000000000000000078000000001e000000000000000000003c000000003c000000000000000000003c000000003c0000000000000000000078000000001e000000000000000000007980000000de000000000000000000003fe0000000fc000000000000000000001fe0000001fc000000000000000000007feccc0001fc00000000000000000000fffffe0000f000000000000000000000fffffe0000f0000000000000000000007fffff0000c0000000000000000000003333330000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C5 : Nat :=
  0x1800000000000000000000000000000030cccccccccc000000000000000000005bfffffffff2000000000000000000004accccccccc70000000000000000000028000000059f000000000000000000000a8000000602000000000000000000005a00000004ec0000000000000000000076a00000048400000000000000000000208000005a2e0000000000000000000022c80000600e00000000000000000000720168004e8400000000000000000000712bfe0048040000000000000000000023c8f005a20e00000000000000000000202ce906000e0000000000000000000070206484e8040000000000000000000070126684800400000000000000000000203d475a200e000000000000000000002003ac60000e000000000000000000007002e44e80040000000000000000000070014c48c00400000000000000000000200304a3800e0000000000000000000023302da3c00e0000000000000000000039998a0bc004000000000000000000000bfcd05380040000000000000000000043fc059cc00e0000000000000000000071984527800e00000000000000000000233012560004000000000000000000002001724f000400000000000000000000700007d3000e0000000000000000000070045b30f00e000000000000000000002001230f2004000000000000000000002017269c1004000000000000000000007000665cd00e000000000000000000007045a27c4f0e00000000000000000000201201ff520400000000000000000000217201ce0104000000000000000000007006007c4d0e00000000000000000000745a003c04fe000000000000000000002120007e1524000000000000000000003720005a0014000000000000000000004060001804de00000000000000000000f9a0003c004e00000000000000000000e333007e0144000000000000000000004fff805a00140000000000000000000033334cc333520000000000000000000000007fcfffda000000000000000000000000ccf3333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U5 : Nat :=
  0x1800000000000000000000000000000038cccccccccc000000000000000000007dfffffffffe000000000000000000007dffffffffff000000000000000000003fffffffffff000000000000000000001e33333337fe000000000000000000007600000007f8000000000000000000007e00000007fc000000000000000000003c000000019e000000000000000000003c000000001e0000000000000000000078000000003c0000000000000000000078000000003c000000000000000000003c000000001e000000000000000000003c000000001e0000000000000000000078000000003c0000000000000000000078000000003c000000000000000000003c000000001e000000000000000000003c000000001e0000000000000000000078000000003c0000000000000000000078000000003c000000000000000000003c000000001e000000000000000000003c000000001e0000000000000000000038000000003c0000000000000000000018000000003c0000000000000000000078000000001e0000000000000000000078000000001e000000000000000000003c000000003c000000000000000000003c000000003c0000000000000000000078000000001e0000000000000000000078000000001e000000000000000000003c000000003c000000000000000000003c000000003c0000000000000000000078000000001e0000000000000000000078000000001e000000000000000000003c000000003c000000000000000000003c000000003c0000000000000000000078000000001e000000000000000000007980000000fe000000000000000000003fe0000000fc000000000000000000001fe0000001fc000000000000000000007feccc1801fe00000000000000000000fffffe1c00fe00000000000000000000ffffff7eccfc000000000000000000007ffffffffffc0000000000000000000033337ffffffe000000000000000000000000ffffffbe000000000000000000000000ccf3333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C6 : Nat :=
  0x1800000000000000000000000000000030cccccccccc000000000000000000005bfffffffff2000000000000000000004accccccccc70000000000000000000028000000059f000000000000000000000a8000000602000000000000000000005a00000004ec0000000000000000000076a00000048400000000000000000000208000005a2e0000000000000000000022c80000600e00000000000000000000720168004e8400000000000000000000712bfe0048040000000000000000000023c8f005a20e00000000000000000000202ce906000e0000000000000000000070206484e8040000000000000000000070126684800400000000000000000000203d475a200e000000000000000000002003ac60000e000000000000000000007002e44e80040000000000000000000070014c48c00400000000000000000000200304a3800e00000000000000000000e3302da3c00e0000000000000000000189998a0bc004000000000000000000013ffcd053800400000000000000000000bffc059cc00e0000000000000000000099984527800e00000000000000000001f3301256000400000000000000000001c001724f000400000000000000000000800007d3000e0000000000000000000080045b30f00e00000000000000000001c001230f200400000000000000000001c017269c1004000000000000000000008000665cd00e000000000000000000008045a27c4f0e00000000000000000001c01201ff520400000000000000000001c17201ce0104000000000000000000008006007c4d0e00000000000000000000845a003c04fe00000000000000000001c120007e152400000000000000000001d720005a0014000000000000000000008060001804de00000000000000000000dda0003c004e000000000000000000000400007e014400000000000000000002f800005a0014000000000000000000038cccccc333520000000000000000000127ffffcfffda00000000000000000000ccccccf3333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U6 : Nat :=
  0x1800000000000000000000000000000038cccccccccc000000000000000000007dfffffffffe000000000000000000007dffffffffff000000000000000000003fffffffffff000000000000000000001e33333337fe000000000000000000007600000007f8000000000000000000007e00000007fc000000000000000000003c000000019e000000000000000000003c000000001e0000000000000000000078000000003c0000000000000000000078000000003c000000000000000000003c000000001e000000000000000000003c000000001e0000000000000000000078000000003c0000000000000000000078000000003c000000000000000000003c000000001e000000000000000000003c000000001e0000000000000000000078000000003c0000000000000000000078000000003c000000000000000000003c000000001e00000000000000000000fc000000001e00000000000000000001f8000000003c00000000000000000001fc000000003c00000000000000000000fc000000001e00000000000000000000f8000000001e00000000000000000001fc000000003c00000000000000000001fc000000003c00000000000000000000f8000000001e00000000000000000000f8000000001e00000000000000000001fc000000003c00000000000000000001fc000000003c00000000000000000000f8000000001e00000000000000000000f8000000001e00000000000000000001fc000000003c00000000000000000001fc000000003c00000000000000000000f8000000001e00000000000000000000f980000000fe00000000000000000001ffe0000000fc00000000000000000001ffe0000001fc00000000000000000000ffeccc1801fe00000000000000000000fffffe1c00fe00000000000000000000ffffff7eccfc00000000000000000003fffffffffffc00000000000000000003fffffffffffe00000000000000000001efffffffffbe00000000000000000000ccccccf3333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C7 : Nat :=
  0x60000000000000000000000000000000f30000000000000000000000000000016fe000000000000000000000000000012b2ccccccccc00000000000000000000a01ffffffff2000000000000000000008a0cccccccc700000000000000000001c8000000059f00000000000000000001ec800000060200000000000000000000a000000004ec0000000000000000000092a00000048400000000000000000001fc8000005a2e00000000000000000001c2c80000600e00000000000000000000820168004e8400000000000000000000812bfe00480400000000000000000001c3c8f005a20e00000000000000000001c02ce906000e0000000000000000000080206484e8040000000000000000000080126684800400000000000000000001c03d475a200e00000000000000000001c003ac60000e000000000000000000008002e44e80040000000000000000000080014c48c00400000000000000000001c00304a3800e00000000000000000001f3302da3c00e0000000000000000000119998a0bc004000000000000000000013ffcd053800400000000000000000000bffc059cc00e0000000000000000000099984527800e00000000000000000001f3301256000400000000000000000001c001724f000400000000000000000000800007d3000e0000000000000000000080045b30f00e00000000000000000001c001230f200400000000000000000001c017269c1004000000000000000000008000665cd00e000000000000000000008045a27c4f0e00000000000000000001c01201ff520400000000000000000001c17201ce0104000000000000000000008006007c4d0e00000000000000000000845a003c04fe00000000000000000001c120007e152400000000000000000001d720005a0014000000000000000000008060001804de00000000000000000000dda0003c004e000000000000000000000400007e014400000000000000000002f800005a0014000000000000000000038cccccc333520000000000000000000127ffffcfffda00000000000000000000ccccccf3333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U7 : Nat :=
  0x60000000000000000000000000000000f3000000000000000000000000000001ffe00000000000000000000000000001ffeccccccccc00000000000000000000fffffffffffe00000000000000000000fdffffffffff00000000000000000001ffffffffffff00000000000000000001fe33333337fe00000000000000000000fe00000007f800000000000000000000fe00000007fc00000000000000000001fc000000019e00000000000000000001fc000000001e00000000000000000000f8000000003c00000000000000000000f8000000003c00000000000000000001fc000000001e00000000000000000001fc000000001e00000000000000000000f8000000003c00000000000000000000f8000000003c00000000000000000001fc000000001e00000000000000000001fc000000001e00000000000000000000f8000000003c00000000000000000000f8000000003c00000000000000000001fc000000001e00000000000000000001fc000000001e00000000000000000001f8000000003c00000000000000000001fc000000003c00000000000000000000fc000000001e00000000000000000000f8000000001e00000000000000000001fc000000003c00000000000000000001fc000000003c00000000000000000000f8000000001e00000000000000000000f8000000001e00000000000000000001fc000000003c00000000000000000001fc000000003c00000000000000000000f8000000001e00000000000000000000f8000000001e00000000000000000001fc000000003c00000000000000000001fc000000003c00000000000000000000f8000000001e00000000000000000000f980000000fe00000000000000000001ffe0000000fc00000000000000000001ffe0000001fc00000000000000000000ffeccc1801fe00000000000000000000fffffe1c00fe00000000000000000000ffffff7eccfc00000000000000000003fffffffffffc00000000000000000003fffffffffffe00000000000000000001efffffffffbe00000000000000000000ccccccf3333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C8 : Nat :=
  0x60000000000000000000000000000000f33333333333000000000000000000016fffffffffe4800000000000000000012b3333333331c0000000000000000000a0000000001f400000000000000000008a000000002000000000000000000001c800000005bb00000000000000000001ec800000060700000000000000000000a000000004ef0000000000000000000092a00000048400000000000000000001fc8000005a2e00000000000000000001c2c80000600e00000000000000000000820168004e8400000000000000000000812bfe00480400000000000000000001c3c8f005a20e00000000000000000001c02ce906000e0000000000000000000080206484e8040000000000000000000080126684800400000000000000000001c03d475a200e00000000000000000001c003ac60000e000000000000000000008002e44e80040000000000000000000080014c48c00400000000000000000001c00304a3800e00000000000000000001f3302da3c00e0000000000000000000119998a0bc004000000000000000000013ffcd053800400000000000000000000bffc059cc00e0000000000000000000099984527800e00000000000000000001f3301256000400000000000000000001c001724f000400000000000000000000800007d3000e0000000000000000000080045b30f00e00000000000000000001c001230f200400000000000000000001c017269c1004000000000000000000008000665cd00e000000000000000000008045a27c4f0e00000000000000000001c01201ff520400000000000000000001c17201ce0104000000000000000000008006007c4d0e00000000000000000000845a003c04fe00000000000000000001c120007e152400000000000000000001d720005a0014000000000000000000008060001804de00000000000000000000dda0003c004e000000000000000000000400007e014400000000000000000002f800005a0014000000000000000000038cccccc333520000000000000000000127ffffcfffda00000000000000000000ccccccf3333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U8 : Nat :=
  0x60000000000000000000000000000000f3333333333300000000000000000001fffffffffff780000000000000000001ffffffffffffc0000000000000000000ffffffffffffc0000000000000000000fdffffffffff00000000000000000001ffffffffffff00000000000000000001fe33333337ff00000000000000000000fe00000007fb00000000000000000000fe00000007fc00000000000000000001fc000000019e00000000000000000001fc000000001e00000000000000000000f8000000003c00000000000000000000f8000000003c00000000000000000001fc000000001e00000000000000000001fc000000001e00000000000000000000f8000000003c00000000000000000000f8000000003c00000000000000000001fc000000001e00000000000000000001fc000000001e00000000000000000000f8000000003c00000000000000000000f8000000003c00000000000000000001fc000000001e00000000000000000001fc000000001e00000000000000000001f8000000003c00000000000000000001fc000000003c00000000000000000000fc000000001e00000000000000000000f8000000001e00000000000000000001fc000000003c00000000000000000001fc000000003c00000000000000000000f8000000001e00000000000000000000f8000000001e00000000000000000001fc000000003c00000000000000000001fc000000003c00000000000000000000f8000000001e00000000000000000000f8000000001e00000000000000000001fc000000003c00000000000000000001fc000000003c00000000000000000000f8000000001e00000000000000000000f980000000fe00000000000000000001ffe0000000fc00000000000000000001ffe0000001fc00000000000000000000ffeccc1801fe00000000000000000000fffffe1c00fe00000000000000000000ffffff7eccfc00000000000000000003fffffffffffc00000000000000000003fffffffffffe00000000000000000001efffffffffbe00000000000000000000ccccccf3333c000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C9 : Nat :=
  0x60000000000000000000000000000000f33333333333000000000000000000016fffffffffe4800000000000000000012b3333333331c0000000000000000000a0000000001f400000000000000000008a000000002000000000000000000001c800000005bb00000000000000000001ec800000060100000000000000000000a000000004eb8000000000000000000092a00000048380000000000000000001fc8000005a2100000000000000000001c2c80000600100000000000000000000820168004e8380000000000000000000812bfe00480380000000000000000001c3c8f005a20100000000000000000001c02ce90600010000000000000000000080206484e8038000000000000000000080126684800380000000000000000001c03d475a200100000000000000000001c003ac600001000000000000000000008002e44e80038000000000000000000080014c48c00380000000000000000001c00304a3800100000000000000000001f3302da3c0010000000000000000000119998a0bc003800000000000000000013ffcd053800380000000000000000000bffc059cc0010000000000000000000099984527800100000000000000000001f3301256000380000000000000000001c001724f000380000000000000000000800007d300010000000000000000000080045b30f00100000000000000000001c001230f200380000000000000000001c017269c1003800000000000000000008000665cd001000000000000000000008045a27c4f0100000000000000000001c01201ff520380000000000000000001c17201ce0103800000000000000000008006007c4d0100000000000000000000845a003c04f100000000000000000001c120007e152380000000000000000001d720005a0013800000000000000000008060001804d100000000000000000000dda0003c0041000000000000000000000400007e014380000000000000000002f800005a0016800000000000000000038cccccc333540000000000000000000127ffffcfffd900000000000000000000ccccccf3333b8000000000000000000000000000001a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U9 : Nat :=
  0x60000000000000000000000000000000f3333333333300000000000000000001fffffffffff780000000000000000001ffffffffffffc0000000000000000000ffffffffffffc0000000000000000000fdffffffffff00000000000000000001ffffffffffff00000000000000000001fe33333337ff00000000000000000000fe00000007ff80000000000000000000fe00000007ff80000000000000000001fc000000019f00000000000000000001fc000000001f00000000000000000000f8000000003f80000000000000000000f8000000003f80000000000000000001fc000000001f00000000000000000001fc000000001f00000000000000000000f8000000003f80000000000000000000f8000000003f80000000000000000001fc000000001f00000000000000000001fc000000001f00000000000000000000f8000000003f80000000000000000000f8000000003f80000000000000000001fc000000001f00000000000000000001fc000000001f00000000000000000001f8000000003f80000000000000000001fc000000003f80000000000000000000fc000000001f00000000000000000000f8000000001f00000000000000000001fc000000003f80000000000000000001fc000000003f80000000000000000000f8000000001f00000000000000000000f8000000001f00000000000000000001fc000000003f80000000000000000001fc000000003f80000000000000000000f8000000001f00000000000000000000f8000000001f00000000000000000001fc000000003f80000000000000000001fc000000003f80000000000000000000f8000000001f00000000000000000000f980000000ff00000000000000000001ffe0000000ff80000000000000000001ffe0000001ff80000000000000000000ffeccc1801ff00000000000000000000fffffe1c00ff00000000000000000000ffffff7eccff80000000000000000003ffffffffffff80000000000000000003fffffffffffe00000000000000000001efffffffffbf00000000000000000000ccccccf3333f8000000000000000000000000000001b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-! The word of double lap 0, written out in pieces. -/

def W0 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L,
   L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R,
   R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L,
   L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R]

def W1 : List Bool :=
  [R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, L, L,
   L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L]

def W2 : List Bool :=
  [L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R,
   L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R]

def W3 : List Bool :=
  [L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R,
   R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L, R, R, L, L]

def W4 : List Bool :=
  [L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L,
   L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L,
   L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R,
   L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R,
   L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, L, R, R, R, R, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L]

def W5 : List Bool :=
  [R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R,
   L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L]

def W6 : List Bool :=
  [L, R, L, L, R, R, R, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R,
   R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L,
   L, R, L, R, R, R, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R,
   R, L, L, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R]

def W7 : List Bool :=
  [L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R]

def W8 : List Bool :=
  [L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R]

def W9 : List Bool :=
  [R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R,
   L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def LW : List Bool :=
  W0 ++ (W1 ++ (W2 ++ (W3 ++ (W4 ++ (W5 ++ (W6 ++ (W7 ++ (W8 ++ (W9)))))))))

theorem hop0 : sim 2434 B0 8256 0 (isAt B1 8371 2) = true := by decide +kernel
theorem hop1 : sim 2434 B1 8371 2 (isAt B2 6470 2) = true := by decide +kernel
theorem hop2 : sim 2434 B2 6470 2 (isAt B3 5309 2) = true := by decide +kernel
theorem LW_eq : LW = lapW 0 := by decide +kernel

theorem leg0 : simW W0 B3 5309 2 0 (isAtV C1 6865 2 U1) = true := by decide +kernel
theorem leg1 : simW W1 C1 6865 2 U1 (isAtV C2 10435 2 U2) = true := by decide +kernel
theorem leg2 : simW W2 C2 10435 2 U2 (isAtV C3 10153 2 U3) = true := by decide +kernel
theorem leg3 : simW W3 C3 10153 2 U3 (isAtV C4 6059 0 U4) = true := by decide +kernel
theorem leg4 : simW W4 C4 6059 0 U4 (isAtV C5 5315 0 U5) = true := by decide +kernel
theorem leg5 : simW W5 C5 5315 0 U5 (isAtV C6 8147 0 U6) = true := by decide +kernel
theorem leg6 : simW W6 C6 8147 0 U6 (isAtV C7 10953 0 U7) = true := by decide +kernel
theorem leg7 : simW W7 C7 10953 0 U7 (isAtV C8 10149 2 U8) = true := by decide +kernel
theorem leg8 : simW W8 C8 10149 2 U8 (isAtV C9 4773 2 U9) = true := by decide +kernel
theorem leg9 : simW W9 C9 4773 2 U9 (isAtV E1 4797 2 Vis) = true := by decide +kernel

/-- double lap 0 follows the predicted word -/
theorem lap0 : Leg LW B3 5309 2 0 E1 4797 2 Vis :=
  (Leg.of_sim leg0).trans ((Leg.of_sim leg1).trans ((Leg.of_sim leg2).trans ((Leg.of_sim leg3).trans ((Leg.of_sim leg4).trans ((Leg.of_sim leg5).trans ((Leg.of_sim leg6).trans ((Leg.of_sim leg7).trans ((Leg.of_sim leg8).trans ((Leg.of_sim leg9))))))))))

def chkRow (S0 S1 v : Nat) (i : Nat) : Bool :=
  (List.range 136).all fun j =>
    (bd S1 ((i : Int) - 68) ((j : Int) - 68) == bd S0 (fx ((i : Int) - 68)) (fy ((j : Int) - 68)))
      || orb v 40 ((i : Int) - 68) ((j : Int) - 68)

theorem rows0 : (List.range 17).all (fun i => chkRow B3 E1 Vis (0 + i)) = true := by decide +kernel
theorem rows1 : (List.range 17).all (fun i => chkRow B3 E1 Vis (17 + i)) = true := by decide +kernel
theorem rows2 : (List.range 17).all (fun i => chkRow B3 E1 Vis (34 + i)) = true := by decide +kernel
theorem rows3 : (List.range 17).all (fun i => chkRow B3 E1 Vis (51 + i)) = true := by decide +kernel
theorem rows4 : (List.range 17).all (fun i => chkRow B3 E1 Vis (68 + i)) = true := by decide +kernel
theorem rows5 : (List.range 17).all (fun i => chkRow B3 E1 Vis (85 + i)) = true := by decide +kernel
theorem rows6 : (List.range 17).all (fun i => chkRow B3 E1 Vis (102 + i)) = true := by decide +kernel
theorem rows7 : (List.range 17).all (fun i => chkRow B3 E1 Vis (119 + i)) = true := by decide +kernel

theorem chk_all : chkD B3 E1 Vis = true := by
  rw [chkD, List.all_eq_true]
  intro i hi
  have hi := List.mem_range.1 hi
  have key : ∀ k, (List.range 17).all (fun i => chkRow B3 E1 Vis (17 * k + i)) = true → 17 * k ≤ i → i < 17 * k + 17 →
      chkRow B3 E1 Vis i = true := by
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
  simp only [← run_add] at h3
  have hS : Rel B3 5309 2 (Z 0) := h3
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
  have h1 := turn_lap (N + P) (32 * (3 + N) + 15) (by omega)
  have h2 := turn_lap (N + P) (32 * (3 + (N + P)) + 15) (by omega)
  have e1 : some (lapW (N + P))[32 * (3 + N) + 15]? = some V[15]? := by
    rw [hw, reps_get _ _ _ _ (by omega) (by decide)]
  have e2 : (lapW (N + P))[32 * (3 + (N + P)) + 15]? = w0[15]? := by
    rw [hw, List.getElem?_append_right (by rw [reps_length]; omega), reps_length,
      show 32 * (3 + (N + P)) + 15 - 32 * (3 + (N + P)) = 15 by omega,
      List.getElem?_append_left (by decide +kernel)]
  have h3 := h32 32 (tm (N + P) + (32 * (3 + N) + 15)) (by omega)
  rw [show tm (N + P) + (32 * (3 + N) + 15) + 32 * P = tm (N + P) + (32 * (3 + (N + P)) + 15) by omega,
    h1, h2] at h3
  have e1 := Option.some.inj e1
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at e1
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at e2
  rw [h3] at e2
  have : V[15]? = w0[15]? := e1.symm.trans e2
  exact absurd this (by decide +kernel)

/-- The highway is the case `P = 104`: the ant never settles into it. -/
theorem no_highway : ¬ ∃ N, ∀ t, N ≤ t → turn (t + 104) = turn t := never_periodic 104 (by decide)

theorem cells_count : cells.length = 11 ∧ cells.Nodup := by decide +kernel

end Langton

#print axioms Langton.never_periodic
#print axioms Langton.no_highway
#print axioms Langton.cells_count
