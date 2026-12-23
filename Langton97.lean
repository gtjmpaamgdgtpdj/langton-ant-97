/-
Langton's ant: a board with 97 black squares from which the ant never builds a highway.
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

/-- The 97 initially black squares, as (x, y); x grows to the east, y to the north. -/
def cells : List (Int × Int) :=
  [(-26, -5), (-26, -1), (-26, 3), (-26, 17), (-24, 19), (-24, 20), (-23, 4), (-23, 14), (-23, 20), (-23, 21),
   (-22, 4), (-22, 9), (-22, 12), (-22, 13), (-22, 19), (-22, 20), (-22, 22), (-21, -18), (-21, 22), (-20, -17),
   (-20, 21), (-19, -19), (-19, -8), (-19, -5), (-19, 20), (-18, 0), (-18, 5), (-18, 22), (-17, -11), (-16, -20),
   (-15, -19), (-13, 22), (-12, -20), (-12, -18), (-12, 21), (-11, 24), (-10, -23), (-10, 24), (-9, -23), (-9, 23),
   (-6, -20), (-6, 22), (-5, -19), (-5, 23), (-3, -21), (-3, 24), (-2, 24), (0, -20), (2, -20), (2, -16),
   (4, -22), (4, -18), (5, 20), (6, 24), (7, -20), (8, 22), (9, 23), (11, -20), (11, 24), (12, -18),
   (12, 24), (13, 23), (14, -15), (17, 19), (18, -17), (18, 20), (18, 24), (19, -18), (19, -15), (19, 19),
   (19, 23), (19, 24), (20, 3), (20, 12), (20, 20), (20, 23), (21, -19), (21, -14), (21, 0), (21, 10),
   (21, 13), (21, 18), (21, 21), (21, 22), (22, -18), (22, -11), (22, -5), (22, -2), (22, -1), (22, 3),
   (22, 9), (23, -17), (23, -16), (23, -4), (25, -8), (25, -4), (25, 6)]

/-- The ant starts at (-18, -20) facing north. -/
def start : State := { black := fun a c => cells.contains (a, c), x := -18, y := -20, dx := 0, dy := 1 }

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
   L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R,
   L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R,
   L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def w1 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, L, R, R, R, R, L, L, R, L, R]

def w2 : List Bool :=
  [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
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
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, L, R, R, R, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R,
   R, L, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, R, R, R, L, L, L, L, R, L, L, R, R, R, R, L, L, R, L, R]

def w5 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R,
   R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R]

def w6 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, L, R, R, R, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R,
   R, L, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, R, R, R, L, L, L, L, R, L, L, R, R, R, R, L, L, R, L, R]

def w7 : List Bool :=
  [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R,
   R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L,
   R, L, R]

def w8 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R,
   R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R]

def w9 : List Bool :=
  [R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R,
   L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def w10 : List Bool :=
  [R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L, R,
   R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R,
   L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L,
   R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R]

def w11 : List Bool :=
  [R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R,
   L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R]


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
  [⟨4, w0, 44, 7, 1, 0, 4, 0⟩,
   ⟨6, w1, 35, 45, 0, 1, 4, 4⟩,
   ⟨8, w2, 5, 45, 0, 1, 0, 4⟩,
   ⟨6, w3, -45, 36, -1, 0, -4, 4⟩,
   ⟨7, w0, -45, 6, -1, 0, -4, 0⟩,
   ⟨5, w4, -36, -44, 0, -1, -4, -4⟩,
   ⟨5, w5, 8, -44, 0, -1, 0, -4⟩,
   ⟨5, w6, 46, -35, 1, 0, 4, -4⟩,
   ⟨6, w7, 46, 5, 1, 0, 4, 0⟩,
   ⟨7, w3, 37, 47, 0, 1, 4, 4⟩,
   ⟨7, w8, 3, 47, 0, 1, 0, 4⟩,
   ⟨6, w1, -47, 38, -1, 0, -4, 4⟩,
   ⟨9, w7, -47, 8, -1, 0, -4, 0⟩,
   ⟨6, w9, -38, -46, 0, -1, -4, -4⟩,
   ⟨6, w10, 10, -46, 0, -1, 0, -4⟩,
   ⟨6, w11, 48, -37, 1, 0, 4, -4⟩]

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

def fx : Int → Int := fo (-23) 17
def fy : Int → Int := fo (-20) 20

def segOK (g : Seg) : Bool :=
  g.evW.all (fun e => okc (-23) 17 e.1 (g.sx + g.ux) && okc (-20) 20 e.2.1 (g.sy + g.uy))
  && ((g.uy == 0 && g.evV.all fun e => okr (-23) 17 e.1 g.sx g.ux g.a && okc (-20) 20 e.2.1 g.sy)
    || (g.ux == 0 && g.evV.all fun e => okc (-23) 17 e.1 g.sx && okr (-20) 20 e.2.1 g.sy g.uy g.a))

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
      cases hs : side (-23) 17 g.sx g.ux a
      · right
        exact ⟨fun j hj e he => and_congr ((okr_false (by decide) (hv e he).1 m a hs).1 j hj) (okc_spec (by decide) (hv e he).2 m c),
          fun e he h' => (okr_false (by decide) (hv e he).1 m a hs).2 h'.1⟩
      · left
        exact ⟨fun j hj e he => and_congr ((okr_true (by decide) (hv e he).1 m a hs).1 j hj) (okc_spec (by decide) (hv e he).2 m c),
          fun e he h' => (okr_true (by decide) (hv e he).1 m a hs).2 h'.1⟩
    · rw [h0]
      simp only [Int.mul_zero, Int.add_zero]
      cases hs : side (-20) 20 g.sy g.uy c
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

theorem segs_chain : chain segs 44 7 1 0 4 0 (48, 7, 1, 0, 4, 0) = true := by decide +kernel

theorem partner (m : Nat) (a c : Int) : T (m + 1) a c = T m (fx a) (fy c) := by
  unfold T
  rw [vl_flatMap, vl_flatMap]
  exact flatMap_congr' _ _ _ fun g hg => seg_partner g (List.all_eq_true.1 segs_ok g hg) m a c

/-! ## The induction over double laps -/

def tm : Nat → Nat
  | 0 => 25739
  | m + 1 => tm m + (lapW m).length

def Z (m : Nat) : State := run (tm m) start

theorem run_add (n k : Nat) : ∀ s, run (n + k) s = run k (run n s) := by
  induction n with
  | zero => intro s; rw [Nat.zero_add]; rfl
  | succ n ih => intro s; rw [Nat.succ_add]; exact ih _

theorem Z_succ (m) : Z (m + 1) = run (lapW m).length (Z m) := run_add _ _ _

def Pos (m : Nat) : Prop := (Z m).x = 44 + m * 4 ∧ (Z m).y = 7 + m * 0 ∧ (Z m).dx = 1 ∧ (Z m).dy = 0

structure Inv (m : Nat) : Prop where
  pos : Pos m
  fol : foll (lapW m) (Z m)
  col : ∀ a c, (∃ k, T (m + 1 + k) a c ≠ []) → (Z (m + 1)).black a c = (Z m).black (fx a) (fy c)

theorem evZ (m) (h : Pos m) : evS (lapW m) (Z m) = segs.flatMap (segE m) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [evS, h1, h2, h3, h4]
  exact (chain_spec m _ _ _ _ _ _ segs _ _ _ _ _ _ segs_chain).1

theorem finZ (m) (h : Pos m) : finS (lapW m) (Z m) = (48 + (m : Int) * 4, 7 + (m : Int) * 0, 1, 0) := by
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
  0xc1840606000000000000000000000001822000880000000000000000000000020010004084c0000000000000000000020000000101200000000000000000000140020000027000000000000000000000a000000000500000000000000000000200000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000020000000000400000000000000000000100000000004000000000000000000000000000000000000000000000000000020000000000000000000000000000000400000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000400000000000000000000000000000000600000000000000000000500000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000040000000000000000000004000000000004000000000000000000040000000000000000000000000000000000000000000000000000000000000028000000000000000000000000000000040000000002040000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000084000000000000000000000000000008000040000000000000000000000000084000000001000000000000000000000481010001008000000000000000000002000000802200000000000000000000000088504110000000000000000000000000000200000000000000000000000000000100000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B1 : Nat :=
  0x300000000000000000000000000000007981e606000000000000000000000000b667d99990000000000000000000000094b9e0e2e000000000000000000000005866f0519c4c00000000000000000000448080401c1200000000000000000000f2422040002700000000000000000000e340e6400005000000000000000000005c898a80000000000000000000000000500e4300000040000000000000000000a00441400000000000000000000000008803e520000000000000000000000000440065a0000200000000000000000000520000c0000400000000000000000000f2000180000400000000000000000001640000000000000000000000000000011800000000000000000000000000000080000000000400000000000000000000a000000000000000000000000000000146000000000000000000000000000003190000000000000000000000000000008380000000400000000000000000000092800000000600000000000000000000cc000000000040000000000000000000c50000000000000000000000000000014480000000000000000000000000000116800000004000000000000000000000830000000000400000000000000000002600000000000000000000000000000140000000000000000000000000000003c000000000000000000000000000000020000000002040000000000000000000a0000000000000000000000000000001419800000000000000000000000000031f240000002000000000000000000000938e0000000000000000000000000000927a0000000000000000000000000000bf606000008000000000000000000000a24c900000000000000000000000000145dbbe0066000000000000000000000130fc8d00c900000000000000000000011cfcd0816380000000000000000000010adf20811e800000000000000000000042f1310090100000000000000000000291b25c00a23800000000000000000003894c418200880000000000000000000133c269591c4400000000000000000000cc93e78e79b4000000000000000000000066107986180000000000000000000000000000c03000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B2 : Nat :=
  0xc000000000000000000000000000000186661999980000000000000000000002dc9ff27264ccc00000000000000000025607981809f9200000000000000000014301cc0c04cc7000000000000000000054a060829e07d0000000000000000002d866f051b04800000000000000000003b48080405c3ec0000000000000000001124220404704400000000000000000010340e640244ae00000000000000000039c898a801841a0000000000000000003900e430000e14000000000000000000120044140001a400000000000000000004803e5200004e0000000000000000002c40065a00001a0000000000000000005520000c000190000000000000000000472000180003c4000000000000000000264000000005e2000000000000000000098000000004620000000000000000005800000000044e0000000000000000007200000000071a000000000000000000246000000000900000000000000000002990000000386400000000000000000058380000006e8e0000000000000000007128000000b5da00000000000000000044c000000090940000000000000000004450000000510400000000000000000024480000001f0e0000000000000000002d68000000a91a0000000000000000007030000000f0940000000000000000007c6000000051c4000000000000000000240000000031c8000000000000000000220000000007100000000000000000005e00000000650c0000000000000000007200000000c4a800000000000000000024198000016d3000000000000000000029f24000012c100000000000000000005938e00000a4c80000000000000000007127a00000362800000000000000000043f60600017ad00000000000000000004224c90001fa80000000000000000000245dbbe0069e200000000000000000000b0fc8d00c911000000000000000000009cfcd081630d000000000000000000008adf20811e760000000000000000000082f1310090320000000000000000000311b25c00a21f000000000000000000004946418200870000000000000000000be7ef69591c120000000000000000000e322d0c38c30a000000000000000000049919840661a900000000000000000003327f984f84ed000000000000000000000199e786199e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B3 : Nat :=
  0x3000000000000000000000000000000079999e66666000000000000000000000b7ffe7fffc933300000000000000000095998666663ffc80000000000000000050b402d2d31331c0000000000000000045fc1bf3f08167c00000000000000000e4781de1e04180800000000000000000f67a06c8e9e13b00000000000000000050866f051b05210000000000000000004948080405c38b800000000000000000ff242204047043800000000000000000e0340e640244ad00000000000000000041c898a80184190000000000000000004100e430000e13800000000000000000e20044140001af80000000000000000144803e520000590000000000000000010c40065a00003d0000000000000000009520000c0001b3800000000000000000b72000180003cf800000000000000001de4000000005db000000000000000001fd80000000044f000000000000000000bc0000000004410000000000000000009a000000000731000000000000000001f46000000000e3800000000000000001c990000000384b80000000000000000098380000006e55000000000000000000b128000000b549000000000000000000e4c0000000901b8000000000000000002450000000514b80000000000000000104480000001f9d000000000000000001cd68000000a9790000000000000000008030000000f0938000000000000000008c6000000051c3800000000000000001c40000000031cd000000000000000001c200000000071900000000000000000092000000006513800000000000000000a900000000c4af800000000000000001cd198000016d39000000000000000001cff24000012c3d0000000000000000009638e00000a4ff8000000000000000004827a00000363b80000000000000000051360600017acd0000000000000000005084c90001fa89000000000000000000291dbbe0069e308000000000000000000817c8d00c91228000000000000000006947cd081630c700000000000000000098cdf20811e742000000000000000001299f13100903020000000000000000012cfb25c00a2187000000000000000000b8146413a0087f000000000000000000c37ef69951f1920000000000000000010da2d0d74c780a000000000000000003e690005380fe6f0000000000000000038c8c063600b4270000000000000000013fc664891860a2000000000000000000cc93fcc27ffc0a000000000000000000006661819865a900000000000000000000000000000fed0000000000000000000000000000019e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B4 : Nat :=
  0xc000000000000000000000000000000186666199999800000000000000000002dfffcfffffe4ccc0000000000000000256664999998ff9200000000000000001400018000b44cc700000000000000000540000000ff807d00000000000000002d0b402d2d79008000000000000000003b5fc1bf3f3816ec0000000000000000104781de1e04180400000000000000001167a06c8e9e13ae0000000000000000390866f051b0520e000000000000000038948080405c3884000000000000000011f24220404704040000000000000000100340e640244ace0000000000000000381c898a8018418e000000000000000054100e430000e10400000000000000004620044140001ac40000000000000000244803e52000058e000000000000000008c40065a00003ce000000000000000059520000c0001b0400000000000000007372000180003cc4000000000000000021e4000000005da2000000000000000023d80000000044e2000000000000000073c000000000440e000000000000000071a000000000730e00000000000000002346000000000e04000000000000000020990000000384840000000000000000718380000006e54e00000000000000007f128000000b548e0000000000000000464c00000009018400000000000000004f4500000005148400000000000000002f4480000001f9ce000000000000000026d68000000a978e00000000000000007c030000000f0904000000000000000070c6000000051c0400000000000000002040000000031cce0000000000000000202000000000718e00000000000000007120000000065104000000000000000072900000000c4ac4000000000000000020d198000016d38e000000000000000020ff24000012c3ce000000000000000077638e00000a4fc4000000000000000071027a0330036384000000000000000042136067c817acce00000000000000004c884c831c1fa89a00000000000000002591dba89469e310000000000000000031017c88a0c91224000000000000000058147cd3c9630c620000000000000000448cdf27451e742a00000000000000002299f1321490301c00000000000000000acfb258a8a2180800000000000000005b8146443a00878800000000000000007437ef6cf51f191c000000000000000020da2d0af4c7809c00000000000000003169c035380fe68800000000000000004489e078600b42080000000000000000fe9ff0fedc000adc0000000000000000f3a2d0b65e0000b400000000000000005df00000ff0002a00000000000000000328c00602d180028000000000000000007c66649999266a400000000000000000093ffcffff3ffb4000000000000000000666619998666180000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B5 : Nat :=
  0x30000000000000000000000000000000799999e6666660000000000000000000b7fffe7ffffc933300000000000000009599986666663ffc800000000000000050000b4000031331c00000000000000045000fc00000e167c000000000000000e400078000b441808000000000000000f640030000ff813b0000000000000000500b402d2d7901210000000000000000495fc1bf3f38168b8000000000000000fe4781de1e0418038000000000000000e167a06c8e9e13a10000000000000000410866f051b05201000000000000000040948080405c38838000000000000000e1f24220404704038000000000000001500340e640244ac10000000000000001181c898a80184181000000000000000094100e430000e1038000000000000000b620044140001ac38000000000000001dc4803e5200005810000000000000001fcc40065a00003c10000000000000000bd520000c0001b0380000000000000009b72000180003cc08000000000000001f1e4000000005da40000000000000001c3d80000000044e7000000000000000083c0000000004401000000000000000081a00000000073010000000000000001c346000000000e038000000000000001c0990000000384838000000000000000818380000006e54100000000000000008f128000000b54810000000000000000e64c00000009018380000000000000002f4500000005148380000000000000010f4480000001f9c10000000000000001c6d68000000a978100000000000000008c030000000f0903800000000000000080c6000000051c038000000000000001c040000000031cc10000000000000001c02000000000718100000000000000008120000000065103800000000000000082900000000c4ac38000000000000001c0d198000016d3810000000000000001c0ff24000012c3c1000000000000000687638e00000a4fc38000000000000007c1027a033003638f800000000000000462136067c817acd90000000000000004fc884c831c1fa8bd0000000000000002f591dba89469e33f800000000000000271017c88a0c9123b8000000000000007d8147cd3c9630c6d0000000000000007348cdf27451e742900000000000000021a99f1321490301880000000000000023ecfb258a8a2180a80000000000000073f8146443a00878700000000000000071c37ef6cf51f1902000000000000000230da2d0af4c7808200000000000000021169c035380fe68700000000000000070489e078600b427f00000000000000075c9ff0fedc000a92000000000000000201a2d0b65e00000a000000000000000376fc0030ff0c026f0000000000000000109e00782d1e0027000000000000000be1ff00fc003f00a2000000000000000e322d00b4002d000a00000000000000049f199986666199a90000000000000003327fff9fffe7ffed0000000000000000019999e66679999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B6 : Nat :=
  0xc0000000000000000000000000000001e6666619999998000000000000000002dffffcffffffe4ccc000000000000003d666649999998ff9200000000000000140000180000b44cc700000000000000364000000000ff807d000000000000005c0000b4000079008000000000000000495000fc00003e16ec00000000000000fe400078000b44180400000000000000e1640030000ff813ae000000000000004100b402d2d790120e000000000000004095fc1bf3f381688400000000000000e1e4781de1e04180040000000000000150167a06c8e9e13a0e000000000000011810866f051b05200e00000000000000940948080405c3880400000000000000b61f2422040470400400000000000001dd00340e640244ac0e00000000000001fd81c898a80184180e00000000000000bd4100e430000e1004000000000000009b620044140001ac0400000000000001f1c4803e520000580e00000000000001c3cc40065a00003c3e0000000000000083d520000c0001b0640000000000000081b72000180003ccf400000000000001c31e4000000005daf200000000000001c03d80000000044e6200000000000000803c0000000004403e00000000000000801a0000000007300e00000000000001c0346000000000e00400000000000001c00990000000384804000000000000008018380000006e540e000000000000008cf128000000b5480e00000000000000e664c0000000901804000000000000002ff450000000514804000000000000010ff4480000001f9c0e00000000000001c66d68000000a9780e000000000000008cc030000000f0900400000000000000800c6000000051c00400000000000001c0040000000031cc0e00000000000001c0020000000007180e0000000000000080120000000065100400000000000000802900000000c4ac0400000000000001c00d198000016d380e00000000000001c00ff24000012c3c0e00000000000000807638e00000a4fc04000000000000008c1027a033003638c400000000000000e62136067c817acd8e000000000000002fc884c831c1fa8bce000000000000010f591dba89469e33c400000000000001c71017c88a0c912384000000000000008d8147cd3c9630c6ce000000000000008348cdf27451e7429a00000000000001c1a99f13214903019000000000000001c3ecfb258a8a2180a40000000000000083f8146443a00878620000000000000081c37ef6cf51f1902a00000000000001c30da2d0af4c78081c00000000000001c1169c035380fe68080000000000000080489e078600b427880000000000000085c9ff0fedc000a91c00000000000001c01a2d0b65e000009c00000000000001d16fc0030ff0c02688000000000000008489e00782d1e0020800000000000000dc9ff00fc003f00adc0000000000000101a2d00b4002d000b400000000000003e6f0000000000002a0000000000000038c8c00060001800028000000000000013fc6666499992666a400000000000000cc93fffcffff3fffb4000000000000000066666199986666180000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B7 : Nat :=
  0x30000000000000000000000000000001f999999e666666600000000000000001f7ffffe7fffffc933300000000000000559999866666663ffc80000000000002d00000b40000031331c0000000000003850000fc000000e167c0000000000001040000780000b4418080000000000001164000300000ff813b00000000000003900000b4000079012100000000000003895000fc00003e168b800000000000011e400078000b4418038000000000000101640030000ff813a1000000000000038100b402d2d7901201000000000000054095fc1bf3f38168838000000000000461e4781de1e04180038000000000000250167a06c8e9e13a01000000000000009810866f051b05200100000000000005940948080405c3880380000000000007361f24220404704003800000000000021d00340e640244ac01000000000000023d81c898a801841801000000000000073d4100e430000e1003800000000000071b620044140001ac038000000000000231c4803e52000058010000000000000203cc40065a00003c310000000000000703d520000c0001b0638000000000000701b72000180003ccf080000000000002031e4000000005daf400000000000002003d80000000044e6700000000000007003c0000000004403100000000000007001a000000000730010000000000000200346000000000e00380000000000002000990000000384803800000000000070018380000006e540100000000000007ccf128000000b54801000000000000046664c000000090180380000000000004fff45000000051480380000000000002fff4480000001f9c0100000000000002666d68000000a9780100000000000007ccc030000000f0900380000000000007000c6000000051c0038000000000000200040000000031cc01000000000000020002000000000718010000000000000700120000000065100380000000000007002900000000c4ac0380000000000002000d198000016d380100000000000002000ff24000012c3c0100000000000007007638e00000a4fc0380000000000007cc1027a033003638c380000000000004662136067c817acd8100000000000004ffc884c831c1fa8bc100000000000002ff591dba89469e33c380000000000002671017c88a0c91238f80000000000007cd8147cd3c9630c6d9000000000000070348cdf27451e742bd0000000000000201a99f1321490301bf8000000000000203ecfb258a8a2180bb8000000000000703f8146443a008786d0000000000000701c37ef6cf51f1902900000000000002030da2d0af4c7808188000000000000201169c035380fe680a8000000000000700489e078600b427870000000000000705c9ff0fedc000a90200000000000002001a2d0b65e000008200000000000002116fc0030ff0c02687000000000000070489e00782d1e0027f000000000000075c9ff00fc003f00a920000000000000201a2d00b4002d0000a0000000000000376fc00030000c0026f00000000000000109e00078001e000270000000000000be1ff000fc003f000a20000000000000e322d000b4002d0000a000000000000049f19999866661999a900000000000003327ffff9fffe7fffed000000000000000199999e666799999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B8 : Nat :=
  0x3000000000000000000000000000000078000000000000000000000000000000b40000000000000000000000000000009666666619999999800000000000000055fffffcfffffffe4ccc0000000000004566666499999998ff92000000000000e4000001800000b44cc7000000000000f6400000000000ff807d0000000000005000000b4000007900800000000000004950000fc000003e16ec000000000000fe40000780000b441804000000000000e164000300000ff813ae0000000000004100000b40000790120e0000000000004095000fc00003e16884000000000000e1e400078000b4418004000000000001501640030000ff813a0e00000000000118100b402d2d7901200e00000000000094095fc1bf3f38168804000000000000b61e4781de1e04180004000000000001dd0167a06c8e9e13a00e000000000001fd810866f051b052000e000000000000bd40948080405c3880040000000000009b61f242204047040004000000000001f1d00340e640244ac00e000000000001c3d81c898a801841800e00000000000083d4100e430000e1000400000000000081b620044140001ac004000000000001c31c4803e5200005800e000000000001c03cc40065a00003c33e000000000000803d520000c0001b0664000000000000801b72000180003ccff4000000000001c031e4000000005daff2000000000001c003d80000000044e6620000000000008003c00000000044033e0000000000008001a00000000073000e000000000001c00346000000000e0004000000000001c000990000000384800400000000000080018380000006e5400e0000000000008ccf128000000b54800e000000000000e6664c000000090180040000000000002fff45000000051480040000000000010fff4480000001f9c00e000000000001c666d68000000a97800e0000000000008ccc030000000f0900040000000000008000c6000000051c0004000000000001c00040000000031cc00e000000000001c000200000000071800e000000000000800120000000065100040000000000008002900000000c4ac004000000000001c000d198000016d3800e000000000001c000ff24000012c3c00e0000000000008007638e00000a4fc0040000000000008cc1027a033003638c04000000000000e662136067c817acd80e0000000000002ffc884c831c1fa8bc0e0000000000010ff591dba89469e33c04000000000001c671017c88a0c91238c40000000000008cd8147cd3c9630c6d8e00000000000080348cdf27451e742bce000000000001c01a99f1321490301bc4000000000001c03ecfb258a8a2180b84000000000000803f8146443a008786ce000000000000801c37ef6cf51f19029a000000000001c030da2d0af4c7808190000000000001c01169c035380fe680a4000000000000800489e078600b427862000000000000805c9ff0fedc000a902a000000000001c001a2d0b65e0000081c000000000001c116fc0030ff0c02680800000000000080489e00782d1e00278800000000000085c9ff00fc003f00a91c000000000001c01a2d00b4002d00009c000000000001d16fc00030000c0026880000000000008489e00078001e000208000000000000dc9ff000fc003f000adc00000000000101a2d000b4002d0000b4000000000003e6f000000000000002a00000000000038c8c00006000180000280000000000013fc666664999926666a4000000000000cc93ffffcffff3ffffb4000000000000006666661999866666180000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B9 : Nat :=
  0x3000000000000000000000000000000079999999e66666666000000000000000b7fffffe7ffffffc933300000000000095999998666666663ffc8000000000005000000b400000031331c000000000004500000fc0000000e167c00000000000e4000007800000b44180800000000000f6400003000000ff813b0000000000005000000b4000007901210000000000004950000fc000003e168b800000000000fe40000780000b441803800000000000e164000300000ff813a10000000000004100000b4000079012010000000000004095000fc00003e16883800000000000e1e400078000b4418003800000000001501640030000ff813a0100000000000118100b402d2d7901200100000000000094095fc1bf3f38168803800000000000b61e4781de1e04180003800000000001dd0167a06c8e9e13a001000000000001fd810866f051b0520001000000000000bd40948080405c3880038000000000009b61f242204047040003800000000001f1d00340e640244ac001000000000001c3d81c898a801841800100000000000083d4100e430000e1000380000000000101b620044140001ac003800000000002031c4803e52000058001000000000002003cc40065a00003c331000000000007003d520000c0001b0663800000000007001b72000180003ccff08000000000020031e4000000005daff40000000000020003d80000000044e6670000000000070003c0000000004403310000000000070001a000000000730001000000000002000346000000000e00038000000000020000990000000384800380000000000700018380000006e54001000000000007cccf128000000b54800100000000000466664c00000009018003800000000004ffff4500000005148003800000000002ffff4480000001f9c0010000000000026666d68000000a978001000000000007cccc030000000f0900038000000000070000c6000000051c0003800000000002000040000000031cc00100000000000200002000000000718001000000000007000120000000065100038000000000070002900000000c4ac0038000000000020000d198000016d380010000000000020000ff24000012c3c0010000000000070007638e00000a4fc003800000000007ccc1027a033003638c038000000000046662136067c817acd801000000000004fffc884c831c1fa8bc01000000000002fff591dba89469e33c038000000000026671017c88a0c91238c3800000000007ccd8147cd3c9630c6d8100000000000700348cdf27451e742bc1000000000002001a99f1321490301bc3800000000002003ecfb258a8a2180b8f800000000007003f8146443a008786d9000000000007001c37ef6cf51f1902bd0000000000020030da2d0af4c78081bf800000000002001169c035380fe680bb800000000007000489e078600b42786d000000000007005c9ff0fedc000a90290000000000020001a2d0b65e000008188000000000020116fc0030ff0c02680a80000000000700489e00782d1e00278700000000000705c9ff00fc003f00a902000000000002001a2d00b4002d000082000000000002116fc00030000c0026870000000000070489e00078001e00027f0000000000075c9ff000fc003f000a9200000000000201a2d000b4002d00000a00000000000376fc000030000c00026f000000000000109e000078001e00002700000000000be1ff0000fc003f0000a200000000000e322d0000b4002d00000a0000000000049f1999998666619999a9000000000003327fffff9fffe7ffffed00000000000001999999e6667999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def B10 : Nat :=
  0xc000000000000000000000000000000186666666199999999800000000000002dffffffcffffffffe4ccc0000000000256666664999999998ff9200000000001400000018000000b44cc700000000000540000000000000ff807d00000000002d000000b400000079008000000000003b500000fc0000003e16ec0000000000104000007800000b4418040000000000116400003000000ff813ae000000000039000000b400000790120e000000000038950000fc000003e16884000000000011e40000780000b4418004000000000010164000300000ff813a0e000000000038100000b400007901200e000000000054095000fc00003e1688040000000000461e400078000b4418000400000000002501640030000ff813a00e0000000000098100b402d2d79012000e0000000000594095fc1bf3f38168800400000000007361e4781de1e041800004000000000021d0167a06c8e9e13a000e000000000023d810866f051b0520000e000000000073d40948080405c3880004000000000071b61f24220404704000040000000000231d00340e640244ac000e0000000000203d81c898a8018418000e0000000000703d4100e430000e1000040000000000701b620044140001ac000400000000002031c4803e52000058000e00000000002003cc40065a00003c333e00000000007003d520000c0001b0666400000000007001b72000180003ccfff4000000000020031e4000000005dafff2000000000020003d80000000044e6662000000000070003c000000000440333e000000000070001a000000000730000e0000000000a000346000000000e00004000000000040000990000000384800040000000000800018380000006e54000e00000000008cccf128000000b548000e0000000000e66664c00000009018000400000000002ffff4500000005148000400000000010ffff4480000001f9c000e0000000001c6666d68000000a978000e00000000008cccc030000000f0900004000000000080000c6000000051c000040000000001c000040000000031cc000e0000000001c00002000000000718000e00000000008000120000000065100004000000000080002900000000c4ac00040000000001c0000d198000016d38000e0000000001c0000ff24000012c3c000e000000000080007638e00000a4fc000400000000008ccc1027a033003638c0040000000000e6662136067c817acd800e00000000002fffc884c831c1fa8bc00e00000000010fff591dba89469e33c0040000000001c6671017c88a0c91238c0400000000008ccd8147cd3c9630c6d80e0000000000800348cdf27451e742bc0e0000000001c001a99f1321490301bc040000000001c003ecfb258a8a2180b8c400000000008003f8146443a008786d8e00000000008001c37ef6cf51f1902bce0000000001c0030da2d0af4c78081bc40000000001c001169c035380fe680b8400000000008000489e078600b42786ce00000000008005c9ff0fedc000a9029a0000000001c0001a2d0b65e0000081900000000001c0116fc0030ff0c02680a40000000000800489e00782d1e00278620000000000805c9ff00fc003f00a902a0000000001c001a2d00b4002d000081c0000000001c116fc00030000c0026808000000000080489e00078001e0002788000000000085c9ff000fc003f000a91c0000000001c01a2d000b4002d000009c0000000001d16fc000030000c000268800000000008489e000078001e00002080000000000dc9ff0000fc003f0000adc000000000101a2d0000b4002d00000b40000000003e6f00000000000000002a000000000038c8c00000600018000002800000000013fc66666649999266666a40000000000cc93fffffcffff3fffffb4000000000000666666619998666666180000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def E1 : Nat :=
  0xc000000000000000000000000000000186666666619999999998000000000002dfffffffcfffffffffe4ccc0000000025666666649999999998ff9200000000140000000180000000b44cc700000000054000000000000000ff807d000000002d0000000b40000000790080000000003b5000000fc00000003e16ec0000000010400000078000000b4418040000000011640000030000000ff813ae00000000390000000b4000000790120e00000000389500000fc0000003e168840000000011e4000007800000b4418004000000001016400003000000ff813a0e00000000381000000b4000007901200e00000000540950000fc000003e16880400000000461e40000780000b4418000400000000250164000300000ff813a00e00000000098100000b4000079012000e00000000594095000fc00003e1688004000000007361e400078000b4418000040000000021d01640030000ff813a000e0000000023d8100b402d2d790120000e0000000073d4095fc1bf3f38168800040000000071b61e4781de1e041800000400000000231d0167a06c8e9e13a0000e00000000203d810866f051b05200000e00000000703d40948080405c3880000400000000701b61f24220404704000004000000002031d00340e640244ac0000e000000002003d81c898a80184180000e000000007003d4100e430000e1000004000000007001b620044140001ac000040000000020031c4803e520000580000e0000000020003cc40065a00003c3333e0000000070003d520000c0001b0666640000000070001b72000180003ccffff400000000200031e4000000005daffff200000000200003d80000000044e6666200000000700003c0000000004403333e00000000700001a0000000007300000e00000000a0000346000000000e00000400000000400000990000000384800004000000008000018380000006e540000e000000008ccccf128000000b5480000e00000000e666664c0000000901800004000000002fffff450000000514800004000000010fffff4480000001f9c0000e00000001c66666d68000000a9780000e000000008ccccc030000000f0900000400000000800000c6000000051c00000400000001c0000040000000031cc0000e00000001c0000020000000007180000e0000000080000120000000065100000400000000800002900000000c4ac0000400000001c00000d198000016d380000e00000001c00000ff24000012c3c0000e00000000800007638e00000a4fc00004000000008cccc1027a033003638c000400000000e66662136067c817acd8000e000000002ffffc884c831c1fa8bc000e000000010ffff591dba89469e33c000400000001c66671017c88a0c91238c004000000008cccd8147cd3c9630c6d800e000000008000348cdf27451e742bc00e00000001c0001a99f1321490301bc00400000001c0003ecfb258a8a2180b8c040000000080003f8146443a008786d80e0000000080001c37ef6cf51f1902bc0e00000001c00030da2d0af4c78081bc0400000001c0001169c035380fe680b8c40000000080000489e078600b42786d8e0000000080005c9ff0fedc000a902bce00000001c00001a2d0b65e0000081bc400000001c00116fc0030ff0c02680b84000000008000489e00782d1e002786ce000000008005c9ff00fc003f00a9029a00000001c0001a2d00b4002d0000819000000001c0116fc00030000c002680a400000000800489e00078001e0002786200000000805c9ff000fc003f000a902a00000001c001a2d000b4002d0000081c00000001c116fc000030000c000268080000000080489e000078001e000027880000000085c9ff0000fc003f0000a91c00000001c01a2d0000b4002d0000009c00000001d16fc0000030000c00002688000000008489e0000078001e0000020800000000dc9ff00000fc003f00000adc0000000101a2d00000b4002d000000b400000003e6f0000000000000000002a0000000038c8c00000060001800000028000000013fc6666666499992666666a400000000cc93ffffffcffff3ffffffb4000000000066666666199986666666180000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- squares visited during double lap 0 -/
def Vis : Nat :=
  0xc0000000000000000000000000000001c6666666619999999998000000000003ffffffffeffffffffffcccc000000003fffffffffffffffffffffde000000001fffffffffffffffffff7fff000000000fffffffffffffffffffffff000000003ffffffffffffffffffdfffc000000003fe666666fd9999999b1fffc000000001fe00000070000000000dffc000000001ff000000300000000001ffe000000003ff000000000000000001ffe000000003fe00000000000000000067c000000001fe00000000000000000007c000000001f00000000000000000000fe000000003f80000000000000000000fe0000000077800000000000000000007c000000007f000000000000000000007c000000003c00000000000000000000fe000000001e00000000000000000000fe000000007e000000000000000000007c000000007f000000000000000000007c000000003f80000000000000000000fe000000003fc0000000000000000000fe000000007fc00000000000000000007c000000007f800000000000000000007c000000003f00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f000000000000000000007c000000003e00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f000000000000000000007c000000003e00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f00000000000000000000fc000000003e00000000000000000000fe000000003e000000000000000000007e000000007f00000000000000000000fe000000007f00000000000000000000fe00000000be000000000000000000007c00000000fc000000000000000000007c00000000f800000000000000000000fe00000000fc00000000000000000000fe00000000fc000000000000000000007c000000007f000000000000000000007c00000001ff00000000000000000000fe00000001fe00000000000000000000fe00000000fc000000000000000000007c00000000f8000000000000000000007c00000001fc00000000000000000000fe00000001fc00000000000000000000fe00000000f8000000000000000000007c00000000f8000000000000000000007c00000001fc00000000000000000000fe00000001fc00000000000000000000fe00000000f8000000000000000000007c00000000fc000000000000000000007c00000000fc00000000000000000000fe000000007f00000000000000000000fe00000001ff000000000000000000007c00000001fe000000000000000000007c00000000fc00000000000000000000fe00000000f800000000000000000000fe00000001fc000000000000000000007c00000001fc000000000000000000007c00000000f800000000000000000000fe00000000f800000000000000000000fe00000001fc000000000000000000007c00000001fc00000000000000000000fc00000000f800000000000000000001fe00000000f800000000000000000003fe00000001fc00000000000000000003fc00000001fc00000000000000000001fc00000000f800000000000000000000fe00000000f8000000000000000000007e00000001fc000000000000000000007800000001fc000000000000000000003c00000000f800000000000000000000fe00000000f800000000000000000001ee00000001fc00000000000000000001fc00000001fc00000000000000000000f800000000f800000000000000000007f800000000f800000000000000000007fc00000001f80000000000000000000ffc00000001ef00c0000030000c00000ff800000000ffc1e0000038000e000007f800000000ffe3f66666fd99bf666667fc00000001ffeffffffffffffffffffffc00000003fffffffffffffffffffffff000000003ffbffffffffffffffffffff800000001fffffffffffffffffffffffc00000000ccf7ffffffdffff7fffffffc000000000066666666199986666666380000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def isAt (N p d : Nat) (N' p' d' : Nat) : Bool := Nat.beq N' N && (Nat.beq p' p && Nat.beq d' d)

def C1 : Nat :=
  0xc0000000000000000000000000000001e6666666199999999800000000000002dffffffcffffffffe4ccc00000000003d6666664999999998ff9200000000001400000018000000b44cc700000000005640000000000000ff807d000000000072000000b400000079008000000000005f500000fc0000003e16ec0000000000e64000007800000b4418040000000000e16400003000000ff813ae000000000041000000b400000790120e000000000040950000fc000003e168840000000000e1e40000780000b4418004000000000150164000300000ff813a0e000000000118100000b400007901200e000000000094095000fc00003e1688040000000000b61e400078000b441800040000000001dd01640030000ff813a00e0000000001fd8100b402d2d79012000e0000000000bd4095fc1bf3f38168800400000000009b61e4781de1e0418000040000000001f1d0167a06c8e9e13a000e0000000001c3d810866f051b0520000e000000000083d40948080405c3880004000000000081b61f24220404704000040000000001c31d00340e640244ac000e0000000001c03d81c898a8018418000e0000000000803d4100e430000e1000040000000000801b620044140001ac00040000000001c031c4803e52000058000e0000000001c003cc40065a00003c333e00000000008003d520000c0001b0666400000000008001b72000180003ccfff40000000001c0031e4000000005dafff20000000001c0003d80000000044e6662000000000080003c000000000440333e000000000080001a000000000730000e0000000001c000346000000000e000040000000001c0000990000000384800040000000000800018380000006e54000e00000000008cccf128000000b548000e0000000000e66664c00000009018000400000000002ffff4500000005148000400000000010ffff4480000001f9c000e0000000001c6666d68000000a978000e00000000008cccc030000000f0900004000000000080000c6000000051c000040000000001c000040000000031cc000e0000000001c00002000000000718000e00000000008000120000000065100004000000000080002900000000c4ac00040000000001c0000d198000016d38000e0000000001c0000ff24000012c3c000e000000000080007638e00000a4fc000400000000008ccc1027a033003638c0040000000000e6662136067c817acd800e00000000002fffc884c831c1fa8bc00e00000000010fff591dba89469e33c0040000000001c6671017c88a0c91238c0400000000008ccd8147cd3c9630c6d80e0000000000800348cdf27451e742bc0e0000000001c001a99f1321490301bc040000000001c003ecfb258a8a2180b8c400000000008003f8146443a008786d8e00000000008001c37ef6cf51f1902bce0000000001c0030da2d0af4c78081bc40000000001c001169c035380fe680b8400000000008000489e078600b42786ce00000000008005c9ff0fedc000a9029a0000000001c0001a2d0b65e0000081900000000001c0116fc0030ff0c02680a40000000000800489e00782d1e00278620000000000805c9ff00fc003f00a902a0000000001c001a2d00b4002d000081c0000000001c116fc00030000c0026808000000000080489e00078001e0002788000000000085c9ff000fc003f000a91c0000000001c01a2d000b4002d000009c0000000001d16fc000030000c000268800000000008489e000078001e00002080000000000dc9ff0000fc003f0000adc000000000101a2d0000b4002d00000b40000000003e6f00000000000000002a000000000038c8c00000600018000002800000000013fc66666649999266666a40000000000cc93fffffcffff3fffffb4000000000000666666619998666666180000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U1 : Nat :=
  0x6000000000000000000000000000000060000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000007f0000000000000000000000000000007f00000000000000000000000000000076000000000000000000000000000000f6000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000001c0000000000000000000000000000001e0000000000000000000000000000000e0000000000000000000000000000000f0000000000000000000000000000001f8000000000000000000000000000001fc000000000000000000000000000000fc000000000000000000000000000000f8000000000000000000000000000001f0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C2 : Nat :=
  0x3000000000000000000000000000000079999999800000000000000000000000b7ffffff00000000000000000000000095999999e1999999998000000000000050000000cffffffffe4ccc0000000000450000004999999998ff920000000000e400000018000000b44cc70000000000f640000000000000ff807d000000000050000000b4000000790080000000000049500000fc0000003e16ec0000000000fe4000007800000b4418040000000000e16400003000000ff813ae000000000041000000b400000790120e000000000040950000fc000003e168840000000000e1e40000780000b4418004000000000150164000300000ff813a0e000000000118100000b400007901200e000000000094095000fc00003e1688040000000000b61e400078000b441800040000000001dd01640030000ff813a00e0000000001fd8100b402d2d79012000e0000000000bd4095fc1bf3f38168800400000000009b61e4781de1e0418000040000000001f1d0167a06c8e9e13a000e0000000001c3d810866f051b0520000e000000000083d40948080405c3880004000000000081b61f24220404704000040000000001c31d00340e640244ac000e0000000001c03d81c898a8018418000e0000000000803d4100e430000e1000040000000000801b620044140001ac00040000000001c031c4803e52000058000e0000000001c003cc40065a00003c333e00000000008003d520000c0001b0666400000000008001b72000180003ccfff40000000001c0031e4000000005dafff20000000001c0003d80000000044e6662000000000080003c000000000440333e000000000080001a000000000730000e0000000001c000346000000000e000040000000001c0000990000000384800040000000000800018380000006e54000e00000000008cccf128000000b548000e0000000000e66664c00000009018000400000000002ffff4500000005148000400000000010ffff4480000001f9c000e0000000001c6666d68000000a978000e00000000008cccc030000000f0900004000000000080000c6000000051c000040000000001c000040000000031cc000e0000000001c00002000000000718000e00000000008000120000000065100004000000000080002900000000c4ac00040000000001c0000d198000016d38000e0000000001c0000ff24000012c3c000e000000000080007638e00000a4fc000400000000008ccc1027a033003638c0040000000000e6662136067c817acd800e00000000002fffc884c831c1fa8bc00e00000000010fff591dba89469e33c0040000000001c6671017c88a0c91238c0400000000008ccd8147cd3c9630c6d80e0000000000800348cdf27451e742bc0e0000000001c001a99f1321490301bc040000000001c003ecfb258a8a2180b8c400000000008003f8146443a008786d8e00000000008001c37ef6cf51f1902bce0000000001c0030da2d0af4c78081bc40000000001c001169c035380fe680b8400000000008000489e078600b42786ce00000000008005c9ff0fedc000a9029a0000000001c0001a2d0b65e0000081900000000001c0116fc0030ff0c02680a40000000000800489e00782d1e00278620000000000805c9ff00fc003f00a902a0000000001c001a2d00b4002d000081c0000000001c116fc00030000c0026808000000000080489e00078001e0002788000000000085c9ff000fc003f000a91c0000000001c01a2d000b4002d000009c0000000001d16fc000030000c000268800000000008489e000078001e00002080000000000dc9ff0000fc003f0000adc000000000101a2d0000b4002d00000b40000000003e6f00000000000000002a000000000038c8c00000600018000002800000000013fc66666649999266666a40000000000cc93fffffcffff3fffffb4000000000000666666619998666666180000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U2 : Nat :=
  0x3000000000000000000000000000000079999999800000000000000000000000fbffffff800000000000000000000000ffffffff8000000000000000000000007fffffff0000000000000000000000007e666666000000000000000000000000fe000000000000000000000000000000ff0000000000000000000000000000007f0000000000000000000000000000007e000000000000000000000000000000fe000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000001c0000000000000000000000000000001e0000000000000000000000000000000e0000000000000000000000000000000f0000000000000000000000000000001f8000000000000000000000000000001fc000000000000000000000000000000fc000000000000000000000000000000f8000000000000000000000000000001f0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C3 : Nat :=
  0x30000000000000000000000000000000799999999e6666666000000000000000b7ffffffe7fffffffc0000000000000095999999866666666d8000000000000050000000b40000000e4ccc000000000045000000fc00000000ff920000000000e400000078000000b44cc70000000000f640000030000000ff807d000000000050000000b4000000790080000000000049500000fc0000003e16ec0000000000fe4000007800000b4418040000000000e16400003000000ff813ae000000000041000000b400000790120e000000000040950000fc000003e168840000000000e1e40000780000b4418004000000000150164000300000ff813a0e000000000118100000b400007901200e000000000094095000fc00003e1688040000000000b61e400078000b441800040000000001dd01640030000ff813a00e0000000001fd8100b402d2d79012000e0000000000bd4095fc1bf3f38168800400000000009b61e4781de1e0418000040000000001f1d0167a06c8e9e13a000e0000000001c3d810866f051b0520000e000000000083d40948080405c3880004000000000081b61f24220404704000040000000001c31d00340e640244ac000e0000000001c03d81c898a8018418000e0000000000803d4100e430000e1000040000000000801b620044140001ac00040000000001c031c4803e52000058000e0000000001c003cc40065a00003c333e00000000008003d520000c0001b0666400000000008001b72000180003ccfff40000000001c0031e4000000005dafff20000000001c0003d80000000044e6662000000000080003c000000000440333e000000000080001a000000000730000e0000000001c000346000000000e000040000000001c0000990000000384800040000000000800018380000006e54000e00000000008cccf128000000b548000e0000000000e66664c00000009018000400000000002ffff4500000005148000400000000010ffff4480000001f9c000e0000000001c6666d68000000a978000e00000000008cccc030000000f0900004000000000080000c6000000051c000040000000001c000040000000031cc000e0000000001c00002000000000718000e00000000008000120000000065100004000000000080002900000000c4ac00040000000001c0000d198000016d38000e0000000001c0000ff24000012c3c000e000000000080007638e00000a4fc000400000000008ccc1027a033003638c0040000000000e6662136067c817acd800e00000000002fffc884c831c1fa8bc00e00000000010fff591dba89469e33c0040000000001c6671017c88a0c91238c0400000000008ccd8147cd3c9630c6d80e0000000000800348cdf27451e742bc0e0000000001c001a99f1321490301bc040000000001c003ecfb258a8a2180b8c400000000008003f8146443a008786d8e00000000008001c37ef6cf51f1902bce0000000001c0030da2d0af4c78081bc40000000001c001169c035380fe680b8400000000008000489e078600b42786ce00000000008005c9ff0fedc000a9029a0000000001c0001a2d0b65e0000081900000000001c0116fc0030ff0c02680a40000000000800489e00782d1e00278620000000000805c9ff00fc003f00a902a0000000001c001a2d00b4002d000081c0000000001c116fc00030000c0026808000000000080489e00078001e0002788000000000085c9ff000fc003f000a91c0000000001c01a2d000b4002d000009c0000000001d16fc000030000c000268800000000008489e000078001e00002080000000000dc9ff0000fc003f0000adc000000000101a2d0000b4002d00000b40000000003e6f00000000000000002a000000000038c8c00000600018000002800000000013fc66666649999266666a40000000000cc93fffffcffff3fffffb4000000000000666666619998666666180000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U3 : Nat :=
  0x30000000000000000000000000000000799999999e6666666000000000000000fbfffffffffffffffc00000000000000fffffffffffffffffc000000000000007ffffffffffffffff8000000000000007e666666fd9999999800000000000000fe000000700000000000000000000000ff0000003000000000000000000000007f0000000000000000000000000000007e000000000000000000000000000000fe000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000001c0000000000000000000000000000001e0000000000000000000000000000000e0000000000000000000000000000000f0000000000000000000000000000001f8000000000000000000000000000001fc000000000000000000000000000000fc000000000000000000000000000000f8000000000000000000000000000001f0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C4 : Nat :=
  0x30000000000000000000000000000000799999999e6666666660000000000000b7ffffffe7fffffffc933300000000009599999986666666663ffc800000000050000000b4000000031331c00000000045000000fc00000000e167c000000000e400000078000000b441808000000000f640000030000000ff813b000000000050000000b4000000790121000000000049500000fc0000003e168b8000000000fe4000007800000b4418038000000000e16400003000000ff813a1000000000041000000b4000007901201000000000040950000fc000003e168838000000000e1e40000780000b4418003800000000150164000300000ff813a01000000000118100000b4000079012001000000000094095000fc00003e1688038000000000b61e400078000b441800068000000001dd01640030000ff813a00c0000000001fd8100b402d2d79012000e0000000000bd4095fc1bf3f38168800400000000009b61e4781de1e0418000040000000001f1d0167a06c8e9e13a000e0000000001c3d810866f051b0520000e000000000083d40948080405c3880004000000000081b61f24220404704000040000000001c31d00340e640244ac000e0000000001c03d81c898a8018418000e0000000000803d4100e430000e1000040000000000801b620044140001ac00040000000001c031c4803e52000058000e0000000001c003cc40065a00003c333e00000000008003d520000c0001b0666400000000008001b72000180003ccfff40000000001c0031e4000000005dafff20000000001c0003d80000000044e6662000000000080003c000000000440333e000000000080001a000000000730000e0000000001c000346000000000e000040000000001c0000990000000384800040000000000800018380000006e54000e00000000008cccf128000000b548000e0000000000e66664c00000009018000400000000002ffff4500000005148000400000000010ffff4480000001f9c000e0000000001c6666d68000000a978000e00000000008cccc030000000f0900004000000000080000c6000000051c000040000000001c000040000000031cc000e0000000001c00002000000000718000e00000000008000120000000065100004000000000080002900000000c4ac00040000000001c0000d198000016d38000e0000000001c0000ff24000012c3c000e000000000080007638e00000a4fc000400000000008ccc1027a033003638c0040000000000e6662136067c817acd800e00000000002fffc884c831c1fa8bc00e00000000010fff591dba89469e33c0040000000001c6671017c88a0c91238c0400000000008ccd8147cd3c9630c6d80e0000000000800348cdf27451e742bc0e0000000001c001a99f1321490301bc040000000001c003ecfb258a8a2180b8c400000000008003f8146443a008786d8e00000000008001c37ef6cf51f1902bce0000000001c0030da2d0af4c78081bc40000000001c001169c035380fe680b8400000000008000489e078600b42786ce00000000008005c9ff0fedc000a9029a0000000001c0001a2d0b65e0000081900000000001c0116fc0030ff0c02680a40000000000800489e00782d1e00278620000000000805c9ff00fc003f00a902a0000000001c001a2d00b4002d000081c0000000001c116fc00030000c0026808000000000080489e00078001e0002788000000000085c9ff000fc003f000a91c0000000001c01a2d000b4002d000009c0000000001d16fc000030000c000268800000000008489e000078001e00002080000000000dc9ff0000fc003f0000adc000000000101a2d0000b4002d00000b40000000003e6f00000000000000002a000000000038c8c00000600018000002800000000013fc66666649999266666a40000000000cc93fffffcffff3fffffb4000000000000666666619998666666180000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U4 : Nat :=
  0x30000000000000000000000000000000799999999e6666666660000000000000fbfffffffffffffffef3330000000000ffffffffffffffffffffff80000000007ffffffffffffffffddfffc0000000007e666666fd999999981fffc000000000fe00000070000000000dff8000000000ff000000300000000001fe00000000007f000000000000000001ff00000000007e000000000000000000678000000000fe000000000000000000078000000000f00000000000000000000f0000000000780000000000000000000f000000000078000000000000000000078000000000f0000000000000000000078000000001c00000000000000000000f0000000001e00000000000000000000f0000000000e0000000000000000000078000000000f0000000000000000000038000000001f8000000000000000000020000000001fc000000000000000000000000000000fc000000000000000000000000000000f8000000000000000000000000000001f0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000001e000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C5 : Nat :=
  0x30000000000000000000000000000000799999999e6666666660000000000000b7ffffffe7fffffffc933300000000009599999986666666663ffc800000000050000000b4000000031331c00000000045000000fc00000000e167c000000000e400000078000000b441808000000000f640000030000000ff813b000000000050000000b4000000790121000000000049500000fc0000003e168b8000000000fe4000007800000b4418038000000000e16400003000000ff813a1000000000041000000b4000007901201000000000040950000fc000003e168838000000000e1e40000780000b4418003800000000150164000300000ff813a01000000000118100000b4000079012001000000000094095000fc00003e1688038000000000b61e400078000b441800038000000001dd01640030000ff813a0010000000001fd8100b402d2d7901200010000000000bd4095fc1bf3f38168800380000000009b61e4781de1e0418000038000000001f1d0167a06c8e9e13a00010000000001c3d810866f051b05200001000000000083d40948080405c3880003800000000081b61f24220404704000038000000001c31d00340e640244ac00010000000001c03d81c898a801841800010000000000803d4100e430000e1000038000000000801b620044140001ac00038000000001c031c4803e5200005800010000000001c003cc40065a00003c333100000000008003d520000c0001b0666380000000008001b72000180003ccfff08000000001c0031e4000000005dafff40000000001c0003d80000000044e6667000000000080003c0000000004403331000000000080001a00000000073000010000000001c000346000000000e000038000000001c0000990000000384800038000000000800018380000006e54000100000000008cccf128000000b54800010000000000e66664c00000009018000380000000002ffff4500000005148000380000000010ffff4480000001f9c00010000000001c6666d68000000a978000100000000008cccc030000000f0900003800000000080000c6000000051c000038000000001c000040000000031cc00010000000001c00002000000000718000100000000008000120000000065100003800000000080002900000000c4ac00038000000001c0000d198000016d3800010000000001c0000ff24000012c3c0001000000000080007638e00000a4fc000380000000008ccc1027a033003638c0038000000000e6662136067c817acd800100000000002fffc884c831c1fa8bc00700000000010fff591dba89469e33c0050000000001c6671017c88a0c91238c0400000000008ccd8147cd3c9630c6d80e0000000000800348cdf27451e742bc0e0000000001c001a99f1321490301bc040000000001c003ecfb258a8a2180b8c400000000008003f8146443a008786d8e00000000008001c37ef6cf51f1902bce0000000001c0030da2d0af4c78081bc40000000001c001169c035380fe680b8400000000008000489e078600b42786ce00000000008005c9ff0fedc000a9029a0000000001c0001a2d0b65e0000081900000000001c0116fc0030ff0c02680a40000000000800489e00782d1e00278620000000000805c9ff00fc003f00a902a0000000001c001a2d00b4002d000081c0000000001c116fc00030000c0026808000000000080489e00078001e0002788000000000085c9ff000fc003f000a91c0000000001c01a2d000b4002d000009c0000000001d16fc000030000c000268800000000008489e000078001e00002080000000000dc9ff0000fc003f0000adc000000000101a2d0000b4002d00000b40000000003e6f00000000000000002a000000000038c8c00000600018000002800000000013fc66666649999266666a40000000000cc93fffffcffff3fffffb4000000000000666666619998666666180000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U5 : Nat :=
  0x30000000000000000000000000000000799999999e6666666660000000000000fbfffffffffffffffef3330000000000ffffffffffffffffffffff80000000007ffffffffffffffffddfffc0000000007e666666fd999999981fffc000000000fe00000070000000000dff8000000000ff000000300000000001fe00000000007f000000000000000001ff00000000007e000000000000000000678000000000fe000000000000000000078000000000f00000000000000000000f0000000000780000000000000000000f000000000078000000000000000000078000000000f0000000000000000000078000000001c00000000000000000000f0000000001e00000000000000000000f0000000000e0000000000000000000078000000000f0000000000000000000078000000001f80000000000000000000f0000000001fc0000000000000000000f0000000000fc000000000000000000078000000000f8000000000000000000078000000001f00000000000000000000f0000000001e00000000000000000000f0000000000f0000000000000000000078000000000f0000000000000000000078000000001e00000000000000000000f0000000001e00000000000000000000f0000000000f0000000000000000000078000000000f0000000000000000000078000000001e00000000000000000000f0000000001e00000000000000000000f0000000000f0000000000000000000078000000000f0000000000000000000078000000001e0000000000000000000060000000001e0000000000000000000070000000000f00000000000000000000f0000000000f00000000000000000000f0000000001e000000000000000000007800000000180000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C6 : Nat :=
  0x30000000000000000000000000000000799999999e6666666660000000000000b7ffffffe7fffffffc933300000000009599999986666666663ffc800000000050000000b4000000031331c00000000045000000fc00000000e167c000000000e400000078000000b441808000000000f640000030000000ff813b000000000050000000b4000000790121000000000049500000fc0000003e168b8000000000fe4000007800000b4418038000000000e16400003000000ff813a1000000000041000000b4000007901201000000000040950000fc000003e168838000000000e1e40000780000b4418003800000000150164000300000ff813a01000000000118100000b4000079012001000000000094095000fc00003e1688038000000000b61e400078000b441800038000000001dd01640030000ff813a0010000000001fd8100b402d2d7901200010000000000bd4095fc1bf3f38168800380000000009b61e4781de1e0418000038000000001f1d0167a06c8e9e13a00010000000001c3d810866f051b05200001000000000083d40948080405c3880003800000000081b61f24220404704000038000000001c31d00340e640244ac00010000000001c03d81c898a801841800010000000000803d4100e430000e1000038000000000801b620044140001ac00038000000001c031c4803e5200005800010000000001c003cc40065a00003c333100000000008003d520000c0001b0666380000000008001b72000180003ccfff08000000001c0031e4000000005dafff40000000001c0003d80000000044e6667000000000080003c0000000004403331000000000080001a00000000073000010000000001c000346000000000e000038000000001c0000990000000384800038000000000800018380000006e54000100000000008cccf128000000b54800010000000000e66664c00000009018000380000000002ffff4500000005148000380000000010ffff4480000001f9c00010000000001c6666d68000000a978000100000000008cccc030000000f0900003800000000080000c6000000051c000038000000001c000040000000031cc00010000000001c00002000000000718000100000000008000120000000065100003800000000080002900000000c4ac00038000000001c0000d198000016d3800010000000001c0000ff24000012c3c0001000000000080007638e00000a4fc000380000000008ccc1027a033003638c0038000000000e6662136067c817acd800100000000002fffc884c831c1fa8bc00100000000010fff591dba89469e33c0038000000001c6671017c88a0c91238c0380000000008ccd8147cd3c9630c6d8010000000000800348cdf27451e742bc010000000001c001a99f1321490301bc038000000001c003ecfb258a8a2180b8c380000000008003f8146443a008786d8100000000008001c37ef6cf51f1902bc10000000001c0030da2d0af4c78081bc38000000001c001169c035380fe680b8f80000000008000489e078600b42786d900000000008005c9ff0fedc000a902bd0000000001c0001a2d0b65e0000081bf8000000001c0116fc0030ff0c02680bb8000000000800489e00782d1e002786d0000000000805c9ff00fc003f00a90290000000001c001a2d00b4002d00008188000000001c116fc00030000c002680a800000000080489e00078001e0002787000000000085c9ff000fc003f000a9020000000001c01a2d000b4002d00000820000000001d16fc000030000c000268700000000008489e000078001e000027f0000000000dc9ff0000fc003f0000a92000000000101a2d0000b4002d000003a0000000003e6f000000000000000026f00000000038c8c00000600018000002700000000013fc66666649999266666ba0000000000cc93fffffcffff3fffffb2000000000000666666619998666666770000000000000000000000000000003100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U6 : Nat :=
  0x30000000000000000000000000000000799999999e6666666660000000000000fbfffffffffffffffef3330000000000ffffffffffffffffffffff80000000007ffffffffffffffffddfffc0000000007e666666fd999999981fffc000000000fe00000070000000000dff8000000000ff000000300000000001fe00000000007f000000000000000001ff00000000007e000000000000000000678000000000fe000000000000000000078000000000f00000000000000000000f0000000000780000000000000000000f000000000078000000000000000000078000000000f0000000000000000000078000000001c00000000000000000000f0000000001e00000000000000000000f0000000000e0000000000000000000078000000000f0000000000000000000078000000001f80000000000000000000f0000000001fc0000000000000000000f0000000000fc000000000000000000078000000000f8000000000000000000078000000001f00000000000000000000f0000000001e00000000000000000000f0000000000f0000000000000000000078000000000f0000000000000000000078000000001e00000000000000000000f0000000001e00000000000000000000f0000000000f0000000000000000000078000000000f0000000000000000000078000000001e00000000000000000000f0000000001e00000000000000000000f0000000000f0000000000000000000078000000000f0000000000000000000078000000001e0000000000000000000060000000001e0000000000000000000070000000000f00000000000000000000f0000000000f00000000000000000000f0000000001e000000000000000000007800000000180000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f000000000000000000000000000000078000000000000000000000000000000f8000000000000000000000000000001f0000000000000000000000000000003f0000000000000000000000000000003f8000000000000000000000000000001f8000000000000000000000000000000f0000000000000000000000000000000700000000000000000000000000000007800000000000000000000000000000038000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000007f0000000000000000000000000000007e000000000000000000000000000000fe000000000000000000000000000000ff0000000000000000000000000000007f0000000000000000000000000000007e0000000000000000000000000000006e0000000000000000000000000000006f0000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C7 : Nat :=
  0x30000000000000000000000000000000799999999e6666666660000000000000b7ffffffe7fffffffc933300000000009599999986666666663ffc800000000050000000b4000000031331c00000000045000000fc00000000e167c000000000e400000078000000b441808000000000f640000030000000ff813b000000000050000000b4000000790121000000000049500000fc0000003e168b8000000000fe4000007800000b4418038000000000e16400003000000ff813a1000000000041000000b4000007901201000000000040950000fc000003e168838000000000e1e40000780000b4418003800000000150164000300000ff813a01000000000118100000b4000079012001000000000094095000fc00003e1688038000000000b61e400078000b441800038000000001dd01640030000ff813a0010000000001fd8100b402d2d7901200010000000000bd4095fc1bf3f38168800380000000009b61e4781de1e0418000038000000001f1d0167a06c8e9e13a00010000000001c3d810866f051b05200001000000000083d40948080405c3880003800000000081b61f24220404704000038000000001c31d00340e640244ac00010000000001c03d81c898a801841800010000000000803d4100e430000e1000038000000000801b620044140001ac00038000000001c031c4803e5200005800010000000001c003cc40065a00003c333100000000008003d520000c0001b0666380000000008001b72000180003ccfff08000000001c0031e4000000005dafff40000000001c0003d80000000044e6667000000000080003c0000000004403331000000000080001a00000000073000010000000001c000346000000000e000038000000001c0000990000000384800038000000000800018380000006e54000100000000008cccf128000000b54800010000000000e66664c00000009018000380000000002ffff4500000005148000380000000010ffff4480000001f9c00010000000001c6666d68000000a978000100000000008cccc030000000f0900003800000000080000c6000000051c000038000000001c000040000000031cc00010000000001c00002000000000718000100000000008000120000000065100003800000000080002900000000c4ac00038000000001c0000d198000016d3800010000000001c0000ff24000012c3c0001000000000080007638e00000a4fc000380000000008ccc1027a033003638c0038000000000e6662136067c817acd800100000000002fffc884c831c1fa8bc00100000000010fff591dba89469e33c0038000000001c6671017c88a0c91238c0380000000008ccd8147cd3c9630c6d8010000000000800348cdf27451e742bc010000000001c001a99f1321490301bc038000000001c003ecfb258a8a2180b8c380000000008003f8146443a008786d8100000000008001c37ef6cf51f1902bc10000000001c0030da2d0af4c78081bc38000000001c001169c035380fe680b8f80000000008000489e078600b42786d900000000008005c9ff0fedc000a902bd0000000001c0001a2d0b65e0000081bf8000000001c0116fc0030ff0c02680bb8000000000800489e00782d1e002786d0000000000805c9ff00fc003f00a90290000000001c001a2d00b4002d00008188000000001c116fc00030000c002680a800000000080489e00078001e0002787000000000085c9ff000fc003f000a9020000000001c01a2d000b4002d00000820000000001d16fc000030000c000268700000000008489e000078001e000027f0000000000dc9ff0000fc003f0000a92000000000101a2d0000b4002d000000a0000000003e6f00000000000c000026f00000000038c8c0000060001e000002700000000013fc66666649983f00000a20000000000cc93fffffcffe2d000000a000000000000666666619996199999a900000000000000000000000e7fffffed0000000000000000000000079999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U7 : Nat :=
  0x30000000000000000000000000000000799999999e6666666660000000000000fbfffffffffffffffef3330000000000ffffffffffffffffffffff80000000007ffffffffffffffffddfffc0000000007e666666fd999999981fffc000000000fe00000070000000000dff8000000000ff000000300000000001fe00000000007f000000000000000001ff00000000007e000000000000000000678000000000fe000000000000000000078000000000f00000000000000000000f0000000000780000000000000000000f000000000078000000000000000000078000000000f0000000000000000000078000000001c00000000000000000000f0000000001e00000000000000000000f0000000000e0000000000000000000078000000000f0000000000000000000078000000001f80000000000000000000f0000000001fc0000000000000000000f0000000000fc000000000000000000078000000000f8000000000000000000078000000001f00000000000000000000f0000000001e00000000000000000000f0000000000f0000000000000000000078000000000f0000000000000000000078000000001e00000000000000000000f0000000001e00000000000000000000f0000000000f0000000000000000000078000000000f0000000000000000000078000000001e00000000000000000000f0000000001e00000000000000000000f0000000000f0000000000000000000078000000000f0000000000000000000078000000001e0000000000000000000060000000001e0000000000000000000070000000000f00000000000000000000f0000000000f00000000000000000000f0000000001e000000000000000000007800000000180000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f000000000000000000000000000000078000000000000000000000000000000f8000000000000000000000000000001f0000000000000000000000000000003f0000000000000000000000000000003f8000000000000000000000000000001f8000000000000000000000000000000f0000000000000000000000000000000700000000000000000000000000000007800000000000000000000000000000038000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000007f0000000000000000000000000000007e000000000000000000000000000000fe000000000000000000000000c00000ff000000000000000000000000e000007f00000000000000000000001bf666667e00000000000000000000001ffffffffe00000000000000000000000fffffffff00000000000000000000000fffffffdf0000000000000000000000079999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C8 : Nat :=
  0x30000000000000000000000000000000799999999e6666666660000000000000b7ffffffe7fffffffc933300000000009599999986666666663ffc800000000050000000b4000000031331c00000000045000000fc00000000e167c000000000e400000078000000b441808000000000f640000030000000ff813b000000000050000000b4000000790121000000000049500000fc0000003e168b8000000000fe4000007800000b4418038000000000e16400003000000ff813a1000000000041000000b4000007901201000000000040950000fc000003e168838000000000e1e40000780000b4418003800000000150164000300000ff813a01000000000118100000b4000079012001000000000094095000fc00003e1688038000000000b61e400078000b441800038000000001dd01640030000ff813a0010000000001fd8100b402d2d7901200010000000000bd4095fc1bf3f38168800380000000009b61e4781de1e0418000038000000001f1d0167a06c8e9e13a00010000000001c3d810866f051b05200001000000000083d40948080405c3880003800000000081b61f24220404704000038000000001c31d00340e640244ac00010000000001c03d81c898a801841800010000000000803d4100e430000e1000038000000000801b620044140001ac00038000000001c031c4803e5200005800010000000001c003cc40065a00003c333100000000008003d520000c0001b0666380000000008001b72000180003ccfff08000000001c0031e4000000005dafff40000000001c0003d80000000044e6667000000000080003c0000000004403331000000000080001a00000000073000010000000001c000346000000000e000038000000001c0000990000000384800038000000000800018380000006e54000100000000008cccf128000000b54800010000000000e66664c00000009018000380000000002ffff4500000005148000380000000010ffff4480000001f9c00010000000001c6666d68000000a978000100000000008cccc030000000f0900003800000000080000c6000000051c000038000000001c000040000000031cc00010000000001c00002000000000718000100000000008000120000000065100003800000000080002900000000c4ac00038000000001c0000d198000016d3800010000000001c0000ff24000012c3c0001000000000080007638e00000a4fc000380000000008ccc1027a033003638c0038000000000e6662136067c817acd800100000000002fffc884c831c1fa8bc00100000000010fff591dba89469e33c0038000000001c6671017c88a0c91238c0380000000008ccd8147cd3c9630c6d8010000000000800348cdf27451e742bc010000000001c001a99f1321490301bc038000000001c003ecfb258a8a2180b8c380000000008003f8146443a008786d8100000000008001c37ef6cf51f1902bc10000000001c0030da2d0af4c78081bc38000000001c001169c035380fe680b8f80000000008000489e078600b42786d900000000008005c9ff0fedc000a902bd0000000001c0001a2d0b65e0000081bf8000000001c0116fc0030ff0c02680bb8000000000800489e00782d1e002786d0000000000805c9ff00fc003f00a90290000000001c001a2d00b4002d00008188000000001c116fc00030000c002680a800000000080489e00078001e0002787000000000085c9ff000fc003f000a9020000000001c01a2d000b4002d00000820000000001d16fc000030000c000268700000000008489e000078001e000027f0000000000dc9ff0000fc003f0000a92000000000101a2d0000b4002d000000a0000000003e6f00000030000c000026f00000000038c8c0000078001e000002700000000013fc600000fc003f00000a20000000000cc9100000b4002d000000a000000000000659999986666199999a900000000000000fffff9fffe7fffffed0000000000000199999e66679999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U8 : Nat :=
  0x30000000000000000000000000000000799999999e6666666660000000000000fbfffffffffffffffef3330000000000ffffffffffffffffffffff80000000007ffffffffffffffffddfffc0000000007e666666fd999999981fffc000000000fe00000070000000000dff8000000000ff000000300000000001fe00000000007f000000000000000001ff00000000007e000000000000000000678000000000fe000000000000000000078000000000f00000000000000000000f0000000000780000000000000000000f000000000078000000000000000000078000000000f0000000000000000000078000000001c00000000000000000000f0000000001e00000000000000000000f0000000000e0000000000000000000078000000000f0000000000000000000078000000001f80000000000000000000f0000000001fc0000000000000000000f0000000000fc000000000000000000078000000000f8000000000000000000078000000001f00000000000000000000f0000000001e00000000000000000000f0000000000f0000000000000000000078000000000f0000000000000000000078000000001e00000000000000000000f0000000001e00000000000000000000f0000000000f0000000000000000000078000000000f0000000000000000000078000000001e00000000000000000000f0000000001e00000000000000000000f0000000000f0000000000000000000078000000000f0000000000000000000078000000001e0000000000000000000060000000001e0000000000000000000070000000000f00000000000000000000f0000000000f00000000000000000000f0000000001e000000000000000000007800000000180000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f000000000000000000000000000000078000000000000000000000000000000f8000000000000000000000000000001f0000000000000000000000000000003f0000000000000000000000000000003f8000000000000000000000000000001f8000000000000000000000000000000f0000000000000000000000000000000700000000000000000000000000000007800000000000000000000000000000038000000000000000000000000000000f0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000f0000000000000000000000000000007f0000000000000000000000000000007e000000000000000000000000000000fe000000000000000000030000c00000ff000000000000000000038000e000007f0000000000000066666fd99bf666667e00000000000002fffffffffffffffffe00000000000003ffffffffffffffffff00000000000001ffffffffffffffffdf0000000000000199999e66679999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C9 : Nat :=
  0x30000000000000000000000000000000799999999e6666666660000000000000b7ffffffe7fffffffc933300000000009599999986666666663ffc800000000050000000b4000000031331c00000000045000000fc00000000e167c000000000e400000078000000b441808000000000f640000030000000ff813b000000000050000000b4000000790121000000000049500000fc0000003e168b8000000000fe4000007800000b4418038000000000e16400003000000ff813a1000000000041000000b4000007901201000000000040950000fc000003e168838000000000e1e40000780000b4418003800000000150164000300000ff813a01000000000118100000b4000079012001000000000094095000fc00003e1688038000000000b61e400078000b441800038000000001dd01640030000ff813a0010000000001fd8100b402d2d7901200010000000000bd4095fc1bf3f38168800380000000009b61e4781de1e0418000038000000001f1d0167a06c8e9e13a00010000000001c3d810866f051b05200001000000000083d40948080405c3880003800000000081b61f24220404704000038000000001c31d00340e640244ac00010000000001c03d81c898a801841800010000000000803d4100e430000e1000038000000000801b620044140001ac00038000000001c031c4803e5200005800010000000001c003cc40065a00003c333100000000008003d520000c0001b0666380000000008001b72000180003ccfff08000000001c0031e4000000005dafff40000000001c0003d80000000044e6667000000000080003c0000000004403331000000000080001a00000000073000010000000001c000346000000000e000038000000001c0000990000000384800038000000000800018380000006e54000100000000008cccf128000000b54800010000000000e66664c00000009018000380000000002ffff4500000005148000380000000010ffff4480000001f9c00010000000001c6666d68000000a978000100000000008cccc030000000f0900003800000000080000c6000000051c000038000000001c000040000000031cc00010000000001c00002000000000718000100000000008000120000000065100003800000000080002900000000c4ac00038000000001c0000d198000016d3800010000000001c0000ff24000012c3c0001000000000080007638e00000a4fc000380000000008ccc1027a033003638c0038000000000e6662136067c817acd800100000000002fffc884c831c1fa8bc00100000000010fff591dba89469e33c0038000000001c6671017c88a0c91238c0380000000008ccd8147cd3c9630c6d8010000000000800348cdf27451e742bc010000000001c001a99f1321490301bc038000000001c003ecfb258a8a2180b8c380000000008003f8146443a008786d8100000000020001c37ef6cf51f1902bc1000000000300030da2d0af4c78081bc380000000020001169c035380fe680b8f80000000070000489e078600b42786d900000000070005c9ff0fedc000a902bd000000000200001a2d0b65e0000081bf800000000200116fc0030ff0c02680bb8000000007000489e00782d1e002786d0000000007005c9ff00fc003f00a902900000000020001a2d00b4002d000081880000000020116fc00030000c002680a800000000700489e00078001e0002787000000000705c9ff000fc003f000a9020000000002001a2d000b4002d00000820000000002116fc000030000c000268700000000070489e000078001e000027f00000000075c9ff0000fc003f0000a92000000000201a2d0000b4002d000000a000000000376fc0000030000c000026f0000000000109e0000078001e0000027000000000be1ff00000fc003f00000a2000000000e322d00000b4002d000000a00000000049f199999986666199999a90000000003327ffffff9fffe7fffffed0000000000019999999e66679999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U9 : Nat :=
  0x30000000000000000000000000000000799999999e6666666660000000000000fbfffffffffffffffef3330000000000ffffffffffffffffffffff80000000007ffffffffffffffffddfffc0000000007e666666fd999999981fffc000000000fe00000070000000000dff8000000000ff000000300000000001fe00000000007f000000000000000001ff00000000007e000000000000000000678000000000fe000000000000000000078000000000f00000000000000000000f0000000000780000000000000000000f000000000078000000000000000000078000000000f0000000000000000000078000000001c00000000000000000000f0000000001e00000000000000000000f0000000000e0000000000000000000078000000000f0000000000000000000078000000001f80000000000000000000f0000000001fc0000000000000000000f0000000000fc000000000000000000078000000000f8000000000000000000078000000001f00000000000000000000f0000000001e00000000000000000000f0000000000f0000000000000000000078000000000f0000000000000000000078000000001e00000000000000000000f0000000001e00000000000000000000f0000000000f0000000000000000000078000000000f0000000000000000000078000000001e00000000000000000000f0000000001e00000000000000000000f0000000000f0000000000000000000078000000000f0000000000000000000078000000001e0000000000000000000060000000001e0000000000000000000070000000000f00000000000000000000f0000000000f00000000000000000000f0000000001e000000000000000000007800000000180000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000000000000000000000000000f00000000000000000000000000000007800000000000000000000000000000078000000000000000000000000000000f0000000003800000000000000000000f0000000003c0000000000000000000078000000003c00000000000000000000f8000000007800000000000000000001f0000000007800000000000000000003f0000000003c00000000000000000003f8000000003c00000000000000000001f8000000007800000000000000000000f000000000780000000000000000000070000000003c0000000000000000000078000000003c0000000000000000000038000000007800000000000000000000f0000000007800000000000000000001e0000000003c00000000000000000001e0000000003c00000000000000000000f0000000007800000000000000000007f0000000007800000000000000000007e000000000380000000000000000000fe0000000000f00c0000030000c00000ff0000000003fc1e0000038000e000007f000000000fde3f66666fd99bf666667e000000000ffefffffffffffffffffffe0000000007bfffffffffffffffffffff000000000333ffffffffffffffffffdf0000000000019999999e66679999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C10 : Nat :=
  0x30000000000000000000000000000000799999999e6666666660000000000000b7ffffffe7fffffffc933300000000009599999986666666663ffc800000000050000000b4000000031331c00000000045000000fc00000000e167c000000000e400000078000000b441808000000000f640000030000000ff813b000000000050000000b4000000790121000000000049500000fc0000003e168b8000000000fe4000007800000b4418038000000000e16400003000000ff813a1000000000041000000b4000007901201000000000040950000fc000003e168838000000000e1e40000780000b4418003800000000150164000300000ff813a01000000000118100000b4000079012001000000000094095000fc00003e1688038000000000b61e400078000b441800038000000001dd01640030000ff813a0010000000001fd8100b402d2d7901200010000000000bd4095fc1bf3f38168800380000000009b61e4781de1e0418000038000000001f1d0167a06c8e9e13a00010000000001c3d810866f051b05200001000000000083d40948080405c3880003800000000081b61f24220404704000038000000001c31d00340e640244ac00010000000001c03d81c898a801841800010000000000803d4100e430000e1000038000000000801b620044140001ac00038000000001c031c4803e5200005800010000000001c003cc40065a00003c333100000000048003d520000c0001b0666380000000070001b72000180003ccfff0800000000200031e4000000005dafff4000000000200003d80000000044e6667000000000700003c0000000004403331000000000700001a000000000730000100000000020000346000000000e00003800000000200000990000000384800038000000007000018380000006e5400010000000007ccccf128000000b54800010000000004666664c0000000901800038000000004fffff450000000514800038000000002fffff4480000001f9c0001000000000266666d68000000a97800010000000007ccccc030000000f0900003800000000700000c6000000051c0000380000000020000040000000031cc00010000000002000002000000000718000100000000070000120000000065100003800000000700002900000000c4ac0003800000000200000d198000016d380001000000000200000ff24000012c3c0001000000000700007638e00000a4fc00038000000007cccc1027a033003638c003800000000466662136067c817acd80010000000004ffffc884c831c1fa8bc0010000000002ffff591dba89469e33c003800000000266671017c88a0c91238c038000000007cccd8147cd3c9630c6d8010000000007000348cdf27451e742bc0100000000020001a99f1321490301bc0380000000020003ecfb258a8a2180b8c380000000070003f8146443a008786d8100000000070001c37ef6cf51f1902bc1000000000200030da2d0af4c78081bc380000000020001169c035380fe680b8f80000000070000489e078600b42786d900000000070005c9ff0fedc000a902bd000000000200001a2d0b65e0000081bf800000000200116fc0030ff0c02680bb8000000007000489e00782d1e002786d0000000007005c9ff00fc003f00a902900000000020001a2d00b4002d000081880000000020116fc00030000c002680a800000000700489e00078001e0002787000000000705c9ff000fc003f000a9020000000002001a2d000b4002d00000820000000002116fc000030000c000268700000000070489e000078001e000027f00000000075c9ff0000fc003f0000a92000000000201a2d0000b4002d000000a000000000376fc0000030000c000026f0000000000109e0000078001e0000027000000000be1ff00000fc003f00000a2000000000e322d00000b4002d000000a00000000049f199999986666199999a90000000003327ffffff9fffe7fffffed0000000000019999999e66679999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U10 : Nat :=
  0x30000000000000000000000000000000799999999e6666666660000000000000fbfffffffffffffffef3330000000000ffffffffffffffffffffff80000000007ffffffffffffffffddfffc0000000007e666666fd999999981fffc000000000fe00000070000000000dff8000000000ff000000300000000001fe00000000007f000000000000000001ff00000000007e000000000000000000678000000000fe000000000000000000078000000000f00000000000000000000f0000000000780000000000000000000f000000000078000000000000000000078000000000f0000000000000000000078000000001c00000000000000000000f0000000001e00000000000000000000f0000000000e0000000000000000000078000000000f0000000000000000000078000000001f80000000000000000000f0000000001fc0000000000000000000f0000000000fc000000000000000000078000000000f8000000000000000000078000000001f00000000000000000000f0000000001e00000000000000000000f0000000000f0000000000000000000078000000000f0000000000000000000078000000001e00000000000000000000f0000000001e00000000000000000000f0000000000f0000000000000000000078000000000f0000000000000000000078000000001e00000000000000000000f0000000001e00000000000000000000f0000000006f0000000000000000000078000000007f0000000000000000000078000000003e0000000000000000000060000000003e0000000000000000000070000000007f00000000000000000000f0000000007f00000000000000000000f0000000003e0000000000000000000078000000003c0000000000000000000078000000007800000000000000000000f0000000007c00000000000000000000f0000000007c0000000000000000000078000000007f0000000000000000000078000000003f00000000000000000000f0000000003e00000000000000000000f0000000007c000000000000000000007800000000780000000000000000000078000000003c00000000000000000000f0000000003c00000000000000000000f00000000078000000000000000000007800000000780000000000000000000078000000003c00000000000000000000f0000000003c00000000000000000000f000000000780000000000000000000078000000007c0000000000000000000078000000007c00000000000000000000f0000000007f00000000000000000000f0000000003f0000000000000000000078000000003e0000000000000000000078000000007c00000000000000000000f0000000007800000000000000000000f0000000003c0000000000000000000078000000003c0000000000000000000078000000007800000000000000000000f0000000007800000000000000000000f0000000003c0000000000000000000078000000003c00000000000000000000f8000000007800000000000000000001f0000000007800000000000000000003f0000000003c00000000000000000003f8000000003c00000000000000000001f8000000007800000000000000000000f000000000780000000000000000000070000000003c0000000000000000000078000000003c0000000000000000000038000000007800000000000000000000f0000000007800000000000000000001e0000000003c00000000000000000001e0000000003c00000000000000000000f0000000007800000000000000000007f0000000007800000000000000000007e000000000380000000000000000000fe0000000000f00c0000030000c00000ff0000000003fc1e0000038000e000007f000000000fde3f66666fd99bf666667e000000000ffefffffffffffffffffffe0000000007bfffffffffffffffffffff000000000333ffffffffffffffffffdf0000000000019999999e66679999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C11 : Nat :=
  0xc000000000000000000000000000000186200000000000000000000000000002dfa00000000000000000000000000002565999999e6666666660000000000001403fffffe7fffffffc933300000000005419999986666666663ffc8000000002d0000000b4000000031331c000000003b5000000fc00000000e167c0000000010400000078000000b4418080000000011640000030000000ff813b000000000390000000b4000000790121000000000389500000fc0000003e168b80000000011e4000007800000b4418038000000001016400003000000ff813a1000000000381000000b4000007901201000000000540950000fc000003e16883800000000461e40000780000b4418003800000000250164000300000ff813a01000000000098100000b4000079012001000000000594095000fc00003e1688038000000007361e400078000b4418000380000000021d01640030000ff813a00100000000023d8100b402d2d79012000100000000073d4095fc1bf3f38168800380000000071b61e4781de1e041800003800000000231d0167a06c8e9e13a0001000000000203d810866f051b05200001000000000703d40948080405c3880003800000000701b61f24220404704000038000000002031d00340e640244ac00010000000002003d81c898a801841800010000000007003d4100e430000e1000038000000007001b620044140001ac000380000000020031c4803e52000058000100000000020003cc40065a00003c333100000000070003d520000c0001b0666380000000070001b72000180003ccfff0800000000200031e4000000005dafff4000000000200003d80000000044e6667000000000700003c0000000004403331000000000700001a000000000730000100000000020000346000000000e00003800000000200000990000000384800038000000007000018380000006e5400010000000007ccccf128000000b54800010000000004666664c0000000901800038000000004fffff450000000514800038000000002fffff4480000001f9c0001000000000266666d68000000a97800010000000007ccccc030000000f0900003800000000700000c6000000051c0000380000000020000040000000031cc00010000000002000002000000000718000100000000070000120000000065100003800000000700002900000000c4ac0003800000000200000d198000016d380001000000000200000ff24000012c3c0001000000000700007638e00000a4fc00038000000007cccc1027a033003638c003800000000466662136067c817acd80010000000004ffffc884c831c1fa8bc0010000000002ffff591dba89469e33c003800000000266671017c88a0c91238c038000000007cccd8147cd3c9630c6d8010000000007000348cdf27451e742bc0100000000020001a99f1321490301bc0380000000020003ecfb258a8a2180b8c380000000070003f8146443a008786d8100000000070001c37ef6cf51f1902bc1000000000200030da2d0af4c78081bc380000000020001169c035380fe680b8f80000000070000489e078600b42786d900000000070005c9ff0fedc000a902bd000000000200001a2d0b65e0000081bf800000000200116fc0030ff0c02680bb8000000007000489e00782d1e002786d0000000007005c9ff00fc003f00a902900000000020001a2d00b4002d000081880000000020116fc00030000c002680a800000000700489e00078001e0002787000000000705c9ff000fc003f000a9020000000002001a2d000b4002d00000820000000002116fc000030000c000268700000000070489e000078001e000027f00000000075c9ff0000fc003f0000a92000000000201a2d0000b4002d000000a000000000376fc0000030000c000026f0000000000109e0000078001e0000027000000000be1ff00000fc003f00000a2000000000e322d00000b4002d000000a00000000049f199999986666199999a90000000003327ffffff9fffe7fffffed0000000000019999999e66679999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U11 : Nat :=
  0xc0000000000000000000000000000001c6200000000000000000000000000003ffe00000000000000000000000000003ffd999999e6666666660000000000001fffffffffffffffffef3330000000000ffffffffffffffffffffff8000000003fffffffffffffffffddfffc000000003fe666666fd999999981fffc000000001fe00000070000000000dff8000000001ff000000300000000001fe0000000003ff000000000000000001ff0000000003fe000000000000000000678000000001fe000000000000000000078000000001f00000000000000000000f0000000003f80000000000000000000f000000000778000000000000000000078000000007f0000000000000000000078000000003c00000000000000000000f0000000001e00000000000000000000f0000000007e0000000000000000000078000000007f0000000000000000000078000000003f80000000000000000000f0000000003fc0000000000000000000f0000000007fc000000000000000000078000000007f8000000000000000000078000000003f00000000000000000000f0000000003e00000000000000000000f0000000007f0000000000000000000078000000007f0000000000000000000078000000003e00000000000000000000f0000000003e00000000000000000000f0000000007f0000000000000000000078000000007f0000000000000000000078000000003e00000000000000000000f0000000003e00000000000000000000f0000000007f0000000000000000000078000000007f0000000000000000000078000000003e0000000000000000000060000000003e0000000000000000000070000000007f00000000000000000000f0000000007f00000000000000000000f0000000003e0000000000000000000078000000003c0000000000000000000078000000007800000000000000000000f0000000007c00000000000000000000f0000000007c0000000000000000000078000000007f0000000000000000000078000000003f00000000000000000000f0000000003e00000000000000000000f0000000007c000000000000000000007800000000780000000000000000000078000000003c00000000000000000000f0000000003c00000000000000000000f00000000078000000000000000000007800000000780000000000000000000078000000003c00000000000000000000f0000000003c00000000000000000000f000000000780000000000000000000078000000007c0000000000000000000078000000007c00000000000000000000f0000000007f00000000000000000000f0000000003f0000000000000000000078000000003e0000000000000000000078000000007c00000000000000000000f0000000007800000000000000000000f0000000003c0000000000000000000078000000003c0000000000000000000078000000007800000000000000000000f0000000007800000000000000000000f0000000003c0000000000000000000078000000003c00000000000000000000f8000000007800000000000000000001f0000000007800000000000000000003f0000000003c00000000000000000003f8000000003c00000000000000000001f8000000007800000000000000000000f000000000780000000000000000000070000000003c0000000000000000000078000000003c0000000000000000000038000000007800000000000000000000f0000000007800000000000000000001e0000000003c00000000000000000001e0000000003c00000000000000000000f0000000007800000000000000000007f0000000007800000000000000000007e000000000380000000000000000000fe0000000000f00c0000030000c00000ff0000000003fc1e0000038000e000007f000000000fde3f66666fd99bf666667e000000000ffefffffffffffffffffffe0000000007bfffffffffffffffffffff000000000333ffffffffffffffffffdf0000000000019999999e66679999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C12 : Nat :=
  0xc000000000000000000000000000000186666666619980000000000000000002dfffffffcfffc0000000000000000002566666664999866666600000000000014000000018003ffffc933300000000005400000000000666663ffc8000000002d0000000b4000000031331c000000003b5000000fc00000000e167c0000000010400000078000000b4418080000000011640000030000000ff813b000000000390000000b4000000790121000000000389500000fc0000003e168b80000000011e4000007800000b4418038000000001016400003000000ff813a1000000000381000000b4000007901201000000000540950000fc000003e16883800000000461e40000780000b4418003800000000250164000300000ff813a01000000000098100000b4000079012001000000000594095000fc00003e1688038000000007361e400078000b4418000380000000021d01640030000ff813a00100000000023d8100b402d2d79012000100000000073d4095fc1bf3f38168800380000000071b61e4781de1e041800003800000000231d0167a06c8e9e13a0001000000000203d810866f051b05200001000000000703d40948080405c3880003800000000701b61f24220404704000038000000002031d00340e640244ac00010000000002003d81c898a801841800010000000007003d4100e430000e1000038000000007001b620044140001ac000380000000020031c4803e52000058000100000000020003cc40065a00003c333100000000070003d520000c0001b0666380000000070001b72000180003ccfff0800000000200031e4000000005dafff4000000000200003d80000000044e6667000000000700003c0000000004403331000000000700001a000000000730000100000000020000346000000000e00003800000000200000990000000384800038000000007000018380000006e5400010000000007ccccf128000000b54800010000000004666664c0000000901800038000000004fffff450000000514800038000000002fffff4480000001f9c0001000000000266666d68000000a97800010000000007ccccc030000000f0900003800000000700000c6000000051c0000380000000020000040000000031cc00010000000002000002000000000718000100000000070000120000000065100003800000000700002900000000c4ac0003800000000200000d198000016d380001000000000200000ff24000012c3c0001000000000700007638e00000a4fc00038000000007cccc1027a033003638c003800000000466662136067c817acd80010000000004ffffc884c831c1fa8bc0010000000002ffff591dba89469e33c003800000000266671017c88a0c91238c038000000007cccd8147cd3c9630c6d8010000000007000348cdf27451e742bc0100000000020001a99f1321490301bc0380000000020003ecfb258a8a2180b8c380000000070003f8146443a008786d8100000000070001c37ef6cf51f1902bc1000000000200030da2d0af4c78081bc380000000020001169c035380fe680b8f80000000070000489e078600b42786d900000000070005c9ff0fedc000a902bd000000000200001a2d0b65e0000081bf800000000200116fc0030ff0c02680bb8000000007000489e00782d1e002786d0000000007005c9ff00fc003f00a902900000000020001a2d00b4002d000081880000000020116fc00030000c002680a800000000700489e00078001e0002787000000000705c9ff000fc003f000a9020000000002001a2d000b4002d00000820000000002116fc000030000c000268700000000070489e000078001e000027f00000000075c9ff0000fc003f0000a92000000000201a2d0000b4002d000000a000000000376fc0000030000c000026f0000000000109e0000078001e0000027000000000be1ff00000fc003f00000a2000000000e322d00000b4002d000000a00000000049f199999986666199999a90000000003327ffffff9fffe7fffffed0000000000019999999e66679999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U12 : Nat :=
  0xc0000000000000000000000000000001c6666666619980000000000000000003ffffffffefffc0000000000000000003ffffffffffffe6666660000000000001fffffffffffffffffef3330000000000ffffffffffffffffffffff8000000003fffffffffffffffffddfffc000000003fe666666fd999999981fffc000000001fe00000070000000000dff8000000001ff000000300000000001fe0000000003ff000000000000000001ff0000000003fe000000000000000000678000000001fe000000000000000000078000000001f00000000000000000000f0000000003f80000000000000000000f000000000778000000000000000000078000000007f0000000000000000000078000000003c00000000000000000000f0000000001e00000000000000000000f0000000007e0000000000000000000078000000007f0000000000000000000078000000003f80000000000000000000f0000000003fc0000000000000000000f0000000007fc000000000000000000078000000007f8000000000000000000078000000003f00000000000000000000f0000000003e00000000000000000000f0000000007f0000000000000000000078000000007f0000000000000000000078000000003e00000000000000000000f0000000003e00000000000000000000f0000000007f0000000000000000000078000000007f0000000000000000000078000000003e00000000000000000000f0000000003e00000000000000000000f0000000007f0000000000000000000078000000007f0000000000000000000078000000003e0000000000000000000060000000003e0000000000000000000070000000007f00000000000000000000f0000000007f00000000000000000000f0000000003e0000000000000000000078000000003c0000000000000000000078000000007800000000000000000000f0000000007c00000000000000000000f0000000007c0000000000000000000078000000007f0000000000000000000078000000003f00000000000000000000f0000000003e00000000000000000000f0000000007c000000000000000000007800000000780000000000000000000078000000003c00000000000000000000f0000000003c00000000000000000000f00000000078000000000000000000007800000000780000000000000000000078000000003c00000000000000000000f0000000003c00000000000000000000f000000000780000000000000000000078000000007c0000000000000000000078000000007c00000000000000000000f0000000007f00000000000000000000f0000000003f0000000000000000000078000000003e0000000000000000000078000000007c00000000000000000000f0000000007800000000000000000000f0000000003c0000000000000000000078000000003c0000000000000000000078000000007800000000000000000000f0000000007800000000000000000000f0000000003c0000000000000000000078000000003c00000000000000000000f8000000007800000000000000000001f0000000007800000000000000000003f0000000003c00000000000000000003f8000000003c00000000000000000001f8000000007800000000000000000000f000000000780000000000000000000070000000003c0000000000000000000078000000003c0000000000000000000038000000007800000000000000000000f0000000007800000000000000000001e0000000003c00000000000000000001e0000000003c00000000000000000000f0000000007800000000000000000007f0000000007800000000000000000007e000000000380000000000000000000fe0000000000f00c0000030000c00000ff0000000003fc1e0000038000e000007f000000000fde3f66666fd99bf666667e000000000ffefffffffffffffffffffe0000000007bfffffffffffffffffffff000000000333ffffffffffffffffffdf0000000000019999999e66679999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C13 : Nat :=
  0xc000000000000000000000000000000186666666619999999998000000000002dfffffffcfffffffffe4cc00000000025666666649999999998ff9800000000140000000180000000b44cd000000000054000000000000000ff8070000000002d0000000b4000000079001c000000003b5000000fc00000003e167c0000000010400000078000000b4418080000000011640000030000000ff813b000000000390000000b4000000790121000000000389500000fc0000003e168b80000000011e4000007800000b4418038000000001016400003000000ff813a1000000000381000000b4000007901201000000000540950000fc000003e16883800000000461e40000780000b4418003800000000250164000300000ff813a01000000000098100000b4000079012001000000000594095000fc00003e1688038000000007361e400078000b4418000380000000021d01640030000ff813a00100000000023d8100b402d2d79012000100000000073d4095fc1bf3f38168800380000000071b61e4781de1e041800003800000000231d0167a06c8e9e13a0001000000000203d810866f051b05200001000000000703d40948080405c3880003800000000701b61f24220404704000038000000002031d00340e640244ac00010000000002003d81c898a801841800010000000007003d4100e430000e1000038000000007001b620044140001ac000380000000020031c4803e52000058000100000000020003cc40065a00003c333100000000070003d520000c0001b0666380000000070001b72000180003ccfff0800000000200031e4000000005dafff4000000000200003d80000000044e6667000000000700003c0000000004403331000000000700001a000000000730000100000000020000346000000000e00003800000000200000990000000384800038000000007000018380000006e5400010000000007ccccf128000000b54800010000000004666664c0000000901800038000000004fffff450000000514800038000000002fffff4480000001f9c0001000000000266666d68000000a97800010000000007ccccc030000000f0900003800000000700000c6000000051c0000380000000020000040000000031cc00010000000002000002000000000718000100000000070000120000000065100003800000000700002900000000c4ac0003800000000200000d198000016d380001000000000200000ff24000012c3c0001000000000700007638e00000a4fc00038000000007cccc1027a033003638c003800000000466662136067c817acd80010000000004ffffc884c831c1fa8bc0010000000002ffff591dba89469e33c003800000000266671017c88a0c91238c038000000007cccd8147cd3c9630c6d8010000000007000348cdf27451e742bc0100000000020001a99f1321490301bc0380000000020003ecfb258a8a2180b8c380000000070003f8146443a008786d8100000000070001c37ef6cf51f1902bc1000000000200030da2d0af4c78081bc380000000020001169c035380fe680b8f80000000070000489e078600b42786d900000000070005c9ff0fedc000a902bd000000000200001a2d0b65e0000081bf800000000200116fc0030ff0c02680bb8000000007000489e00782d1e002786d0000000007005c9ff00fc003f00a902900000000020001a2d00b4002d000081880000000020116fc00030000c002680a800000000700489e00078001e0002787000000000705c9ff000fc003f000a9020000000002001a2d000b4002d00000820000000002116fc000030000c000268700000000070489e000078001e000027f00000000075c9ff0000fc003f0000a92000000000201a2d0000b4002d000000a000000000376fc0000030000c000026f0000000000109e0000078001e0000027000000000be1ff00000fc003f00000a2000000000e322d00000b4002d000000a00000000049f199999986666199999a90000000003327ffffff9fffe7fffffed0000000000019999999e66679999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U13 : Nat :=
  0xc0000000000000000000000000000001c6666666619999999998000000000003ffffffffeffffffffffccc0000000003fffffffffffffffffffffd8000000001fffffffffffffffffff7ff8000000000ffffffffffffffffffffff8000000003ffffffffffffffffffdfffc000000003fe666666fd9999999b1fffc000000001fe00000070000000000dff8000000001ff000000300000000001fe0000000003ff000000000000000001ff0000000003fe000000000000000000678000000001fe000000000000000000078000000001f00000000000000000000f0000000003f80000000000000000000f000000000778000000000000000000078000000007f0000000000000000000078000000003c00000000000000000000f0000000001e00000000000000000000f0000000007e0000000000000000000078000000007f0000000000000000000078000000003f80000000000000000000f0000000003fc0000000000000000000f0000000007fc000000000000000000078000000007f8000000000000000000078000000003f00000000000000000000f0000000003e00000000000000000000f0000000007f0000000000000000000078000000007f0000000000000000000078000000003e00000000000000000000f0000000003e00000000000000000000f0000000007f0000000000000000000078000000007f0000000000000000000078000000003e00000000000000000000f0000000003e00000000000000000000f0000000007f0000000000000000000078000000007f0000000000000000000078000000003e0000000000000000000060000000003e0000000000000000000070000000007f00000000000000000000f0000000007f00000000000000000000f0000000003e0000000000000000000078000000003c0000000000000000000078000000007800000000000000000000f0000000007c00000000000000000000f0000000007c0000000000000000000078000000007f0000000000000000000078000000003f00000000000000000000f0000000003e00000000000000000000f0000000007c000000000000000000007800000000780000000000000000000078000000003c00000000000000000000f0000000003c00000000000000000000f00000000078000000000000000000007800000000780000000000000000000078000000003c00000000000000000000f0000000003c00000000000000000000f000000000780000000000000000000078000000007c0000000000000000000078000000007c00000000000000000000f0000000007f00000000000000000000f0000000003f0000000000000000000078000000003e0000000000000000000078000000007c00000000000000000000f0000000007800000000000000000000f0000000003c0000000000000000000078000000003c0000000000000000000078000000007800000000000000000000f0000000007800000000000000000000f0000000003c0000000000000000000078000000003c00000000000000000000f8000000007800000000000000000001f0000000007800000000000000000003f0000000003c00000000000000000003f8000000003c00000000000000000001f8000000007800000000000000000000f000000000780000000000000000000070000000003c0000000000000000000078000000003c0000000000000000000038000000007800000000000000000000f0000000007800000000000000000001e0000000003c00000000000000000001e0000000003c00000000000000000000f0000000007800000000000000000007f0000000007800000000000000000007e000000000380000000000000000000fe0000000000f00c0000030000c00000ff0000000003fc1e0000038000e000007f000000000fde3f66666fd99bf666667e000000000ffefffffffffffffffffffe0000000007bfffffffffffffffffffff000000000333ffffffffffffffffffdf0000000000019999999e66679999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C14 : Nat :=
  0xc000000000000000000000000000000186666666619999999998000000000002dfffffffcfffffffffe4ccc0000000025666666649999999998ff9200000000140000000180000000b44cc700000000054000000000000000ff807d000000002d0000000b40000000790080000000003b5000000fc00000003e16ec0000000010400000078000000b4418040000000011640000030000000ff813ae00000000390000000b4000000790120e00000000389500000fc0000003e168840000000011e4000007800000b4418004000000001016400003000000ff813a0e00000000381000000b4000007901200e00000000540950000fc000003e16880400000000461e40000780000b4418000400000000250164000300000ff813a00e00000000098100000b4000079012000e00000000594095000fc00003e1688004000000007361e400078000b4418000040000000021d01640030000ff813a000e0000000023d8100b402d2d790120000e0000000073d4095fc1bf3f38168800040000000071b61e4781de1e041800000400000000231d0167a06c8e9e13a0000e00000000203d810866f051b05200000e00000000703d40948080405c3880000400000000701b61f24220404704000004000000002031d00340e640244ac0000e000000002003d81c898a80184180000e000000007003d4100e430000e1000004000000007001b620044140001ac000040000000020031c4803e520000580000e0000000020003cc40065a00003c3333e0000000070003d520000c0001b0666640000000070001b72000180003ccffff400000000200031e4000000005daffff200000000200003d80000000044e6666200000000700003c0000000004403333c00000000700001a000000000730000100000000020000346000000000e00003800000000200000990000000384800038000000007000018380000006e5400010000000007ccccf128000000b54800010000000004666664c0000000901800038000000004fffff450000000514800038000000002fffff4480000001f9c0001000000000266666d68000000a97800010000000007ccccc030000000f0900003800000000700000c6000000051c0000380000000020000040000000031cc00010000000002000002000000000718000100000000070000120000000065100003800000000700002900000000c4ac0003800000000200000d198000016d380001000000000200000ff24000012c3c0001000000000700007638e00000a4fc00038000000007cccc1027a033003638c003800000000466662136067c817acd80010000000004ffffc884c831c1fa8bc0010000000002ffff591dba89469e33c003800000000266671017c88a0c91238c038000000007cccd8147cd3c9630c6d8010000000007000348cdf27451e742bc0100000000020001a99f1321490301bc0380000000020003ecfb258a8a2180b8c380000000070003f8146443a008786d8100000000070001c37ef6cf51f1902bc1000000000200030da2d0af4c78081bc380000000020001169c035380fe680b8f80000000070000489e078600b42786d900000000070005c9ff0fedc000a902bd000000000200001a2d0b65e0000081bf800000000200116fc0030ff0c02680bb8000000007000489e00782d1e002786d0000000007005c9ff00fc003f00a902900000000020001a2d00b4002d000081880000000020116fc00030000c002680a800000000700489e00078001e0002787000000000705c9ff000fc003f000a9020000000002001a2d000b4002d00000820000000002116fc000030000c000268700000000070489e000078001e000027f00000000075c9ff0000fc003f0000a92000000000201a2d0000b4002d000000a000000000376fc0000030000c000026f0000000000109e0000078001e0000027000000000be1ff00000fc003f00000a2000000000e322d00000b4002d000000a00000000049f199999986666199999a90000000003327ffffff9fffe7fffffed0000000000019999999e66679999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U14 : Nat :=
  0xc0000000000000000000000000000001c6666666619999999998000000000003ffffffffeffffffffffcccc000000003fffffffffffffffffffffde000000001fffffffffffffffffff7fff000000000fffffffffffffffffffffff000000003ffffffffffffffffffdfffc000000003fe666666fd9999999b1fffc000000001fe00000070000000000dffc000000001ff000000300000000001ffe000000003ff000000000000000001ffe000000003fe00000000000000000067c000000001fe00000000000000000007c000000001f00000000000000000000fe000000003f80000000000000000000fe0000000077800000000000000000007c000000007f000000000000000000007c000000003c00000000000000000000fe000000001e00000000000000000000fe000000007e000000000000000000007c000000007f000000000000000000007c000000003f80000000000000000000fe000000003fc0000000000000000000fe000000007fc00000000000000000007c000000007f800000000000000000007c000000003f00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f000000000000000000007c000000003e00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f000000000000000000007c000000003e00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f00000000000000000000fc000000003e00000000000000000000fe000000003e000000000000000000007e000000007f00000000000000000000fc000000007f00000000000000000000f0000000003e0000000000000000000078000000003c0000000000000000000078000000007800000000000000000000f0000000007c00000000000000000000f0000000007c0000000000000000000078000000007f0000000000000000000078000000003f00000000000000000000f0000000003e00000000000000000000f0000000007c000000000000000000007800000000780000000000000000000078000000003c00000000000000000000f0000000003c00000000000000000000f00000000078000000000000000000007800000000780000000000000000000078000000003c00000000000000000000f0000000003c00000000000000000000f000000000780000000000000000000078000000007c0000000000000000000078000000007c00000000000000000000f0000000007f00000000000000000000f0000000003f0000000000000000000078000000003e0000000000000000000078000000007c00000000000000000000f0000000007800000000000000000000f0000000003c0000000000000000000078000000003c0000000000000000000078000000007800000000000000000000f0000000007800000000000000000000f0000000003c0000000000000000000078000000003c00000000000000000000f8000000007800000000000000000001f0000000007800000000000000000003f0000000003c00000000000000000003f8000000003c00000000000000000001f8000000007800000000000000000000f000000000780000000000000000000070000000003c0000000000000000000078000000003c0000000000000000000038000000007800000000000000000000f0000000007800000000000000000001e0000000003c00000000000000000001e0000000003c00000000000000000000f0000000007800000000000000000007f0000000007800000000000000000007e000000000380000000000000000000fe0000000000f00c0000030000c00000ff0000000003fc1e0000038000e000007f000000000fde3f66666fd99bf666667e000000000ffefffffffffffffffffffe0000000007bfffffffffffffffffffff000000000333ffffffffffffffffffdf0000000000019999999e66679999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C15 : Nat :=
  0xc000000000000000000000000000000186666666619999999998000000000002dfffffffcfffffffffe4ccc0000000025666666649999999998ff9200000000140000000180000000b44cc700000000054000000000000000ff807d000000002d0000000b40000000790080000000003b5000000fc00000003e16ec0000000010400000078000000b4418040000000011640000030000000ff813ae00000000390000000b4000000790120e00000000389500000fc0000003e168840000000011e4000007800000b4418004000000001016400003000000ff813a0e00000000381000000b4000007901200e00000000540950000fc000003e16880400000000461e40000780000b4418000400000000250164000300000ff813a00e00000000098100000b4000079012000e00000000594095000fc00003e1688004000000007361e400078000b4418000040000000021d01640030000ff813a000e0000000023d8100b402d2d790120000e0000000073d4095fc1bf3f38168800040000000071b61e4781de1e041800000400000000231d0167a06c8e9e13a0000e00000000203d810866f051b05200000e00000000703d40948080405c3880000400000000701b61f24220404704000004000000002031d00340e640244ac0000e000000002003d81c898a80184180000e000000007003d4100e430000e1000004000000007001b620044140001ac000040000000020031c4803e520000580000e0000000020003cc40065a00003c3333e0000000070003d520000c0001b0666640000000070001b72000180003ccffff400000000200031e4000000005daffff200000000200003d80000000044e6666200000000700003c0000000004403333e00000000700001a0000000007300000e0000000020000346000000000e00000400000000200000990000000384800004000000007000018380000006e540000e000000007ccccf128000000b5480000e000000004666664c0000000901800004000000004fffff450000000514800004000000002fffff4480000001f9c0000e00000000266666d68000000a9780000e000000007ccccc030000000f0900000400000000700000c6000000051c0000040000000020000040000000031cc0000e0000000020000020000000007180000e0000000070000120000000065100000400000000700002900000000c4ac0000400000000200000d198000016d380000e00000000200000ff24000012c3c0000e00000000700007638e00000a4fc00004000000007cccc1027a033003638c000400000000466662136067c817acd8000e000000004ffffc884c831c1fa8bc000e000000002ffff591dba89469e33c000400000000266671017c88a0c91238c004000000007cccd8147cd3c9630c6d800e000000007000348cdf27451e742bc00e0000000020001a99f1321490301bc0040000000020003ecfb258a8a2180b8c040000000070003f8146443a008786d80e0000000070001c37ef6cf51f1902bc0e00000000200030da2d0af4c78081bc040000000020001169c035380fe680b8c40000000070000489e078600b42786d8e0000000070005c9ff0fedc000a902bce00000000200001a2d0b65e0000081bc400000000200116fc0030ff0c02680b84000000007000489e00782d1e002786ce000000007005c9ff00fc003f00a9029a0000000020001a2d00b4002d000081900000000020116fc00030000c002680a400000000700489e00078001e0002786600000000705c9ff000fc003f000a9026000000002001a2d000b4002d0000082c000000002116fc000030000c000268700000000070489e000078001e000027f00000000075c9ff0000fc003f0000a92000000000201a2d0000b4002d000000a000000000376fc0000030000c000026f0000000000109e0000078001e0000027000000000be1ff00000fc003f00000a2000000000e322d00000b4002d000000a00000000049f199999986666199999a90000000003327ffffff9fffe7fffffed0000000000019999999e66679999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U15 : Nat :=
  0xc0000000000000000000000000000001c6666666619999999998000000000003ffffffffeffffffffffcccc000000003fffffffffffffffffffffde000000001fffffffffffffffffff7fff000000000fffffffffffffffffffffff000000003ffffffffffffffffffdfffc000000003fe666666fd9999999b1fffc000000001fe00000070000000000dffc000000001ff000000300000000001ffe000000003ff000000000000000001ffe000000003fe00000000000000000067c000000001fe00000000000000000007c000000001f00000000000000000000fe000000003f80000000000000000000fe0000000077800000000000000000007c000000007f000000000000000000007c000000003c00000000000000000000fe000000001e00000000000000000000fe000000007e000000000000000000007c000000007f000000000000000000007c000000003f80000000000000000000fe000000003fc0000000000000000000fe000000007fc00000000000000000007c000000007f800000000000000000007c000000003f00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f000000000000000000007c000000003e00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f000000000000000000007c000000003e00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f00000000000000000000fc000000003e00000000000000000000fe000000003e000000000000000000007e000000007f00000000000000000000fe000000007f00000000000000000000fe000000003e000000000000000000007c000000003c000000000000000000007c000000007800000000000000000000fe000000007c00000000000000000000fe000000007c000000000000000000007c000000007f000000000000000000007c000000003f00000000000000000000fe000000003e00000000000000000000fe000000007c000000000000000000007c0000000078000000000000000000007c000000003c00000000000000000000fe000000003c00000000000000000000fe0000000078000000000000000000007c0000000078000000000000000000007c000000003c00000000000000000000fe000000003c00000000000000000000fe0000000078000000000000000000007c000000007c000000000000000000007c000000007c00000000000000000000fe000000007f00000000000000000000fe000000003f000000000000000000007c000000003e000000000000000000007c000000007c00000000000000000000fe000000007800000000000000000000fe000000003c000000000000000000007c000000003c000000000000000000007c000000007800000000000000000000fe000000007800000000000000000000fe000000003c000000000000000000007c000000003c00000000000000000000fc000000007800000000000000000001fe000000007800000000000000000003fe000000003c00000000000000000003fc000000003c00000000000000000001fc000000007800000000000000000000fe0000000078000000000000000000007e000000003c0000000000000000000078000000003c000000000000000000003c000000007800000000000000000000fe000000007800000000000000000001ee000000003c00000000000000000001ec000000003c00000000000000000000f0000000007800000000000000000007f0000000007800000000000000000007e000000000380000000000000000000fe0000000000f00c0000030000c00000ff0000000003fc1e0000038000e000007f000000000fde3f66666fd99bf666667e000000000ffefffffffffffffffffffe0000000007bfffffffffffffffffffff000000000333ffffffffffffffffffdf0000000000019999999e66679999999e0000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C16 : Nat :=
  0xc000000000000000000000000000000186666666619999999998000000000002dfffffffcfffffffffe4ccc0000000025666666649999999998ff9200000000140000000180000000b44cc700000000054000000000000000ff807d000000002d0000000b40000000790080000000003b5000000fc00000003e16ec0000000010400000078000000b4418040000000011640000030000000ff813ae00000000390000000b4000000790120e00000000389500000fc0000003e168840000000011e4000007800000b4418004000000001016400003000000ff813a0e00000000381000000b4000007901200e00000000540950000fc000003e16880400000000461e40000780000b4418000400000000250164000300000ff813a00e00000000098100000b4000079012000e00000000594095000fc00003e1688004000000007361e400078000b4418000040000000021d01640030000ff813a000e0000000023d8100b402d2d790120000e0000000073d4095fc1bf3f38168800040000000071b61e4781de1e041800000400000000231d0167a06c8e9e13a0000e00000000203d810866f051b05200000e00000000703d40948080405c3880000400000000701b61f24220404704000004000000002031d00340e640244ac0000e000000002003d81c898a80184180000e000000007003d4100e430000e1000004000000007001b620044140001ac000040000000020031c4803e520000580000e0000000020003cc40065a00003c3333e0000000070003d520000c0001b0666640000000070001b72000180003ccffff400000000200031e4000000005daffff200000000200003d80000000044e6666200000000700003c0000000004403333e00000000700001a0000000007300000e0000000020000346000000000e00000400000000200000990000000384800004000000007000018380000006e540000e000000007ccccf128000000b5480000e000000004666664c0000000901800004000000004fffff450000000514800004000000002fffff4480000001f9c0000e00000000266666d68000000a9780000e000000007ccccc030000000f0900000400000000700000c6000000051c0000040000000020000040000000031cc0000e0000000020000020000000007180000e0000000070000120000000065100000400000000700002900000000c4ac0000400000000200000d198000016d380000e00000000200000ff24000012c3c0000e00000000700007638e00000a4fc00004000000007cccc1027a033003638c000400000000466662136067c817acd8000e000000004ffffc884c831c1fa8bc000e000000002ffff591dba89469e33c000400000000266671017c88a0c91238c004000000007cccd8147cd3c9630c6d800e000000007000348cdf27451e742bc00e0000000020001a99f1321490301bc0040000000020003ecfb258a8a2180b8c040000000070003f8146443a008786d80e0000000070001c37ef6cf51f1902bc0e00000000200030da2d0af4c78081bc040000000020001169c035380fe680b8c40000000070000489e078600b42786d8e0000000070005c9ff0fedc000a902bce00000000200001a2d0b65e0000081bc400000000200116fc0030ff0c02680b84000000007000489e00782d1e002786ce000000007005c9ff00fc003f00a9029a0000000020001a2d00b4002d000081900000000020116fc00030000c002680a400000000700489e00078001e0002786200000000705c9ff000fc003f000a902a000000002001a2d000b4002d0000081c000000002116fc000030000c000268080000000070489e000078001e000027880000000075c9ff0000fc003f0000a91c00000000201a2d0000b4002d0000009c00000000376fc0000030000c00002688000000000109e0000078001e0000020800000000be1ff00000fc003f00000adc00000000e322d00000b4002d000000b40000000049f1999999866660000002a0000000003327ffffff9fffe500000028000000000019999999e66679666666a4000000000000000000000003ffffffb4000000000000000000000000666666180000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U16 : Nat :=
  0xc0000000000000000000000000000001c6666666619999999998000000000003ffffffffeffffffffffcccc000000003fffffffffffffffffffffde000000001fffffffffffffffffff7fff000000000fffffffffffffffffffffff000000003ffffffffffffffffffdfffc000000003fe666666fd9999999b1fffc000000001fe00000070000000000dffc000000001ff000000300000000001ffe000000003ff000000000000000001ffe000000003fe00000000000000000067c000000001fe00000000000000000007c000000001f00000000000000000000fe000000003f80000000000000000000fe0000000077800000000000000000007c000000007f000000000000000000007c000000003c00000000000000000000fe000000001e00000000000000000000fe000000007e000000000000000000007c000000007f000000000000000000007c000000003f80000000000000000000fe000000003fc0000000000000000000fe000000007fc00000000000000000007c000000007f800000000000000000007c000000003f00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f000000000000000000007c000000003e00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f000000000000000000007c000000003e00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f00000000000000000000fc000000003e00000000000000000000fe000000003e000000000000000000007e000000007f00000000000000000000fe000000007f00000000000000000000fe000000003e000000000000000000007c000000003c000000000000000000007c000000007800000000000000000000fe000000007c00000000000000000000fe000000007c000000000000000000007c000000007f000000000000000000007c000000003f00000000000000000000fe000000003e00000000000000000000fe000000007c000000000000000000007c0000000078000000000000000000007c000000003c00000000000000000000fe000000003c00000000000000000000fe0000000078000000000000000000007c0000000078000000000000000000007c000000003c00000000000000000000fe000000003c00000000000000000000fe0000000078000000000000000000007c000000007c000000000000000000007c000000007c00000000000000000000fe000000007f00000000000000000000fe000000003f000000000000000000007c000000003e000000000000000000007c000000007c00000000000000000000fe000000007800000000000000000000fe000000003c000000000000000000007c000000003c000000000000000000007c000000007800000000000000000000fe000000007800000000000000000000fe000000003c000000000000000000007c000000003c00000000000000000000fc000000007800000000000000000001fe000000007800000000000000000003fe000000003c00000000000000000003fc000000003c00000000000000000001fc000000007800000000000000000000fe0000000078000000000000000000007e000000003c0000000000000000000078000000003c000000000000000000003c000000007800000000000000000000fe000000007800000000000000000001ee000000003c00000000000000000001fc000000003c00000000000000000000f8000000007800000000000000000007f8000000007800000000000000000007fc00000000380000000000000000000ffc000000000f00c0000030000c00000ff8000000003fc1e0000038000e000007f800000000fde3f66666fd99bf666667fc00000000ffeffffffffffffffffffffc000000007bfffffffffffffffffffff000000000333ffffffffffffffffffff8000000000019999999e6667bfffffffc000000000000000000000003fffffffc000000000000000000000000666666380000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C17 : Nat :=
  0xc000000000000000000000000000000186666666619999999998000000000002dfffffffcfffffffffe4ccc0000000025666666649999999998ff9200000000140000000180000000b44cc700000000054000000000000000ff807d000000002d0000000b40000000790080000000003b5000000fc00000003e16ec0000000010400000078000000b4418040000000011640000030000000ff813ae00000000390000000b4000000790120e00000000389500000fc0000003e168840000000011e4000007800000b4418004000000001016400003000000ff813a0e00000000381000000b4000007901200e00000000540950000fc000003e16880400000000461e40000780000b4418000400000000250164000300000ff813a00e00000000098100000b4000079012000e00000000594095000fc00003e1688004000000007361e400078000b4418000040000000021d01640030000ff813a000e0000000023d8100b402d2d790120000e0000000073d4095fc1bf3f38168800040000000071b61e4781de1e041800000400000000231d0167a06c8e9e13a0000e00000000203d810866f051b05200000e00000000703d40948080405c3880000400000000701b61f24220404704000004000000002031d00340e640244ac0000e000000002003d81c898a80184180000e000000007003d4100e430000e1000004000000007001b620044140001ac000040000000020031c4803e520000580000e0000000020003cc40065a00003c3333e0000000070003d520000c0001b0666640000000070001b72000180003ccffff400000000200031e4000000005daffff200000000200003d80000000044e6666200000000700003c0000000004403333e00000000700001a0000000007300000e0000000020000346000000000e00000400000000200000990000000384800004000000007000018380000006e540000e000000007ccccf128000000b5480000e000000004666664c0000000901800004000000004fffff450000000514800004000000002fffff4480000001f9c0000e00000000266666d68000000a9780000e000000007ccccc030000000f0900000400000000700000c6000000051c0000040000000020000040000000031cc0000e0000000020000020000000007180000e0000000070000120000000065100000400000000700002900000000c4ac0000400000000200000d198000016d380000e00000000200000ff24000012c3c0000e00000000700007638e00000a4fc00004000000007cccc1027a033003638c000400000000466662136067c817acd8000e000000004ffffc884c831c1fa8bc000e000000002ffff591dba89469e33c000400000000266671017c88a0c91238c004000000007cccd8147cd3c9630c6d800e000000007000348cdf27451e742bc00e0000000020001a99f1321490301bc0040000000020003ecfb258a8a2180b8c040000000070003f8146443a008786d80e0000000070001c37ef6cf51f1902bc0e00000000200030da2d0af4c78081bc040000000020001169c035380fe680b8c40000000070000489e078600b42786d8e0000000070005c9ff0fedc000a902bce00000000200001a2d0b65e0000081bc400000000200116fc0030ff0c02680b84000000007000489e00782d1e002786ce000000007005c9ff00fc003f00a9029a0000000020001a2d00b4002d000081900000000020116fc00030000c002680a400000000700489e00078001e0002786200000000705c9ff000fc003f000a902a000000002001a2d000b4002d0000081c000000002116fc000030000c000268080000000070489e000078001e000027880000000075c9ff0000fc003f0000a91c00000000201a2d0000b4002d0000009c00000000376fc0000030000c00002688000000000109e0000078001e0000020800000000be1ff00000fc003f00000adc00000000e322d00000b4002d000000b40000000049f1980000000000000002a0000000003327fc0000600018000000280000000000199a6666499992666666a400000000000007ffffcffff3ffffffb4000000000000066666199986666666180000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U17 : Nat :=
  0xc0000000000000000000000000000001c6666666619999999998000000000003ffffffffeffffffffffcccc000000003fffffffffffffffffffffde000000001fffffffffffffffffff7fff000000000fffffffffffffffffffffff000000003ffffffffffffffffffdfffc000000003fe666666fd9999999b1fffc000000001fe00000070000000000dffc000000001ff000000300000000001ffe000000003ff000000000000000001ffe000000003fe00000000000000000067c000000001fe00000000000000000007c000000001f00000000000000000000fe000000003f80000000000000000000fe0000000077800000000000000000007c000000007f000000000000000000007c000000003c00000000000000000000fe000000001e00000000000000000000fe000000007e000000000000000000007c000000007f000000000000000000007c000000003f80000000000000000000fe000000003fc0000000000000000000fe000000007fc00000000000000000007c000000007f800000000000000000007c000000003f00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f000000000000000000007c000000003e00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f000000000000000000007c000000003e00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f00000000000000000000fc000000003e00000000000000000000fe000000003e000000000000000000007e000000007f00000000000000000000fe000000007f00000000000000000000fe000000003e000000000000000000007c000000003c000000000000000000007c000000007800000000000000000000fe000000007c00000000000000000000fe000000007c000000000000000000007c000000007f000000000000000000007c000000003f00000000000000000000fe000000003e00000000000000000000fe000000007c000000000000000000007c0000000078000000000000000000007c000000003c00000000000000000000fe000000003c00000000000000000000fe0000000078000000000000000000007c0000000078000000000000000000007c000000003c00000000000000000000fe000000003c00000000000000000000fe0000000078000000000000000000007c000000007c000000000000000000007c000000007c00000000000000000000fe000000007f00000000000000000000fe000000003f000000000000000000007c000000003e000000000000000000007c000000007c00000000000000000000fe000000007800000000000000000000fe000000003c000000000000000000007c000000003c000000000000000000007c000000007800000000000000000000fe000000007800000000000000000000fe000000003c000000000000000000007c000000003c00000000000000000000fc000000007800000000000000000001fe000000007800000000000000000003fe000000003c00000000000000000003fc000000003c00000000000000000001fc000000007800000000000000000000fe0000000078000000000000000000007e000000003c0000000000000000000078000000003c000000000000000000003c000000007800000000000000000000fe000000007800000000000000000001ee000000003c00000000000000000001fc000000003c00000000000000000000f8000000007800000000000000000007f8000000007800000000000000000007fc00000000380000000000000000000ffc000000000f00c0000030000c00000ff8000000003fc1e0000038000e000007f800000000fde3f66666fd99bf666667fc00000000ffeffffffffffffffffffffc000000007bfffffffffffffffffffff000000000333ffffffffffffffffffff80000000000199bfffffffffffffffffc00000000000007ffffdffff7fffffffc000000000000066666199986666666380000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def C18 : Nat :=
  0xc000000000000000000000000000000186666666619999999998000000000002dfffffffcfffffffffe4ccc0000000025666666649999999998ff9200000000140000000180000000b44cc700000000054000000000000000ff807d000000002d0000000b40000000790080000000003b5000000fc00000003e16ec0000000010400000078000000b4418040000000011640000030000000ff813ae00000000390000000b4000000790120e00000000389500000fc0000003e168840000000011e4000007800000b4418004000000001016400003000000ff813a0e00000000381000000b4000007901200e00000000540950000fc000003e16880400000000461e40000780000b4418000400000000250164000300000ff813a00e00000000098100000b4000079012000e00000000594095000fc00003e1688004000000007361e400078000b4418000040000000021d01640030000ff813a000e0000000023d8100b402d2d790120000e0000000073d4095fc1bf3f38168800040000000071b61e4781de1e041800000400000000231d0167a06c8e9e13a0000e00000000203d810866f051b05200000e00000000703d40948080405c3880000400000000701b61f24220404704000004000000002031d00340e640244ac0000e000000002003d81c898a80184180000e000000007003d4100e430000e1000004000000007001b620044140001ac000040000000020031c4803e520000580000e0000000020003cc40065a00003c3333e0000000070003d520000c0001b0666640000000070001b72000180003ccffff400000000200031e4000000005daffff200000000200003d80000000044e6666200000000700003c0000000004403333e00000000700001a0000000007300000e0000000020000346000000000e00000400000000200000990000000384800004000000007000018380000006e540000e000000007ccccf128000000b5480000e000000004666664c0000000901800004000000004fffff450000000514800004000000002fffff4480000001f9c0000e00000000266666d68000000a9780000e000000007ccccc030000000f0900000400000000700000c6000000051c0000040000000020000040000000031cc0000e0000000020000020000000007180000e0000000070000120000000065100000400000000700002900000000c4ac0000400000000200000d198000016d380000e00000000200000ff24000012c3c0000e00000000700007638e00000a4fc00004000000007cccc1027a033003638c000400000000466662136067c817acd8000e000000004ffffc884c831c1fa8bc000e000000002ffff591dba89469e33c000400000000266671017c88a0c91238c004000000007cccd8147cd3c9630c6d800e000000007000348cdf27451e742bc00e0000000020001a99f1321490301bc0040000000020003ecfb258a8a2180b8c040000000070003f8146443a008786d80e0000000070001c37ef6cf51f1902bc0e00000000200030da2d0af4c78081bc040000000020001169c035380fe680b8c40000000070000489e078600b42786d8e0000000070005c9ff0fedc000a902bce00000000200001a2d0b65e0000081bc400000000200116fc0030ff0c02680b84000000007000489e00782d1e002786ce000000007005c9ff00fc003f00a9029a0000000020001a2d00b4002d000081900000000020116fc00030000c002680a400000000500489e00078001e0002786200000000b05c9ff000fc003f000a902a00000001c001a2d000b4002d0000081c00000001c116fc000030000c000268080000000080489e000078001e000027880000000085c9ff0000fc003f0000a91c00000001c01a2d0000b4002d0000009c00000001d16fc0000030000c00002688000000008489e0000078001e0000020800000000dc9ff00000fc003f00000adc0000000101a2d00000b4002d000000b400000003e6f0000000000000000002a0000000038c8c00000060001800000028000000013fc6666666499992666666a400000000cc93ffffffcffff3ffffffb4000000000066666666199986666666180000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def U18 : Nat :=
  0xc0000000000000000000000000000001c6666666619999999998000000000003ffffffffeffffffffffcccc000000003fffffffffffffffffffffde000000001fffffffffffffffffff7fff000000000fffffffffffffffffffffff000000003ffffffffffffffffffdfffc000000003fe666666fd9999999b1fffc000000001fe00000070000000000dffc000000001ff000000300000000001ffe000000003ff000000000000000001ffe000000003fe00000000000000000067c000000001fe00000000000000000007c000000001f00000000000000000000fe000000003f80000000000000000000fe0000000077800000000000000000007c000000007f000000000000000000007c000000003c00000000000000000000fe000000001e00000000000000000000fe000000007e000000000000000000007c000000007f000000000000000000007c000000003f80000000000000000000fe000000003fc0000000000000000000fe000000007fc00000000000000000007c000000007f800000000000000000007c000000003f00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f000000000000000000007c000000003e00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f000000000000000000007c000000003e00000000000000000000fe000000003e00000000000000000000fe000000007f000000000000000000007c000000007f00000000000000000000fc000000003e00000000000000000000fe000000003e000000000000000000007e000000007f00000000000000000000fe000000007f00000000000000000000fe000000003e000000000000000000007c000000003c000000000000000000007c000000007800000000000000000000fe000000007c00000000000000000000fe000000007c000000000000000000007c000000007f000000000000000000007c000000003f00000000000000000000fe000000003e00000000000000000000fe000000007c000000000000000000007c0000000078000000000000000000007c000000003c00000000000000000000fe000000003c00000000000000000000fe0000000078000000000000000000007c0000000078000000000000000000007c000000003c00000000000000000000fe000000003c00000000000000000000fe0000000078000000000000000000007c000000007c000000000000000000007c000000007c00000000000000000000fe000000007f00000000000000000000fe000000003f000000000000000000007c000000003e000000000000000000007c000000007c00000000000000000000fe000000007800000000000000000000fe000000003c000000000000000000007c000000003c000000000000000000007c000000007800000000000000000000fe000000007800000000000000000000fe000000003c000000000000000000007c000000003c00000000000000000000fc000000007800000000000000000001fe000000007800000000000000000003fe000000003c00000000000000000003fc000000003c00000000000000000001fc000000007800000000000000000000fe0000000078000000000000000000007e000000003c0000000000000000000078000000003c000000000000000000003c000000007800000000000000000000fe00000000f800000000000000000001ee00000001fc00000000000000000001fc00000001fc00000000000000000000f800000000f800000000000000000007f800000000f800000000000000000007fc00000001f80000000000000000000ffc00000001ef00c0000030000c00000ff800000000ffc1e0000038000e000007f800000000ffe3f66666fd99bf666667fc00000001ffeffffffffffffffffffffc00000003fffffffffffffffffffffff000000003ffbffffffffffffffffffff800000001fffffffffffffffffffffffc00000000ccf7ffffffdffff7fffffffc000000000066666666199986666666380000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-! The word of double lap 0, written out in pieces. -/

def W0 : List Bool :=
  [R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R]

def W1 : List Bool :=
  [L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R,
   L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R]

def W2 : List Bool :=
  [L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L,
   R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, L, R, R,
   R, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R]

def W3 : List Bool :=
  [L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R,
   R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R,
   R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L,
   R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L,
   L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L]

def W4 : List Bool :=
  [L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L,
   R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L]

def W5 : List Bool :=
  [L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L,
   L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R,
   L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R,
   L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R,
   R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L,
   R, L, R, R, R, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L]

def W6 : List Bool :=
  [R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, R, R, R,
   L, L, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R,
   L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L,
   L, R, L, L, R, R, R, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L]

def W7 : List Bool :=
  [R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L,
   R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R,
   R, R, L, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L,
   R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, L, R, R, R, R, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L]

def W8 : List Bool :=
  [L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L,
   L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L,
   L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L]

def W9 : List Bool :=
  [L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R,
   L, L, L, L, R, L, L, R, R, R, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R,
   L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R,
   L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, L, R, R, R, R, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L]

def W10 : List Bool :=
  [R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L,
   L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L,
   L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L,
   R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R,
   L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R]

def W11 : List Bool :=
  [R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R,
   R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L]

def W12 : List Bool :=
  [R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R,
   L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R,
   L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R,
   L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, L, L, L, L, R, R, R, R, L, R,
   L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R,
   L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L]

def W13 : List Bool :=
  [L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, R, R, L, R, L,
   L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R,
   R, R, R, L, R, R, L, R, R, R, R, L, R, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L,
   R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, L, R, R, R, R, L, L, R]

def W14 : List Bool :=
  [L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R,
   L, R, R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L]

def W15 : List Bool :=
  [L, L, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R,
   R, R, R, L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L,
   R, L, R, R, R, R, L, R, L, L, R, R, L, R, L, L, R, R, R, R, L, L, R, L, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L,
   L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L]

def W16 : List Bool :=
  [L, L, R, L, R, R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R,
   L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R,
   L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R,
   L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R,
   L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, L, L, L, R, R, L,
   L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R,
   L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R,
   L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R,
   L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R,
   L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R]

def W17 : List Bool :=
  [L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R,
   L, R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R,
   L, R, L, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R,
   L, L, L, L, R, R, R, R, L, R, R, L, R, R, R, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R,
   R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, L, R, R, R, R, L, R, R, L, L, L, L, R, R, L, L,
   L, L, R, R, L, R, R, R, R, L, R, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, R, L,
   R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L,
   L, R, R, L, L, L, L, R, R, L, L, R, R, R, R, L, L, R, R, L, R, L, L, R, R, L, L, L, L, R, R, L,
   L, R, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L]

def W18 : List Bool :=
  [L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, L, L, L, R, R, R, R, L, R, L,
   L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L, R, L, R, R, L, L, L, L, R, R, L, L,
   L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, L, L, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R, R, L, L, L, L, R, L, R, R, R, R, L,
   R, L, R, R, L, L, L, L, R, R, L, L, L, L, R, R, L, R, R, R, R, L, R, L, L, L, L, R, L, R, R, R,
   R, L, L, L, L, R, L, R]

def LW : List Bool :=
  W0 ++ (W1 ++ (W2 ++ (W3 ++ (W4 ++ (W5 ++ (W6 ++ (W7 ++ (W8 ++ (W9 ++ (W10 ++ (W11 ++ (W12 ++ (W13 ++ (W14 ++ (W15 ++ (W16 ++ (W17 ++ (W18))))))))))))))))))

theorem hop0 : sim 2574 B0 5678 0 (isAt B1 10931 2) = true := by decide +kernel
theorem hop1 : sim 2574 B1 10931 2 (isAt B2 7718 2) = true := by decide +kernel
theorem hop2 : sim 2574 B2 7718 2 (isAt B3 5039 0) = true := by decide +kernel
theorem hop3 : sim 2574 B3 5039 0 (isAt B4 4952 2) = true := by decide +kernel
theorem hop4 : sim 2574 B4 4952 2 (isAt B5 7137 0) = true := by decide +kernel
theorem hop5 : sim 2574 B5 7137 0 (isAt B6 12386 0) = true := by decide +kernel
theorem hop6 : sim 2574 B6 12386 0 (isAt B7 13027 0) = true := by decide +kernel
theorem hop7 : sim 2574 B7 13027 0 (isAt B8 13154 0) = true := by decide +kernel
theorem hop8 : sim 2574 B8 13154 0 (isAt B9 10473 0) = true := by decide +kernel
theorem hop9 : sim 2573 B9 10473 0 (isAt B10 9196 1) = true := by decide +kernel
theorem LW_eq : LW = lapW 0 := by decide +kernel

theorem leg0 : simW W0 B10 9196 1 0 (isAtV C1 13030 1 U1) = true := by decide +kernel
theorem leg1 : simW W1 C1 13030 1 U1 (isAtV C2 13770 3 U2) = true := by decide +kernel
theorem leg2 : simW W2 C2 13770 3 U2 (isAtV C3 13734 3 U3) = true := by decide +kernel
theorem leg3 : simW W3 C3 13734 3 U3 (isAtV C4 11670 1 U4) = true := by decide +kernel
theorem leg4 : simW W4 C4 11670 1 U4 (isAtV C5 6550 1 U5) = true := by decide +kernel
theorem leg5 : simW W5 C5 6550 1 U5 (isAtV C6 2710 1 U6) = true := by decide +kernel
theorem leg6 : simW W6 C6 2710 1 U6 (isAtV C7 3000 1 U7) = true := by decide +kernel
theorem leg7 : simW W7 C7 3000 1 U7 (isAtV C8 3036 3 U8) = true := by decide +kernel
theorem leg8 : simW W8 C8 3036 3 U8 (isAtV C9 5612 1 U9) = true := by decide +kernel
theorem leg9 : simW W9 C9 5612 1 U9 (isAtV C10 9964 3 U10) = true := by decide +kernel
theorem leg10 : simW W10 C10 9964 3 U10 (isAtV C11 14306 1 U11) = true := by decide +kernel
theorem leg11 : simW W11 C11 14306 1 U11 (isAtV C12 14008 3 U12) = true := by decide +kernel
theorem leg12 : simW W12 C12 14008 3 U12 (isAtV C13 13716 1 U13) = true := by decide +kernel
theorem leg13 : simW W13 C13 13716 1 U13 (isAtV C14 9362 3 U14) = true := by decide +kernel
theorem leg14 : simW W14 C14 9362 3 U14 (isAtV C15 4242 3 U15) = true := by decide +kernel
theorem leg15 : simW W15 C15 4242 3 U15 (isAtV C16 2736 3 U16) = true := by decide +kernel
theorem leg16 : simW W16 C16 2736 3 U16 (isAtV C17 2522 1 U17) = true := by decide +kernel
theorem leg17 : simW W17 C17 2522 1 U17 (isAtV C18 4332 3 U18) = true := by decide +kernel
theorem leg18 : simW W18 C18 4332 3 U18 (isAtV E1 9200 1 Vis) = true := by decide +kernel

/-- double lap 0 follows the predicted word -/
theorem lap0 : Leg LW B10 9196 1 0 E1 9200 1 Vis :=
  (Leg.of_sim leg0).trans ((Leg.of_sim leg1).trans ((Leg.of_sim leg2).trans ((Leg.of_sim leg3).trans ((Leg.of_sim leg4).trans ((Leg.of_sim leg5).trans ((Leg.of_sim leg6).trans ((Leg.of_sim leg7).trans ((Leg.of_sim leg8).trans ((Leg.of_sim leg9).trans ((Leg.of_sim leg10).trans ((Leg.of_sim leg11).trans ((Leg.of_sim leg12).trans ((Leg.of_sim leg13).trans ((Leg.of_sim leg14).trans ((Leg.of_sim leg15).trans ((Leg.of_sim leg16).trans ((Leg.of_sim leg17).trans ((Leg.of_sim leg18)))))))))))))))))))

def chkRow (S0 S1 v : Nat) (i : Nat) : Bool :=
  (List.range 136).all fun j =>
    (bd S1 ((i : Int) - 68) ((j : Int) - 68) == bd S0 (fx ((i : Int) - 68)) (fy ((j : Int) - 68)))
      || orb v 40 ((i : Int) - 68) ((j : Int) - 68)

theorem rows0 : (List.range 17).all (fun i => chkRow B10 E1 Vis (0 + i)) = true := by decide +kernel
theorem rows1 : (List.range 17).all (fun i => chkRow B10 E1 Vis (17 + i)) = true := by decide +kernel
theorem rows2 : (List.range 17).all (fun i => chkRow B10 E1 Vis (34 + i)) = true := by decide +kernel
theorem rows3 : (List.range 17).all (fun i => chkRow B10 E1 Vis (51 + i)) = true := by decide +kernel
theorem rows4 : (List.range 17).all (fun i => chkRow B10 E1 Vis (68 + i)) = true := by decide +kernel
theorem rows5 : (List.range 17).all (fun i => chkRow B10 E1 Vis (85 + i)) = true := by decide +kernel
theorem rows6 : (List.range 17).all (fun i => chkRow B10 E1 Vis (102 + i)) = true := by decide +kernel
theorem rows7 : (List.range 17).all (fun i => chkRow B10 E1 Vis (119 + i)) = true := by decide +kernel

theorem chk_all : chkD B10 E1 Vis = true := by
  rw [chkD, List.all_eq_true]
  intro i hi
  have hi := List.mem_range.1 hi
  have key : ∀ k, (List.range 17).all (fun i => chkRow B10 E1 Vis (17 * k + i)) = true → 17 * k ≤ i → i < 17 * k + 17 →
      chkRow B10 E1 Vis i = true := by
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
  have h0 : Rel B0 5678 0 start :=
    ⟨fun a c => by rw [← pack_cells]; exact pack_spec cells (by decide +kernel) a c,
      by decide, by decide, by decide, by decide, by decide⟩
  have h1 := hop h0 hop0
  have h2 := hop h1 hop1
  have h3 := hop h2 hop2
  have h4 := hop h3 hop3
  have h5 := hop h4 hop4
  have h6 := hop h5 hop5
  have h7 := hop h6 hop6
  have h8 := hop h7 hop7
  have h9 := hop h8 hop8
  have h10 := hop h9 hop9
  simp only [← run_add] at h10
  have hS : Rel B10 9196 1 (Z 0) := h10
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

theorem lapW_head (m : Nat) : ∃ rest, lapW m = reps (4 + m) ++ (w0 ++ rest) := by
  refine ⟨(segs.tail).flatMap (segW m), ?_⟩
  rw [← List.append_assoc]; rfl

theorem tm_ge : ∀ m, m ≤ tm m
  | 0 => Nat.zero_le _
  | m + 1 => by
    have := tm_ge m
    obtain ⟨rest, h⟩ := lapW_head m
    have hl : (lapW m).length ≥ 32 * (4 + m) := by rw [h, List.length_append, reps_length]; omega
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
  have hlen : (lapW (N + P)).length = 32 * (4 + (N + P)) + (w0.length + rest.length) := by
    rw [hw, List.length_append, reps_length, List.length_append]
  have hw0 : 32 < w0.length := by decide +kernel
  have h1 := turn_lap (N + P) (32 * (4 + N) + 15) (by omega)
  have h2 := turn_lap (N + P) (32 * (4 + (N + P)) + 15) (by omega)
  have e1 : some (lapW (N + P))[32 * (4 + N) + 15]? = some V[15]? := by
    rw [hw, reps_get _ _ _ _ (by omega) (by decide)]
  have e2 : (lapW (N + P))[32 * (4 + (N + P)) + 15]? = w0[15]? := by
    rw [hw, List.getElem?_append_right (by rw [reps_length]; omega), reps_length,
      show 32 * (4 + (N + P)) + 15 - 32 * (4 + (N + P)) = 15 by omega,
      List.getElem?_append_left (by decide +kernel)]
  have h3 := h32 32 (tm (N + P) + (32 * (4 + N) + 15)) (by omega)
  rw [show tm (N + P) + (32 * (4 + N) + 15) + 32 * P = tm (N + P) + (32 * (4 + (N + P)) + 15) by omega,
    h1, h2] at h3
  have e1 := Option.some.inj e1
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at e1
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at e2
  rw [h3] at e2
  have : V[15]? = w0[15]? := e1.symm.trans e2
  exact absurd this (by decide +kernel)

/-- The highway is the case `P = 104`: the ant never settles into it. -/
theorem no_highway : ¬ ∃ N, ∀ t, N ≤ t → turn (t + 104) = turn t := never_periodic 104 (by decide)

theorem cells_count : cells.length = 97 ∧ cells.Nodup := by decide +kernel

end Langton

#print axioms Langton.never_periodic
#print axioms Langton.no_highway
#print axioms Langton.cells_count
