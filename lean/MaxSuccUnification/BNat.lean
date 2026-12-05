/-!
# Extended Natural Numbers `ℕ ∪ {⊥}` (`BNat`)

Elementary tropical-max arithmetic on `Option Nat`, where `none` represents `⊥ = -∞`
and `some n` represents `n ∈ ℕ`.
-/

namespace MaxSucc

abbrev BNat := Option Nat

namespace BNat

/-- Order on `ℕ ∪ {⊥}` with `⊥ ≤ x` for all `x`. -/
def le : BNat → BNat → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => a ≤ b

instance (x y : BNat) : Decidable (le x y) := by
  cases x <;> cases y <;> unfold le <;> infer_instance

@[simp] theorem le_none_left (x : BNat) : le none x := trivial
@[simp] theorem le_some_none (a : Nat) : ¬ le (some a) none := fun h => h
@[simp] theorem le_some_some (a b : Nat) : le (some a) (some b) ↔ a ≤ b := Iff.rfl

theorem le_refl (x : BNat) : le x x := by
  cases x <;> simp

theorem le_antisymm {x y : BNat} (h1 : le x y) (h2 : le y x) : x = y := by
  cases x <;> cases y <;> simp_all <;> omega

theorem le_trans {x y z : BNat} (h1 : le x y) (h2 : le y z) : le x z := by
  cases x <;> cases y <;> cases z <;> simp_all <;> omega

/-- Binary maximum on `ℕ ∪ {⊥}`, with `⊥` as identity. -/
def max : BNat → BNat → BNat
  | none, y => y
  | x, none => x
  | some a, some b => some (Max.max a b)

@[simp] theorem max_none_left (y : BNat) : max none y = y := rfl
@[simp] theorem max_none_right (x : BNat) : max x none = x := by cases x <;> rfl
@[simp] theorem max_some_some (a b : Nat) : max (some a) (some b) = some (Max.max a b) := rfl

theorem max_comm (x y : BNat) : max x y = max y x := by
  cases x <;> cases y <;> simp [Nat.max_comm]

theorem max_assoc (x y z : BNat) : max (max x y) z = max x (max y z) := by
  cases x <;> cases y <;> cases z <;> simp [Nat.max_assoc]

theorem max_idem (x : BNat) : max x x = x := by
  cases x <;> simp

theorem le_max_left (x y : BNat) : le x (max x y) := by
  cases x <;> cases y <;> simp [Nat.le_max_left]

theorem le_max_right (x y : BNat) : le y (max x y) := by
  cases x <;> cases y <;> simp [Nat.le_max_right]

theorem max_le {x y z : BNat} (hx : le x z) (hy : le y z) : le (max x y) z := by
  cases x <;> cases y <;> cases z <;> simp_all [Nat.max_le]

theorem max_mono {x1 x2 y1 y2 : BNat} (hx : le x1 x2) (hy : le y1 y2) :
    le (max x1 y1) (max x2 y2) :=
  max_le (le_trans hx (le_max_left _ _)) (le_trans hy (le_max_right _ _))

theorem max_eq_right_of_le {x y : BNat} (h : le x y) : max x y = y :=
  le_antisymm (max_le h (le_refl y)) (le_max_right x y)

theorem max_eq_left_of_le {x y : BNat} (h : le y x) : max x y = x :=
  le_antisymm (max_le (le_refl x) h) (le_max_left x y)

theorem max_eq_none_iff {x y : BNat} : max x y = none ↔ x = none ∧ y = none := by
  cases x <;> cases y <;> simp

/-- Tropical addition on `ℕ ∪ {⊥}`, with `⊥` absorbing. -/
def add : BNat → BNat → BNat
  | some a, some b => some (a + b)
  | _, _ => none

@[simp] theorem add_none_left (y : BNat) : add none y = none := rfl
@[simp] theorem add_none_right (x : BNat) : add x none = none := by cases x <;> rfl
@[simp] theorem add_some_some (a b : Nat) : add (some a) (some b) = some (a + b) := rfl

theorem add_comm (x y : BNat) : add x y = add y x := by
  cases x <;> cases y <;> simp [Nat.add_comm]

theorem add_assoc (x y z : BNat) : add (add x y) z = add x (add y z) := by
  cases x <;> cases y <;> cases z <;> simp [Nat.add_assoc]

@[simp] theorem add_zero_right (x : BNat) : add x (some 0) = x := by
  cases x <;> simp

@[simp] theorem add_zero_left (x : BNat) : add (some 0) x = x := by
  cases x <;> simp

theorem add_mono {x1 x2 y1 y2 : BNat} (hx : le x1 x2) (hy : le y1 y2) :
    le (add x1 y1) (add x2 y2) := by
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp_all <;> omega

theorem add_max_right (x y z : BNat) : add x (max y z) = max (add x y) (add x z) := by
  cases x <;> cases y <;> cases z <;> simp <;> omega

theorem add_max_left (x y z : BNat) : add (max x y) z = max (add x z) (add y z) := by
  rw [add_comm, add_max_right, add_comm z x, add_comm z y]

/-- Shift a `BNat` entry upward by `t : Nat`, keeping `⊥` absent. -/
def shift (x : BNat) (t : Nat) : BNat := add x (some t)

@[simp] theorem shift_none (t : Nat) : shift none t = none := rfl
@[simp] theorem shift_some (a t : Nat) : shift (some a) t = some (a + t) := rfl
@[simp] theorem shift_zero (x : BNat) : shift x 0 = x := add_zero_right x

theorem shift_add (x : BNat) (s t : Nat) : shift (shift x s) t = shift x (s + t) := by
  cases x <;> simp [shift, Nat.add_assoc]

theorem shift_max (x y : BNat) (t : Nat) : shift (max x y) t = max (shift x t) (shift y t) :=
  add_max_left x y (some t)

theorem shift_mono {x y : BNat} {s t : Nat} (hxy : le x y) (hst : s ≤ t) :
    le (shift x s) (shift y t) :=
  add_mono hxy (by simp [hst])

/-- Extract the underlying `Nat`, defaulting `⊥` to `0`. -/
def toNat : BNat → Nat
  | none => 0
  | some a => a

@[simp] theorem toNat_none : toNat none = 0 := rfl
@[simp] theorem toNat_some (a : Nat) : toNat (some a) = a := rfl

theorem toNat_max (x y : BNat) : toNat (max x y) = Max.max (toNat x) (toNat y) := by
  cases x <;> cases y <;> simp

/-- Maximum over a list of `BNat` values (empty list gives `⊥`). -/
def listMax : List BNat → BNat
  | [] => none
  | x :: xs => max x (listMax xs)

@[simp] theorem listMax_nil : listMax [] = none := rfl
@[simp] theorem listMax_cons (x : BNat) (xs : List BNat) :
    listMax (x :: xs) = max x (listMax xs) := rfl

theorem le_listMax {x : BNat} {l : List BNat} (hx : x ∈ l) : le x (listMax l) := by
  induction l with
  | nil => cases hx
  | cons a xs ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem listMax_le {l : List BNat} {y : BNat} (h : ∀ x ∈ l, le x y) : le (listMax l) y := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem listMax_append (l1 l2 : List BNat) :
    listMax (l1 ++ l2) = max (listMax l1) (listMax l2) := by
  induction l1 with
  | nil => simp
  | cons a xs ih => simp [ih, max_assoc]

theorem add_listMax (a : BNat) (l : List BNat) :
    add a (listMax l) = listMax (l.map (add a)) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [add_max_right, ih]

theorem listMax_add (l : List BNat) (a : BNat) :
    add (listMax l) a = listMax (l.map (fun x => add x a)) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [add_max_left, ih]

theorem shift_listMax (l : List BNat) (t : Nat) :
    shift (listMax l) t = listMax (l.map (fun x => shift x t)) :=
  listMax_add l (some t)

theorem listMax_map_max {α : Type} (l : List α) (f g : α → BNat) :
    listMax (l.map (fun x => max (f x) (g x))) =
      max (listMax (l.map f)) (listMax (l.map g)) := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, listMax_cons, ih]
    rw [max_assoc, ← max_assoc (g a), max_comm (g a) (listMax (xs.map f)),
        max_assoc, ← max_assoc]

theorem exists_eq_listMax_of_some {l : List BNat} {m : Nat} (h : listMax l = some m) :
    some m ∈ l := by
  induction l with
  | nil => simp at h
  | cons a xs ih =>
    simp only [listMax_cons] at h
    cases a with
    | none =>
      simp only [max_none_left] at h
      exact List.mem_cons_of_mem _ (ih h)
    | some k =>
      cases hxs : listMax xs with
      | none =>
        rw [hxs, max_none_right] at h
        cases h
        exact List.mem_cons_self
      | some r =>
        rw [hxs, max_some_some] at h
        injection h with hm
        by_cases hkr : k ≤ r
        · have hrm : r = m := by omega
          subst hrm
          exact List.mem_cons_of_mem _ (ih hxs)
        · have hkm : k = m := by omega
          subst hkm
          exact List.mem_cons_self

theorem listMax_eq_none_iff {l : List BNat} :
    listMax l = none ↔ ∀ x ∈ l, x = none := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp [max_eq_none_iff, ih]

/-- Maximum of `f : Fin n → BNat` over all indices. -/
def finMax {n : Nat} (f : Fin n → BNat) : BNat :=
  listMax ((List.finRange n).map f)

theorem le_finMax {n : Nat} (f : Fin n → BNat) (i : Fin n) : le (f i) (finMax f) :=
  le_listMax (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

theorem finMax_le {n : Nat} {f : Fin n → BNat} {y : BNat} (h : ∀ i, le (f i) y) :
    le (finMax f) y :=
  listMax_le fun x hx => by
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact h i

theorem finMax_congr {n : Nat} {f g : Fin n → BNat} (h : ∀ i, f i = g i) :
    finMax f = finMax g := by
  unfold finMax
  have hfg : f = g := funext h
  rw [hfg]

theorem finMax_mono {n : Nat} {f g : Fin n → BNat} (h : ∀ i, le (f i) (g i)) :
    le (finMax f) (finMax g) :=
  finMax_le fun i => le_trans (h i) (le_finMax g i)

theorem finMax_max {n : Nat} (f g : Fin n → BNat) :
    finMax (fun i => max (f i) (g i)) = max (finMax f) (finMax g) :=
  listMax_map_max (List.finRange n) f g

theorem add_finMax {n : Nat} (a : BNat) (f : Fin n → BNat) :
    add a (finMax f) = finMax (fun i => add a (f i)) := by
  unfold finMax
  rw [add_listMax, List.map_map]
  rfl

theorem finMax_add {n : Nat} (f : Fin n → BNat) (a : BNat) :
    add (finMax f) a = finMax (fun i => add (f i) a) := by
  unfold finMax
  rw [listMax_add, List.map_map]
  rfl

theorem shift_finMax {n : Nat} (f : Fin n → BNat) (t : Nat) :
    shift (finMax f) t = finMax (fun i => shift (f i) t) :=
  finMax_add f (some t)

theorem finMax_eq_none_iff {n : Nat} {f : Fin n → BNat} :
    finMax f = none ↔ ∀ i : Fin n, f i = none := by
  unfold finMax
  rw [listMax_eq_none_iff]
  constructor
  · intro h i
    exact h (f i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  · intro h x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact h i

theorem exists_eq_finMax_of_some {n : Nat} {f : Fin n → BNat} {m : Nat}
    (h : finMax f = some m) : ∃ i : Fin n, f i = some m := by
  unfold finMax at h
  have hmem := exists_eq_listMax_of_some h
  rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

theorem finMax_succ {n : Nat} (f : Fin (n + 1) → BNat) :
    finMax f = max (f 0) (finMax (fun i => f i.succ)) := by
  unfold finMax
  rw [List.finRange_succ, List.map_cons, listMax_cons, List.map_map]
  rfl

@[simp] theorem finMax_zero (f : Fin 0 → BNat) : finMax f = none := rfl

end BNat
end MaxSucc
