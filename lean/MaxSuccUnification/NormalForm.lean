import MaxSuccUnification.Defs
import MaxSuccUnification.BNat

/-!
# Semantic Normal Form (Lemma 2.1)

Proves Lemma 2.1 of `main.tex`: every term `t : Term (Fin m)` is uniquely determined
up to semantic equivalence `≡` by its all-zero constant `c = t.constVal` and its
variable offsets `t.offset : Fin m → BNat` satisfying `0 ≤ a_p ≤ c`, and pointwise
inequality `t ≤ u` holds iff the constants and all offsets compare entrywise.
-/

namespace MaxSucc

namespace Term

/-- Constant value `c = t(0, ..., 0)` of a term. -/
def constVal {m : Nat} (t : Term (Fin m)) : Nat :=
  t.eval (fun _ => 0)

/-- Offset `a_p ∈ ℕ ∪ {⊥}` of variable `p` in term `t`. -/
def offset {m : Nat} (p : Fin m) : Term (Fin m) → BNat
  | .zero => none
  | .var a => if a = p then some 0 else none
  | .succ t => BNat.shift (t.offset p) 1
  | .max t u => BNat.max (t.offset p) (u.offset p)

@[simp] theorem constVal_zero {m : Nat} : (Term.zero : Term (Fin m)).constVal = 0 := rfl
@[simp] theorem constVal_var {m : Nat} (a : Fin m) : (Term.var a).constVal = 0 := rfl
@[simp] theorem constVal_succ {m : Nat} (t : Term (Fin m)) :
    (Term.succ t).constVal = t.constVal + 1 := rfl
@[simp] theorem constVal_max {m : Nat} (t u : Term (Fin m)) :
    (Term.max t u).constVal = Max.max t.constVal u.constVal := rfl

@[simp] theorem offset_zero {m : Nat} (p : Fin m) : (Term.zero : Term (Fin m)).offset p = none := rfl
@[simp] theorem offset_var {m : Nat} (p a : Fin m) :
    (Term.var a).offset p = if a = p then some 0 else none := rfl
@[simp] theorem offset_succ {m : Nat} (p : Fin m) (t : Term (Fin m)) :
    (Term.succ t).offset p = BNat.shift (t.offset p) 1 := rfl
@[simp] theorem offset_max {m : Nat} (p : Fin m) (t u : Term (Fin m)) :
    (Term.max t u).offset p = BNat.max (t.offset p) (u.offset p) := rfl

@[simp] theorem offset_addK {m : Nat} (p : Fin m) (t : Term (Fin m)) (k : Nat) :
    (t.addK k).offset p = BNat.shift (t.offset p) k := by
  induction k with
  | zero => simp [addK]
  | succ k ih => simp [addK, ih, BNat.shift_add]

@[simp] theorem offset_const {m : Nat} (p : Fin m) (k : Nat) :
    (Term.const k : Term (Fin m)).offset p = none := by
  simp [const]

@[simp] theorem constVal_const {m : Nat} (k : Nat) :
    (Term.const k : Term (Fin m)).constVal = k := by
  simp [constVal, const]

/-- Every present offset `a_p` satisfies `0 ≤ a_p ≤ c`. -/
theorem offset_le_constVal {m : Nat} (t : Term (Fin m)) (p : Fin m) :
    BNat.le (t.offset p) (some t.constVal) := by
  induction t with
  | zero => simp
  | var a => by_cases h : a = p <;> simp [h]
  | succ t ih =>
    simpa [BNat.shift] using BNat.add_mono ih (BNat.le_refl (some 1))
  | max t u iht ihu =>
    exact BNat.max_le
      (BNat.le_trans iht (by simp; omega))
      (BNat.le_trans ihu (by simp; omega))

/-- Evaluation expressed directly from `(constVal, offset)` via `BNat.finMax`. -/
theorem eval_eq_normalForm {m : Nat} (t : Term (Fin m)) (v : Fin m → Nat) :
    some (t.eval v) =
      BNat.max (some t.constVal) (BNat.finMax (fun p => BNat.add (some (v p)) (t.offset p))) := by
  induction t with
  | zero =>
    have hnone : BNat.finMax (fun p : Fin m => BNat.add (some (v p)) (offset p Term.zero)) = none :=
      BNat.finMax_eq_none_iff.mpr fun _ => BNat.add_none_right _
    rw [hnone]
    simp
  | var a =>
    apply BNat.le_antisymm
    · have h1 : BNat.le (some (v a))
          (BNat.finMax (fun p => BNat.add (some (v p)) ((Term.var a).offset p))) := by
        have ha : BNat.add (some (v a)) ((Term.var a).offset a) = some (v a) := by simp
        rw [← ha]
        exact BNat.le_finMax (fun p => BNat.add (some (v p)) ((Term.var a).offset p)) a
      exact BNat.le_trans h1 (BNat.le_max_right _ _)
    · apply BNat.max_le
      · simp
      · apply BNat.finMax_le
        intro p
        by_cases h : a = p
        · subst h; simp
        · simp [h]
  | succ t ih =>
    have h1 : some ((Term.succ t).eval v) = BNat.shift (some (t.eval v)) 1 := rfl
    rw [h1, ih, BNat.shift_max, BNat.shift_finMax]
    congr 1
    apply BNat.finMax_congr
    intro p
    simp [BNat.shift, BNat.add_assoc]
  | max t u iht ihu =>
    have h1 : some ((Term.max t u).eval v) = BNat.max (some (t.eval v)) (some (u.eval v)) := rfl
    rw [h1, iht, ihu]
    have hfin :
        BNat.finMax (fun p => BNat.add (some (v p)) (BNat.max (t.offset p) (u.offset p))) =
        BNat.max (BNat.finMax (fun p => BNat.add (some (v p)) (t.offset p)))
                 (BNat.finMax (fun p => BNat.add (some (v p)) (u.offset p))) := by
      rw [← BNat.finMax_max]
      apply BNat.finMax_congr
      intro p
      exact BNat.add_max_right _ _ _
    simp only [constVal_max, offset_max, hfin]
    have hc : some (Max.max t.constVal u.constVal) = BNat.max (some t.constVal) (some u.constVal) := rfl
    rw [hc]
    have h4 : ∀ a b c d : BNat, BNat.max (BNat.max a b) (BNat.max c d) =
        BNat.max (BNat.max a c) (BNat.max b d) := fun a b c d => by
      rw [BNat.max_assoc a b (BNat.max c d), ← BNat.max_assoc b c d,
          BNat.max_comm b c, BNat.max_assoc c b d, ← BNat.max_assoc a c (BNat.max b d)]
    exact h4 _ _ _ _

/-- Reconstruct a term `c ∨ ⋁_{p : a_p ≠ ⊥} (p + a_p)` from normal-form data `(c, a)`. -/
def ofNormalFormAux {m : Nat} (a : Fin m → BNat) : List (Fin m) → Term (Fin m) → Term (Fin m)
  | [], acc => acc
  | p :: ps, acc =>
    match a p with
    | none => ofNormalFormAux a ps acc
    | some k => ofNormalFormAux a ps (Term.max acc ((Term.var p).addK k))

def ofNormalForm {m : Nat} (c : Nat) (a : Fin m → BNat) : Term (Fin m) :=
  ofNormalFormAux a (List.finRange m) (Term.const c)

private theorem constVal_ofNormalFormAux {m : Nat} (a : Fin m → BNat) (l : List (Fin m))
    (acc : Term (Fin m)) :
    (ofNormalFormAux a l acc).constVal =
      Max.max acc.constVal (BNat.toNat (BNat.listMax (l.map a))) := by
  induction l generalizing acc with
  | nil => simp [ofNormalFormAux]
  | cons p ps ih =>
    simp only [ofNormalFormAux, List.map_cons, BNat.listMax_cons]
    cases hap : a p with
    | none =>
      simp only [BNat.max_none_left]
      exact ih acc
    | some k =>
      rw [ih]
      simp [constVal, BNat.toNat_max, Nat.max_assoc]

theorem constVal_ofNormalForm {m : Nat} (c : Nat) (a : Fin m → BNat)
    (h : ∀ p, BNat.le (a p) (some c)) :
    (ofNormalForm c a).constVal = c := by
  unfold ofNormalForm
  rw [constVal_ofNormalFormAux, constVal_const]
  have hle : BNat.le (BNat.listMax ((List.finRange m).map a)) (some c) :=
    BNat.finMax_le h
  cases hm : BNat.listMax ((List.finRange m).map a) with
  | none => simp
  | some k =>
    rw [hm] at hle
    simp only [BNat.le_some_some] at hle
    simp [Nat.max_eq_left hle]

private theorem offset_ofNormalFormAux {m : Nat} (a : Fin m → BNat) (l : List (Fin m))
    (acc : Term (Fin m)) (q : Fin m) :
    (ofNormalFormAux a l acc).offset q =
      BNat.max (acc.offset q) (if q ∈ l then a q else none) := by
  induction l generalizing acc with
  | nil => simp [ofNormalFormAux]
  | cons p ps ih =>
    simp only [ofNormalFormAux, List.mem_cons]
    cases hap : a p with
    | none =>
      rw [ih]
      by_cases hqp : q = p
      · subst hqp
        by_cases hmem : q ∈ ps <;> simp [hmem, hap]
      · simp [hqp]
    | some k =>
      rw [ih]
      simp only [offset_max, offset_addK, offset_var]
      by_cases hqp : q = p
      · subst hqp
        have h1 : BNat.shift (if q = q then some 0 else none) k = some k := by simp
        rw [h1]
        by_cases hmem : q ∈ ps
        · simp [hmem, hap, BNat.max_assoc, BNat.max_idem]
        · simp [hmem, hap]
      · have hne : p ≠ q := Ne.symm hqp
        simp [hne, hqp]

theorem offset_ofNormalForm {m : Nat} (c : Nat) (a : Fin m → BNat) (q : Fin m) :
    (ofNormalForm c a).offset q = a q := by
  unfold ofNormalForm
  rw [offset_ofNormalFormAux]
  simp [List.mem_finRange]

/-- Lemma 2.1 (Normal Form comparison): `t ≤ u` pointwise iff constants and all offsets compare. -/
theorem le_iff_normalForm {m : Nat} (t u : Term (Fin m)) :
    t.Le u ↔ t.constVal ≤ u.constVal ∧ ∀ p : Fin m, BNat.le (t.offset p) (u.offset p) := by
  constructor
  · intro hle
    refine ⟨hle (fun _ => 0), fun p => ?_⟩
    cases htp : t.offset p with
    | none => simp
    | some a =>
      let M := u.constVal + 1
      let v : Fin m → Nat := fun q => if q = p then M else 0
      have htv : t.eval v ≤ u.eval v := hle v
      have htl : M + a ≤ t.eval v := by
        have h1 := eval_eq_normalForm t v
        have h2 : BNat.le (some (M + a)) (some (t.eval v)) := by
          rw [h1]
          have h3 : BNat.add (some (v p)) (t.offset p) = some (M + a) := by
            simp [v, htp]
          rw [← h3]
          exact BNat.le_trans (BNat.le_finMax (fun q => BNat.add (some (v q)) (t.offset q)) p)
            (BNat.le_max_right _ _)
        exact h2
      have hu_eq := eval_eq_normalForm u v
      have hult : M + a ≤ u.eval v := Nat.le_trans htl htv
      -- The value `u.eval v` must come from variable `p` because `M + a > u.constVal`.
      have hlt_c : u.constVal < u.eval v := by omega
      have hfin : some (u.eval v) = BNat.finMax (fun q => BNat.add (some (v q)) (u.offset q)) := by
        cases hfm : BNat.finMax (fun q => BNat.add (some (v q)) (u.offset q)) with
        | none =>
          rw [hfm, BNat.max_none_right] at hu_eq
          injection hu_eq with heq
          omega
        | some r =>
          rw [hfm, BNat.max_some_some] at hu_eq
          injection hu_eq with heq
          have : r = u.eval v := by omega
          rw [this]
      rcases BNat.exists_eq_finMax_of_some hfin.symm with ⟨q, hq⟩
      by_cases hqp : q = p
      · rw [hqp] at hq
        cases hup : u.offset p with
        | none => simp [hup] at hq
        | some b =>
          have hvp : v p = M := by simp [v]
          rw [hvp, hup, BNat.add_some_some] at hq
          injection hq with hMb
          simp only [BNat.le_some_some]
          omega
      · have hle_uc : BNat.le (BNat.add (some (v q)) (u.offset q)) (some u.constVal) := by
          simp only [v, hqp, ↓reduceIte, BNat.add_zero_left]
          exact offset_le_constVal u q
        rw [hq] at hle_uc
        simp only [BNat.le_some_some] at hle_uc
        omega
  · rintro ⟨hc, ho⟩ v
    have ht := eval_eq_normalForm t v
    have hu := eval_eq_normalForm u v
    have hle : BNat.le (some (t.eval v)) (some (u.eval v)) := by
      rw [ht, hu]
      exact BNat.max_mono (by simp [hc]) (BNat.finMax_mono fun p => BNat.add_mono (BNat.le_refl _) (ho p))
    exact hle

/-- Lemma 2.1 (Uniqueness): `t ≡ u` iff they have identical constants and offsets. -/
theorem equiv_iff_normalForm {m : Nat} (t u : Term (Fin m)) :
    t.Equiv u ↔ t.constVal = u.constVal ∧ ∀ p : Fin m, t.offset p = u.offset p := by
  rw [equiv_iff_le, le_iff_normalForm, le_iff_normalForm]
  constructor
  · rintro ⟨⟨hc1, ho1⟩, ⟨hc2, ho2⟩⟩
    exact ⟨Nat.le_antisymm hc1 hc2, fun p => BNat.le_antisymm (ho1 p) (ho2 p)⟩
  · rintro ⟨hc, ho⟩
    exact ⟨⟨Nat.le_of_eq hc, fun p => by rw [ho p]; exact BNat.le_refl _⟩,
           ⟨Nat.le_of_eq hc.symm, fun p => by rw [ho p]; exact BNat.le_refl _⟩⟩

/-- Lemma 2.1 (Existence): every term is semantically equivalent to its normal form. -/
theorem equiv_ofNormalForm {m : Nat} (t : Term (Fin m)) :
    t.Equiv (ofNormalForm t.constVal (fun p => t.offset p)) := by
  rw [equiv_iff_normalForm]
  exact ⟨(constVal_ofNormalForm t.constVal (fun p => t.offset p) (offset_le_constVal t)).symm,
         fun p => (offset_ofNormalForm t.constVal (fun q => t.offset q) p).symm⟩

/-- Normal-form data of a substituted term `t[σ]`. -/
theorem constVal_subst {r m : Nat} (t : Term (Fin r)) (σ : Fin r → Term (Fin m)) :
    some (t.subst σ).constVal =
      BNat.max (some t.constVal)
        (BNat.finMax (fun i : Fin r => BNat.add (some (σ i).constVal) (t.offset i))) := by
  unfold constVal
  rw [eval_subst]
  exact eval_eq_normalForm t (fun i => (σ i).eval (fun _ => 0))

theorem offset_subst {r m : Nat} (t : Term (Fin r)) (σ : Fin r → Term (Fin m)) (p : Fin m) :
    (t.subst σ).offset p =
      BNat.finMax (fun i : Fin r => BNat.add ((σ i).offset p) (t.offset i)) := by
  induction t with
  | zero =>
    symm
    exact BNat.finMax_eq_none_iff.mpr fun _ => BNat.add_none_right _
  | var a =>
    apply BNat.le_antisymm
    · have ha : BNat.add ((σ a).offset p) ((Term.var a).offset a) = (σ a).offset p := by simp
      rw [subst, ← ha]
      exact BNat.le_finMax (fun i => BNat.add ((σ i).offset p) ((Term.var a).offset i)) a
    · apply BNat.finMax_le
      intro i
      by_cases h : a = i
      · subst h; simp [subst, BNat.le_refl]
      · simp [h]
  | succ t ih =>
    simp only [subst, offset_succ, ih, BNat.shift_finMax]
    apply BNat.finMax_congr
    intro i
    simp [BNat.shift, BNat.add_assoc]
  | max t u iht ihu =>
    simp only [subst, offset_max, iht, ihu]
    rw [← BNat.finMax_max]
    apply BNat.finMax_congr
    intro i
    exact (BNat.add_max_right _ _ _).symm

end Term
end MaxSucc
