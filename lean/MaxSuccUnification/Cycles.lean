import MaxSuccUnification.Defs
import MaxSuccUnification.BNat
import MaxSuccUnification.NormalForm
import MaxSuccUnification.GapCompression
import MaxSuccUnification.UpperBound

/-!
# Exact Cycle Minimality (Theorem 4.1) and One-Variable Exactness (Proposition 6.1)

Formalizes:
- **Proposition 6.1 (`proposition_6_1_upper`, `proposition_6_1_lower`, `proposition_6_1_exact`)**:
  `M_1(K) = K + 1`: every finite system on `r ≤ 1` variables with all-zero bound `K` has a
  complete family of size `≤ K + 1`, and the solvable system `{ x ≤ K }` has minimum complete-family
  size exactly `K + 1`.
- **Theorem 4.1 (`theorem_4_1_cycle_minimum`, `theorem_4_1_cycle_upper`,
  `theorem_4_1_cycle_lower`, `theorem_4_1_three_cycle_count`)**: For all `n ≥ 1` (paper states
  `n ≥ 2`) and `K ≥ 0`, the directed cycle `C_{n,K} = { x_{i+1} ≤ x_i + K }` has minimum
  complete-family size `|D|` where `D = V ∩ {0, ..., (n-1)K}^n`, and for `n = 3`,
  `2 * |D| = (2K + 1)(5K^2 + 5K + 2)`.
-/

namespace MaxSucc

/-! ### Elementary modular-arithmetic helpers -/

private theorem mod_add_left (a b n : Nat) : (a % n + b) % n = (a + b) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_add_right (a b n : Nat) : (a + b % n) % n = (a + b) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-! ### Proposition 6.1: `M_1(K) = K + 1` -/

/-- One-variable bounded system `{ x ≤ K }`. -/
def oneVarBound (K : Nat) : System 1 :=
  [leEq (Term.var 0) (Term.const K)]

theorem solvable_oneVarBound (K : Nat) : Solvable (oneVarBound K) := by
  refine ⟨fun _ => 0, fun eq heq => ?_⟩
  simp only [oneVarBound, List.mem_singleton] at heq
  subst heq
  simp [leEq]

theorem allZeroBound_oneVarBound (K : Nat) : AllZeroBound (oneVarBound K) K := by
  intro eq heq
  simp only [oneVarBound, List.mem_singleton] at heq
  subst heq
  simp [leEq]

/-- Every unifier of `{ x ≤ K }` has no parameters, hence is ground. -/
theorem oneVarBound_unifier_const_eq {K : Nat} {σ : Unifier 1}
    (hσ : IsUnifier (oneVarBound K) σ) (p : Fin σ.params) :
    offsetCol σ p 0 = none := by
  have heq := hσ (leEq (Term.var 0) (Term.const K)) List.mem_cons_self
  have ho := ((Term.equiv_iff_normalForm _ _).mp heq).2 p
  simp only [leEq, Term.subst, Term.offset_max] at ho
  have hconst_subst : (Term.const K : Term (Fin 1)).subst σ.assign = Term.const K := by
    have hadd : ∀ (k : Nat), ((Term.zero : Term (Fin 1)).addK k).subst σ.assign = Term.const k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [Term.addK, Term.subst, Term.const, ih]
    exact hadd K
  rw [hconst_subst, Term.offset_const, BNat.max_none_right] at ho
  exact ho

/-- **Proposition 6.1 (Upper Bound)**: Every finite system `P` on `r ≤ 1` variables with
all-zero bound `K` admits a complete family of size at most `K + 1`. -/
theorem proposition_6_1_upper (K : Nat) {r : Nat} (hr : r ≤ 1) (P : System r)
    (hK : AllZeroBound P K) :
    IsCompleteFamily P (completeFamily P K) ∧
    (completeFamily P K).length ≤ K + 1 := by
  have h := theorem_3_1_upper_bound (r := r) (n := 1) hr hK
  simpa using h

/-- **Proposition 6.1 (Lower Bound)**: Every complete family for `{ x ≤ K }` has size at least `K + 1`. -/
theorem proposition_6_1_lower (K : Nat) (F : List (Unifier 1))
    (hF : IsCompleteFamily (oneVarBound K) F) :
    K + 1 ≤ F.length := by
  have h := nodup_length_le_of_image (List.range (K + 1)) F (fun σ => constCol σ 0)
    List.nodup_range (fun a ha => by
      have haK : a ≤ K := Nat.lt_succ_iff.mp (List.mem_range.mp ha)
      let v : Fin 1 → Nat := fun _ => a
      have hv : IsSolution (oneVarBound K) v := by
        intro eq heq
        simp only [oneVarBound, List.mem_singleton] at heq
        subst heq
        simp only [leEq, Term.eval_max, Term.eval_var, Term.eval_const, v]
        omega
      rcases hF.2 (groundUnifier v) (isUnifier_groundUnifier hv) with ⟨σ, hσF, hcov⟩
      have hσ : IsUnifier (oneVarBound K) σ := hF.1 σ hσF
      rcases hcov with ⟨δ, hδ⟩
      have hc := ((Term.equiv_iff_normalForm _ _).mp (hδ 0)).1
      have hsub := Term.constVal_subst (σ.assign 0) δ
      have hnone : BNat.finMax (fun p : Fin σ.params =>
          BNat.add (some (δ p).constVal) ((σ.assign 0).offset p)) = none := by
        apply BNat.finMax_eq_none_iff.mpr
        intro p
        have hp := oneVarBound_unifier_const_eq hσ p
        unfold offsetCol at hp
        rw [hp, BNat.add_none_right]
      rw [hnone, BNat.max_none_right] at hsub
      injection hsub with hcv
      have hEq : constCol σ 0 = a := by
        unfold constCol
        rw [← hcv, hc]
        exact Term.constVal_const a
      exact ⟨σ, hσF, hEq⟩)
  simpa [List.length_range] using h

/-- **Proposition 6.1 (Exact Attainment)**: `{ x ≤ K }` is solvable with all-zero bound `K`,
and its minimum complete family has size exactly `K + 1` (together with `proposition_6_1_upper`,
establishing `M_1(K) = K + 1`). -/
theorem proposition_6_1_exact (K : Nat) :
    Solvable (oneVarBound K) ∧
    AllZeroBound (oneVarBound K) K ∧
    IsMinimumCompleteFamily (oneVarBound K) (minimumFamilyWithBound (oneVarBound K) K) ∧
    (minimumFamilyWithBound (oneVarBound K) K).length = K + 1 := by
  have hK := allZeroBound_oneVarBound K
  have hmin := isMinimumCompleteFamily_minimumFamilyWithBound hK
  have hlo := proposition_6_1_lower K _ hmin.1
  have hhi : (minimumFamilyWithBound (oneVarBound K) K).length ≤ K + 1 := by
    simpa using length_minimumFamilyWithBound_le (oneVarBound K) (K := K)
  exact ⟨solvable_oneVarBound K, hK, hmin, Nat.le_antisymm hhi hlo⟩

/-! ### Theorem 4.1: Directed Cycles `C_{n,K}` -/

/-- Next index around the `n`-cycle (`(i + 1) mod n`). -/
def cycleNext {n : Nat} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Previous index around the `n`-cycle (`(i + n - 1) mod n`). -/
def cyclePrev {n : Nat} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩

/-- Iterating `cyclePrev` `k` times from `i0`. -/
def cyclePrevIter {n : Nat} (hn : 0 < n) (i0 : Fin n) : Nat → Fin n
  | 0 => i0
  | k + 1 => cyclePrev hn (cyclePrevIter hn i0 k)

theorem cycleNext_cyclePrev {n : Nat} (hn : 0 < n) (i : Fin n) :
    cycleNext hn (cyclePrev hn i) = i := by
  apply Fin.ext
  simp only [cycleNext, cyclePrev]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (i.val + n - 1) % n = i.val - 1 := by
      have : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

/-- The directed cycle system `C_{n,K} = { x_{i+1} ≤ x_i + K : 1 ≤ i ≤ n }`. -/
def cycleSystem (n K : Nat) (hn : 0 < n) : System n :=
  (List.finRange n).map fun i => leEq (Term.var (cycleNext hn i)) ((Term.var i).addK K)

/-- Numerical solution set `V` of `C_{n,K}`. -/
def InCycleV {n : Nat} (K : Nat) (hn : 0 < n) (v : Fin n → Nat) : Prop :=
  ∀ i : Fin n, v (cycleNext hn i) ≤ v i + K

instance {n : Nat} (K : Nat) (hn : 0 < n) (v : Fin n → Nat) : Decidable (InCycleV K hn v) := by
  unfold InCycleV
  infer_instance

/-- Boxed solution set `D = V ∩ {0, ..., (n - 1) * K}^n`. -/
def InCycleD {n : Nat} (K : Nat) (hn : 0 < n) (v : Fin n → Nat) : Prop :=
  InCycleV K hn v ∧ ∀ i : Fin n, v i ≤ (n - 1) * K

instance {n : Nat} (K : Nat) (hn : 0 < n) (v : Fin n → Nat) : Decidable (InCycleD K hn v) := by
  unfold InCycleD
  infer_instance

/-- Duplicate-free enumeration of the boxed cycle solutions `D`. -/
def cycleBox (n K : Nat) (hn : 0 < n) : List (Fin n → Nat) :=
  (enumNatVectors n ((n - 1) * K)).filter fun d => decide (InCycleD K hn d)

theorem nodup_cycleBox (n K : Nat) (hn : 0 < n) : (cycleBox n K hn).Nodup :=
  nodup_filter_of_nodup _ (nodup_enumNatVectors n ((n - 1) * K))

theorem mem_cycleBox {n K : Nat} {hn : 0 < n} {d : Fin n → Nat} :
    d ∈ cycleBox n K hn ↔ InCycleD K hn d := by
  unfold cycleBox
  rw [List.mem_filter, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro hd
    exact ⟨mem_enumNatVectors d hd.2, hd⟩

theorem isSolution_cycleSystem_iff {n K : Nat} (hn : 0 < n) (v : Fin n → Nat) :
    IsSolution (cycleSystem n K hn) v ↔ InCycleV K hn v := by
  constructor
  · intro hv i
    have heq := hv _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    simp only [leEq, Term.eval_max, Term.eval_var, Term.eval_addK] at heq
    omega
  · intro hv eq heq
    rcases List.mem_map.mp heq with ⟨i, _, rfl⟩
    simp only [leEq, Term.eval_max, Term.eval_var, Term.eval_addK]
    have := hv i
    omega

/-- In a cycle unifier, every parameter column satisfies `w_{i+1} ≤ w_i + K` in `BNat`. -/
theorem offsetCol_cycle_le {n K : Nat} {hn : 0 < n} {σ : Unifier n}
    (hσ : IsUnifier (cycleSystem n K hn) σ) (p : Fin σ.params) (i : Fin n) :
    BNat.le (offsetCol σ p (cycleNext hn i)) (BNat.shift (offsetCol σ p i) K) := by
  have heq := hσ _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  have ho := ((Term.equiv_iff_normalForm _ _).mp heq).2 p
  have hadd : ∀ (k : Nat), ((Term.var i : Term (Fin n)).addK k).subst σ.assign =
      (σ.assign i).addK k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [Term.addK, Term.subst, ih]
  simp only [leEq, Term.subst, hadd, Term.offset_max, Term.offset_addK] at ho
  change BNat.max (offsetCol σ p (cycleNext hn i)) (BNat.shift (offsetCol σ p i) K) =
    BNat.shift (offsetCol σ p i) K at ho
  rw [← ho]
  exact BNat.le_max_left _ _

/-- Stepping `s` times forward around the `n`-cycle. -/
def cycleStep {n : Nat} (hn : 0 < n) (i : Fin n) (s : Nat) : Fin n :=
  ⟨(i.val + s) % n, Nat.mod_lt _ hn⟩

theorem cycleStep_zero {n : Nat} (hn : 0 < n) (i : Fin n) : cycleStep hn i 0 = i := by
  apply Fin.ext
  simp [cycleStep, Nat.mod_eq_of_lt i.isLt]

theorem cycleStep_succ {n : Nat} (hn : 0 < n) (i : Fin n) (s : Nat) :
    cycleStep hn i (s + 1) = cycleNext hn (cycleStep hn i s) := by
  apply Fin.ext
  simp only [cycleStep, cycleNext]
  rw [mod_add_left, Nat.add_assoc]

/-- Stepping backward from any present coordinate proves full support on the cycle. -/
theorem cycle_full_support {n K : Nat} {hn : 0 < n} {σ : Unifier n}
    (hσ : IsUnifier (cycleSystem n K hn) σ) (p : Fin σ.params)
    (hne : ∃ i0 : Fin n, (offsetCol σ p i0).isSome) :
    ∃ u : Fin n → Nat, (∀ i, offsetCol σ p i = some (u i)) ∧ InCycleV K hn u := by
  have hback : ∀ j : Fin n, (offsetCol σ p (cycleNext hn j)).isSome → (offsetCol σ p j).isSome := by
    intro j hj
    have hle := offsetCol_cycle_le hσ p j
    cases h1 : offsetCol σ p (cycleNext hn j) with
    | none => simp [h1] at hj
    | some a =>
      cases h2 : offsetCol σ p j with
      | none => rw [h1, h2, BNat.shift_none] at hle; exact False.elim hle
      | some _ => rfl
  have hall_some : ∀ i : Fin n, (offsetCol σ p i).isSome := by
    rcases hne with ⟨i0, hi0⟩
    have hprev_some : ∀ k : Nat, (offsetCol σ p (cyclePrevIter hn i0 k)).isSome := by
      intro k
      induction k with
      | zero => exact hi0
      | succ k ih =>
        apply hback
        simp only [cyclePrevIter, cycleNext_cyclePrev]
        exact ih
    have hmod : ∀ k : Nat, ((cyclePrevIter hn i0 k).val + k) % n = i0.val := by
      intro k
      induction k with
      | zero => simp [cyclePrevIter, Nat.mod_eq_of_lt i0.isLt]
      | succ k ih =>
        have hstep : (cycleNext hn (cyclePrevIter hn i0 (k + 1))).val = (cyclePrevIter hn i0 k).val := by
          simp only [cyclePrevIter, cycleNext_cyclePrev]
        have hnext : ((cyclePrevIter hn i0 (k + 1)).val + 1) % n = (cyclePrevIter hn i0 k).val := hstep
        have h1 : ((cyclePrevIter hn i0 (k + 1)).val + (k + 1)) % n =
            (((cyclePrevIter hn i0 (k + 1)).val + 1) % n + k) % n := by
          rw [mod_add_left]
          congr 1; omega
        rw [h1, hnext, ih]
    have hreach : ∀ i : Fin n, ∃ k : Nat, cyclePrevIter hn i0 k = i := by
      intro i
      let k := (i0.val + n - i.val) % n
      refine ⟨k, Fin.ext ?_⟩
      have hm := hmod k
      have hk_lt : k < n := Nat.mod_lt _ hn
      have hi_lt := i.isLt
      have hi0_lt := i0.isLt
      have hp_lt := (cyclePrevIter hn i0 k).isLt
      have hki : (i.val + k) % n = i0.val := by
        have hk_mod : (i.val + k) % n = (i.val + (i0.val + n - i.val)) % n := mod_add_right _ _ _
        rw [hk_mod]
        have : i.val + (i0.val + n - i.val) = i0.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi0_lt]
      have hsame : ((cyclePrevIter hn i0 k).val + k) % n = (i.val + k) % n := by rw [hm, hki]
      have hmod_sub : ∀ a : Nat, a < n → ¬ a + k < n → (a + k) % n = a + k - n := by
        intro a ha hge
        have h1 : (a + k) % n = ((a + k - n) + n) % n := by congr 1; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      by_cases h1 : (cyclePrevIter hn i0 k).val + k < n <;> by_cases h2 : i.val + k < n
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hsame; omega
      · rw [Nat.mod_eq_of_lt h1, hmod_sub i.val hi_lt h2] at hsame; omega
      · rw [hmod_sub _ hp_lt h1, Nat.mod_eq_of_lt h2] at hsame; omega
      · rw [hmod_sub _ hp_lt h1, hmod_sub i.val hi_lt h2] at hsame; omega
    intro i
    rcases hreach i with ⟨k, rfl⟩
    exact hprev_some k
  let u : Fin n → Nat := fun i => BNat.toNat (offsetCol σ p i)
  have hu_eq : ∀ i, offsetCol σ p i = some (u i) := by
    intro i
    have his := hall_some i
    cases h : offsetCol σ p i with
    | none => simp [h] at his
    | some x => simp [u, h]
  refine ⟨u, hu_eq, fun i => ?_⟩
  have hle := offsetCol_cycle_le hσ p i
  rw [hu_eq (cycleNext hn i), hu_eq i, BNat.shift_some, BNat.le_some_some] at hle
  exact hle

/-- Entrywise minimum of a nonempty `Fin n → Nat` vector. -/
def minEntry {n : Nat} (hn : 0 < n) (v : Fin n → Nat) : Nat :=
  (List.finRange n).foldr (fun i acc => Min.min (v i) acc) (v ⟨0, hn⟩)

theorem minEntry_le {n : Nat} (hn : 0 < n) (v : Fin n → Nat) (i : Fin n) :
    minEntry hn v ≤ v i := by
  unfold minEntry
  have hmem : i ∈ List.finRange n := List.mem_finRange i
  generalize List.finRange n = l at hmem ⊢
  induction l with
  | nil => cases hmem
  | cons a xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | hx
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih hx)

theorem exists_eq_minEntry {n : Nat} (hn : 0 < n) (v : Fin n → Nat) :
    ∃ i : Fin n, v i = minEntry hn v := by
  have hne : (List.finRange n) ≠ [] := by
    intro hemp
    have hm : (⟨0, hn⟩ : Fin n) ∈ List.finRange n := List.mem_finRange _
    rw [hemp] at hm; cases hm
  rcases exists_min_of_list (List.finRange n) v hne with ⟨i0, _, hmin⟩
  refine ⟨i0, Nat.le_antisymm ?_ (minEntry_le hn v i0)⟩
  unfold minEntry
  have hall : ∀ j ∈ List.finRange n, v i0 ≤ v j := fun j _ => hmin j (List.mem_finRange j)
  have h0 : v i0 ≤ v ⟨0, hn⟩ := hmin ⟨0, hn⟩ (List.mem_finRange _)
  generalize List.finRange n = l at hall ⊢
  induction l with
  | nil => exact h0
  | cons a xs ih =>
    simp only [List.foldr_cons]
    have ha := hall a List.mem_cons_self
    have hxs := ih fun j hj => hall j (List.mem_cons_of_mem _ hj)
    omega

/-- Normalize `v ∈ V` by subtracting its minimum entry. -/
def cycleNorm {n : Nat} (hn : 0 < n) (v : Fin n → Nat) : Fin n → Nat :=
  fun i => v i - minEntry hn v

theorem cycleNorm_inCycleD {n K : Nat} {hn : 0 < n} {v : Fin n → Nat} (hv : InCycleV K hn v) :
    InCycleD K hn (cycleNorm hn v) := by
  have hV : InCycleV K hn (cycleNorm hn v) := by
    intro i
    have h1 := hv i
    have h2 := minEntry_le hn v i
    have h3 := minEntry_le hn v (cycleNext hn i)
    unfold cycleNorm
    omega
  refine ⟨hV, fun i => ?_⟩
  rcases exists_eq_minEntry hn v with ⟨j, hj⟩
  have hzero : cycleNorm hn v j = 0 := by unfold cycleNorm; omega
  have hstep_le : ∀ s : Nat, cycleNorm hn v (cycleStep hn j s) ≤ s * K := by
    intro s
    induction s with
    | zero => rw [cycleStep_zero, hzero]; simp
    | succ s ih =>
      rw [cycleStep_succ]
      have h1 := hV (cycleStep hn j s)
      have h2 : (s + 1) * K = s * K + K := Nat.succ_mul s K
      omega
  let s := (i.val + n - j.val) % n
  have hs_lt : s < n := Nat.mod_lt _ hn
  have hs_eq : cycleStep hn j s = i := by
    apply Fin.ext
    simp only [cycleStep]
    have hjlt := j.isLt
    have hilt := i.isLt
    have h1 : (j.val + s) % n = (j.val + (i.val + n - j.val)) % n := mod_add_right _ _ _
    rw [h1]
    have h2 : j.val + (i.val + n - j.val) = i.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
  rw [← hs_eq]
  have hbound : s * K ≤ (n - 1) * K := Nat.mul_le_mul_right K (by omega)
  exact Nat.le_trans (hstep_le s) hbound

theorem inCycleD_max {n K : Nat} {hn : 0 < n} {u v : Fin n → Nat}
    (hu : InCycleD K hn u) (hv : InCycleD K hn v) :
    InCycleD K hn (fun i => Max.max (u i) (v i)) := by
  constructor
  · intro i; dsimp only
    have h1 := hu.1 i; have h2 := hv.1 i; omega
  · intro i; dsimp only
    have h1 := hu.2 i; have h2 := hv.2 i; omega

theorem inCycleD_min {n K : Nat} {hn : 0 < n} {u v : Fin n → Nat}
    (hu : InCycleD K hn u) (hv : InCycleD K hn v) :
    InCycleD K hn (fun i => Min.min (u i) (v i)) := by
  constructor
  · intro i; dsimp only
    have h1 := hu.1 i; have h2 := hv.1 i; omega
  · intro i; dsimp only
    have h1 := hu.2 i; have h2 := hv.2 i; omega

/-- Allowed column set `A_d = { a ∈ D : min_i a_i = 0, a ≤ d }`. -/
def cycleColsBelow {n : Nat} (K : Nat) (hn : 0 < n) (d : Fin n → Nat) : List (Fin n → Nat) :=
  (cycleBox n K hn).filter fun a =>
    (List.finRange n).any (fun i => decide (a i = 0)) &&
    (List.finRange n).all (fun i => decide (a i ≤ d i))

theorem mem_cycleColsBelow {n K : Nat} {hn : 0 < n} {d a : Fin n → Nat} :
    a ∈ cycleColsBelow K hn d ↔ InCycleD K hn a ∧ (∃ i : Fin n, a i = 0) ∧ (∀ i : Fin n, a i ≤ d i) := by
  unfold cycleColsBelow
  rw [List.mem_filter, Bool.and_eq_true, mem_cycleBox, List.any_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨ha, ⟨i, _, hi⟩, hle⟩
    exact ⟨ha, ⟨i, decide_eq_true_eq.mp hi⟩, fun j => decide_eq_true_eq.mp (hle j (List.mem_finRange j))⟩
  · rintro ⟨ha, ⟨i, hi⟩, hle⟩
    exact ⟨ha, ⟨i, List.mem_finRange i, decide_eq_true_eq.mpr hi⟩,
      fun j _ => decide_eq_true_eq.mpr (hle j)⟩

/-- Cycle template unifier `σ_d` with parameter columns `A_d`. -/
def cycleTemplate {n : Nat} (K : Nat) (hn : 0 < n) (d : Fin n → Nat) : Unifier n where
  params := (cycleColsBelow K hn d).length
  assign := fun i => Term.ofNormalForm (d i) (fun j => some ((cycleColsBelow K hn d).get j i))

theorem constCol_cycleTemplate {n : Nat} (K : Nat) (hn : 0 < n) (d : Fin n → Nat) :
    constCol (cycleTemplate K hn d) = d := by
  funext i
  unfold constCol cycleTemplate
  dsimp only
  apply Term.constVal_ofNormalForm
  intro j
  have hj := mem_cycleColsBelow.mp (List.get_mem _ j)
  exact hj.2.2 i

theorem offsetCol_cycleTemplate {n : Nat} (K : Nat) (hn : 0 < n) (d : Fin n → Nat)
    (j : Fin (cycleTemplate K hn d).params) :
    offsetCol (cycleTemplate K hn d) j = fun i => some ((cycleColsBelow K hn d).get j i) := by
  funext i
  unfold offsetCol cycleTemplate
  dsimp only
  exact Term.offset_ofNormalForm _ _ j

theorem isUnifier_cycleTemplate {n K : Nat} {hn : 0 < n} {d : Fin n → Nat} (hd : InCycleD K hn d) :
    IsUnifier (cycleSystem n K hn) (cycleTemplate K hn d) := by
  rw [isUnifier_iff_solvesQ, constCol_cycleTemplate]
  refine ⟨(isSolution_iff_solvesQ _ _).mp ((isSolution_cycleSystem_iff hn d).mpr hd.1), fun j => ?_⟩
  rw [offsetCol_cycleTemplate]
  have hj := mem_cycleColsBelow.mp (List.get_mem _ j)
  intro eq heq
  rcases List.mem_map.mp heq with ⟨peq, hpeq, rfl⟩
  rcases List.mem_map.mp hpeq with ⟨i, _, rfl⟩
  rw [evalTrop_liftSide_consBot, evalTrop_liftSide_consBot]
  let a := (cycleColsBelow K hn d).get j
  have ha_le : a (cycleNext hn i) ≤ a i + K := hj.1.1 i
  have h1 : BNat.finMax (fun k : Fin n => BNat.add (some (a k))
      ((leEq (Term.var (cycleNext hn i)) ((Term.var i).addK K)).1.offset k)) =
      BNat.max (some (a (cycleNext hn i))) (some (a i + K)) := by
    apply BNat.le_antisymm
    · apply BNat.finMax_le
      intro k
      simp only [leEq, Term.offset_max, Term.offset_var, Term.offset_addK]
      by_cases hkn : cycleNext hn i = k <;> by_cases hki : i = k
      · have h1 : (if cycleNext hn i = k then (some 0 : BNat) else none) = some 0 := by simp [hkn]
        have h2 : (if i = k then (some 0 : BNat) else none) = some 0 := by simp [hki]
        rw [h1, h2, ← hki]
        simp only [BNat.shift_some, BNat.max_some_some, BNat.add_some_some, BNat.le_some_some]
        omega
      · rw [← hkn]
        have hne_ik : ¬ (i = cycleNext hn i) := fun h => hki (h.trans hkn)
        simp only [↓reduceIte, hne_ik, BNat.shift_none, BNat.max_none_right,
          BNat.add_some_some, BNat.max_some_some, BNat.le_some_some]
        omega
      · rw [← hki]
        have hne_ni : ¬ (cycleNext hn i = i) := fun h => hkn (h.trans hki)
        simp only [↓reduceIte, hne_ni, BNat.shift_some, BNat.max_none_left,
          BNat.add_some_some, BNat.max_some_some, BNat.le_some_some]
        omega
      · simp [hkn, hki]
    · apply BNat.max_le
      · have hle : BNat.le (some (a (cycleNext hn i)))
            (BNat.add (some (a (cycleNext hn i)))
              ((leEq (Term.var (cycleNext hn i)) ((Term.var i).addK K)).1.offset (cycleNext hn i))) := by
          simp only [leEq, Term.offset_max, Term.offset_var, Term.offset_addK, ↓reduceIte]
          exact BNat.le_trans (by simp) (BNat.add_mono (BNat.le_refl _) (BNat.le_max_left _ _))
        exact BNat.le_trans hle (BNat.le_finMax (fun k => BNat.add (some (a k))
          ((leEq (Term.var (cycleNext hn i)) ((Term.var i).addK K)).1.offset k)) (cycleNext hn i))
      · have hle : BNat.le (some (a i + K))
            (BNat.add (some (a i))
              ((leEq (Term.var (cycleNext hn i)) ((Term.var i).addK K)).1.offset i)) := by
          simp only [leEq, Term.offset_max, Term.offset_var, Term.offset_addK, ↓reduceIte, BNat.shift_some]
          exact BNat.le_trans (by simp) (BNat.add_mono (BNat.le_refl _) (BNat.le_max_right _ _))
        exact BNat.le_trans hle (BNat.le_finMax (fun k => BNat.add (some (a k))
          ((leEq (Term.var (cycleNext hn i)) ((Term.var i).addK K)).1.offset k)) i)
  have h2 : BNat.finMax (fun k : Fin n => BNat.add (some (a k))
      ((leEq (Term.var (cycleNext hn i)) ((Term.var i).addK K)).2.offset k)) =
      some (a i + K) := by
    apply BNat.le_antisymm
    · apply BNat.finMax_le
      intro k
      simp only [leEq, Term.offset_addK, Term.offset_var]
      by_cases hki : i = k
      · rw [← hki]; simp
      · simp [hki]
    · have hterm : BNat.add (some (a i))
          ((leEq (Term.var (cycleNext hn i)) ((Term.var i).addK K)).2.offset i) = some (a i + K) := by
        simp [leEq]
      rw [← hterm]
      exact BNat.le_finMax (fun k => BNat.add (some (a k))
        ((leEq (Term.var (cycleNext hn i)) ((Term.var i).addK K)).2.offset k)) i
  rw [h1, h2, BNat.max_some_some]
  congr 1
  omega

/-- The minimal complete family of `|D|` templates for `C_{n,K}`. -/
def cycleFamily (n K : Nat) (hn : 0 < n) : List (Unifier n) :=
  (cycleBox n K hn).map (cycleTemplate K hn)

theorem length_cycleFamily (n K : Nat) (hn : 0 < n) :
    (cycleFamily n K hn).length = (cycleBox n K hn).length := by
  unfold cycleFamily
  exact List.length_map _

/-- **Theorem 4.1 (Upper Bound)**: `cycleFamily n K hn` is a complete family of size `|D|`. -/
theorem theorem_4_1_cycle_upper (n K : Nat) (hn : 0 < n) :
    IsCompleteFamily (cycleSystem n K hn) (cycleFamily n K hn) ∧
    (cycleFamily n K hn).length = (cycleBox n K hn).length := by
  refine ⟨⟨?_, ?_⟩, length_cycleFamily n K hn⟩
  · intro σ hσ
    rcases List.mem_map.mp hσ with ⟨d, hd, rfl⟩
    exact isUnifier_cycleTemplate (mem_cycleBox.mp hd)
  · intro τ hτ
    have hc_V : InCycleV K hn (constCol τ) :=
      (isSolution_cycleSystem_iff hn (constCol τ)).mp
        ((isSolution_iff_solvesQ _ _).mpr ((isUnifier_iff_solvesQ _ _).mp hτ).1)
    let normOfParam : Fin τ.params → Fin n → Nat := fun p =>
      if hne : ∃ i0 : Fin n, (offsetCol τ p i0).isSome then
        cycleNorm hn (Classical.choose (cycle_full_support hτ p hne))
      else
        cycleNorm hn (constCol τ)
    have hnorm_inD : ∀ p, InCycleD K hn (normOfParam p) := by
      intro p
      dsimp only [normOfParam]
      split
      · rename_i hne
        exact cycleNorm_inCycleD (Classical.choose_spec (cycle_full_support hτ p hne)).2
      · exact cycleNorm_inCycleD hc_V
    have hnorm_le_c : ∀ p i, normOfParam p i ≤ constCol τ i := by
      intro p i
      dsimp only [normOfParam]
      split
      · rename_i hne
        have hspec := Classical.choose_spec (cycle_full_support hτ p hne)
        have hle := Term.offset_le_constVal (τ.assign i) p
        change BNat.le (offsetCol τ p i) (some (constCol τ i)) at hle
        rw [hspec.1 i, BNat.le_some_some] at hle
        unfold cycleNorm
        omega
      · unfold cycleNorm; omega
    let d : Fin n → Nat := fun i =>
      (List.finRange τ.params).foldr (fun p acc => Max.max (normOfParam p i) acc) (cycleNorm hn (constCol τ) i)
    have hd_inD : InCycleD K hn d := by
      have hfold : ∀ (l : List (Fin τ.params)),
          InCycleD K hn (fun i => l.foldr (fun p acc => Max.max (normOfParam p i) acc)
            (cycleNorm hn (constCol τ) i)) := by
        intro l
        induction l with
        | nil => exact cycleNorm_inCycleD hc_V
        | cons p ps ih => exact inCycleD_max (hnorm_inD p) ih
      exact hfold (List.finRange τ.params)
    have hbarc_le_d : ∀ i, cycleNorm hn (constCol τ) i ≤ d i := by
      intro i
      unfold d
      generalize List.finRange τ.params = l
      induction l with
      | nil => exact Nat.le_refl _
      | cons p ps ih => simp only [List.foldr_cons]; omega
    have hnormp_le_d : ∀ p i, normOfParam p i ≤ d i := by
      intro p i
      unfold d
      have hmem : p ∈ List.finRange τ.params := List.mem_finRange p
      generalize List.finRange τ.params = l at hmem ⊢
      induction l with
      | nil => cases hmem
      | cons q qs ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hmem with rfl | hm
        · omega
        · have := ih hm; omega
    have hd_le_c : ∀ i, d i ≤ constCol τ i := by
      intro i
      unfold d
      generalize List.finRange τ.params = l
      induction l with
      | nil => simp only [List.foldr_nil, cycleNorm]; omega
      | cons p ps ih =>
        simp only [List.foldr_cons]
        have := hnorm_le_c p i; omega
    refine ⟨cycleTemplate K hn d, List.mem_map.mpr ⟨d, mem_cycleBox.mpr hd_inD, rfl⟩, ?_⟩
    let Ad := cycleColsBelow K hn d
    let colOf (j : Fin Ad.length) : Fin n → BNat := fun i => some (Ad.get j i)
    have hLc_some : ∀ j : Fin Ad.length,
        ∃ lc : Nat, resShift (colOf j) (fun i => some (constCol τ i)) = some lc := by
      intro j
      have hj := mem_cycleColsBelow.mp (List.get_mem _ j)
      have hfit : ∀ i, BNat.le (BNat.shift (colOf j i) 0) (some (constCol τ i)) := by
        intro i
        simp only [colOf, BNat.shift_some, BNat.le_some_some]
        have := hj.2.2 i; have := hd_le_c i; omega
      rcases exists_resShift_ge ⟨⟨0, hn⟩, rfl⟩ hfit with ⟨lc, hlc, _⟩
      exact ⟨lc, hlc⟩
    let δ : Fin (cycleTemplate K hn d).params → Term (Fin τ.params) := fun j =>
      let lc := BNat.toNat (resShift (colOf j) (fun i => some (constCol τ i)))
      Term.ofNormalForm lc (fun p => resShift (colOf j) (offsetCol τ p))
    have hδ_const : ∀ j : Fin Ad.length,
        some (δ j).constVal = resShift (colOf j) (fun i => some (constCol τ i)) := by
      intro j
      rcases hLc_some j with ⟨lc, hlc⟩
      have hmono : ∀ p, BNat.le (resShift (colOf j) (offsetCol τ p)) (some lc) := by
        intro p; rw [← hlc]
        exact resShift_mono (fun i => Term.offset_le_constVal (τ.assign i) p)
      have hcv : (δ j).constVal = lc := by
        dsimp only [δ]; rw [hlc, BNat.toNat_some]
        exact Term.constVal_ofNormalForm lc _ hmono
      rw [hcv, hlc]
    have hδ_offset : ∀ j : Fin Ad.length, ∀ p : Fin τ.params,
        (δ j).offset p = resShift (colOf j) (offsetCol τ p) := fun j p =>
      Term.offset_ofNormalForm _ _ p
    refine ⟨δ, fun i => ?_⟩
    rw [Term.equiv_iff_normalForm]
    have hct : ((cycleTemplate K hn d).assign i).constVal = d i :=
      congrFun (constCol_cycleTemplate K hn d) i
    have hot : ∀ j, ((cycleTemplate K hn d).assign i).offset j = colOf j i := fun j =>
      congrFun (offsetCol_cycleTemplate K hn d j) i
    constructor
    · have heq_some : some (((cycleTemplate K hn d).assign i).subst δ).constVal = some (constCol τ i) := by
        rw [Term.constVal_subst, hct]
        apply BNat.le_antisymm
        · apply BNat.max_le
          · simp [hd_le_c i]
          · apply BNat.finMax_le
            intro j
            rw [hδ_const j, hot j]
            cases hrc : resShift (colOf j) (fun k => some (constCol τ k)) with
            | none => simp
            | some lc => rw [BNat.add_comm]; exact resShift_some_le hrc i
        · have hbarc_mem : cycleNorm hn (constCol τ) ∈ Ad := by
            apply mem_cycleColsBelow.mpr
            refine ⟨cycleNorm_inCycleD hc_V, ?_, hbarc_le_d⟩
            rcases exists_eq_minEntry hn (constCol τ) with ⟨i0, hi0⟩
            exact ⟨i0, by unfold cycleNorm; omega⟩
          rcases List.get_of_mem hbarc_mem with ⟨j, hj⟩
          let j' : Fin (cycleTemplate K hn d).params := j
          have hfit : ∀ k, BNat.le (BNat.shift (colOf j' k) (minEntry hn (constCol τ))) (some (constCol τ k)) := by
            intro k
            have hj' : Ad.get j' = cycleNorm hn (constCol τ) := hj
            simp only [colOf, hj', cycleNorm, BNat.shift_some, BNat.le_some_some]
            have := minEntry_le hn (constCol τ) k; omega
          rcases exists_resShift_ge ⟨⟨0, hn⟩, rfl⟩ hfit with ⟨lc, hlc, hle_m⟩
          have hterm : BNat.le (some (constCol τ i))
              (BNat.add (some (δ j').constVal) (((cycleTemplate K hn d).assign i).offset j')) := by
            rw [hδ_const j', hot j', hlc, BNat.add_comm]
            have hj' : Ad.get j' = cycleNorm hn (constCol τ) := hj
            simp only [colOf, hj', cycleNorm, BNat.add_some_some, BNat.le_some_some]
            have := minEntry_le hn (constCol τ) i; omega
          exact BNat.le_trans hterm
            (BNat.le_trans
              (BNat.le_finMax (fun j0 => BNat.add (some (δ j0).constVal)
                (((cycleTemplate K hn d).assign i).offset j0)) j')
              (BNat.le_max_right _ _))
      injection heq_some
    · intro p
      rw [Term.offset_subst]
      apply BNat.le_antisymm
      · apply BNat.finMax_le
        intro j
        rw [hδ_offset j p, hot j]
        cases hrp : resShift (colOf j) (offsetCol τ p) with
        | none => simp
        | some lp => rw [BNat.add_comm]; exact resShift_some_le hrp i
      · change BNat.le (offsetCol τ p i) _
        by_cases hne : ∃ i0 : Fin n, (offsetCol τ p i0).isSome
        · let u := Classical.choose (cycle_full_support hτ p hne)
          have hu_eq : ∀ k, offsetCol τ p k = some (u k) :=
            (Classical.choose_spec (cycle_full_support hτ p hne)).1
          have hu_V : InCycleV K hn u :=
            (Classical.choose_spec (cycle_full_support hτ p hne)).2
          have hbar_eq : normOfParam p = cycleNorm hn u := by
            simp [normOfParam, hne, u]
          have hbar_mem : cycleNorm hn u ∈ Ad := by
            apply mem_cycleColsBelow.mpr
            refine ⟨cycleNorm_inCycleD hu_V, ?_, fun k => by rw [← hbar_eq]; exact hnormp_le_d p k⟩
            rcases exists_eq_minEntry hn u with ⟨i0, hi0⟩
            exact ⟨i0, by unfold cycleNorm; omega⟩
          rcases List.get_of_mem hbar_mem with ⟨j, hj⟩
          let j' : Fin (cycleTemplate K hn d).params := j
          have hfit : ∀ k, BNat.le (BNat.shift (colOf j' k) (minEntry hn u)) (offsetCol τ p k) := by
            intro k
            have hj' : Ad.get j' = cycleNorm hn u := hj
            rw [hu_eq k]
            simp only [colOf, hj', cycleNorm, BNat.shift_some, BNat.le_some_some]
            have := minEntry_le hn u k; omega
          rcases exists_resShift_ge ⟨⟨0, hn⟩, rfl⟩ hfit with ⟨lp, hlp, hle_m⟩
          have hterm : BNat.le (offsetCol τ p i)
              (BNat.add ((δ j').offset p) (((cycleTemplate K hn d).assign i).offset j')) := by
            rw [hδ_offset j' p, hot j', hlp, BNat.add_comm, hu_eq i]
            have hj' : Ad.get j' = cycleNorm hn u := hj
            simp only [colOf, hj', cycleNorm, BNat.add_some_some, BNat.le_some_some]
            have := minEntry_le hn u i; omega
          exact BNat.le_trans hterm
            (BNat.le_finMax (fun j0 => BNat.add ((δ j0).offset p)
              (((cycleTemplate K hn d).assign i).offset j0)) j')
        · cases hpi : offsetCol τ p i with
          | none => simp
          | some x => exact absurd ⟨i, by simp [hpi]⟩ hne

/-- Capped rotation `a^(k)_i = min(((i + n - k) mod n) * K, d_i)`. -/
def cappedRotation {n : Nat} (K : Nat) (d : Fin n → Nat) (k : Fin n) : Fin n → Nat :=
  fun i => Min.min (((i.val + n - k.val) % n) * K) (d i)

theorem cappedRotation_in_cycleColsBelow {n K : Nat} {hn : 0 < n} {d : Fin n → Nat}
    (hd : InCycleD K hn d) (k : Fin n) :
    cappedRotation K d k ∈ cycleColsBelow K hn d := by
  apply mem_cycleColsBelow.mpr
  have hrot_inD : InCycleD K hn (fun i => ((i.val + n - k.val) % n) * K) := by
    constructor
    · intro i
      have hi := i.isLt; have hk := k.isLt
      simp only [cycleNext]
      have hmod_next : ((i.val + 1) % n + n - k.val) % n = ((i.val + n - k.val) % n + 1) % n := by
        by_cases hwrap : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hwrap]
          have h1 : i.val + 1 + n - k.val = (i.val + n - k.val) + 1 := by omega
          rw [h1, mod_add_left]
        · have hi_end : i.val + 1 = n := by omega
          rw [hi_end, Nat.mod_self]
          have h1 : (0 + n - k.val) % n = (i.val + n - k.val + 1) % n := by
            have : i.val + n - k.val + 1 = (0 + n - k.val) + n := by omega
            rw [this, Nat.add_mod_right]
          rw [h1, mod_add_left]
      rw [hmod_next]
      let m := (i.val + n - k.val) % n
      have hm_lt : m < n := Nat.mod_lt _ hn
      change ((m + 1) % n) * K ≤ m * K + K
      by_cases hm_wrap : m + 1 < n
      · rw [Nat.mod_eq_of_lt hm_wrap, Nat.succ_mul]
        exact Nat.le_refl _
      · have hm_end : m + 1 = n := by omega
        rw [hm_end, Nat.mod_self]
        simp
    · intro i
      have hlt : (i.val + n - k.val) % n < n := Nat.mod_lt _ hn
      exact Nat.mul_le_mul_right K (by omega)
  refine ⟨inCycleD_min hrot_inD hd, ⟨k, ?_⟩, fun i => Nat.min_le_right _ _⟩
  unfold cappedRotation
  have hk := k.isLt
  have : k.val + n - k.val = n := by omega
  rw [this, Nat.mod_self]
  simp

theorem cappedRotation_recovers {n K : Nat} {hn : 0 < n} {d : Fin n → Nat}
    (hd : InCycleD K hn d) (j : Fin n) :
    cappedRotation K d (cycleNext hn j) j = d j := by
  unfold cappedRotation
  simp only [cycleNext]
  have hj := j.isLt
  have hval : (j.val + n - (j.val + 1) % n) % n = n - 1 := by
    by_cases hwrap : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hwrap]
      have : j.val + n - (j.val + 1) = n - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · have hj_end : j.val + 1 = n := by omega
      rw [hj_end, Nat.mod_self]
      have : j.val + n - 0 = (n - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hval]
  have hdj := hd.2 j
  omega

/-- Zero-shift lemma: any unifier of `C_{n,K}` covering `σ_d` must have constant column exactly `d`. -/
theorem cycle_covering_forces_anchor {n K : Nat} {hn : 0 < n} {d : Fin n → Nat}
    (hd : InCycleD K hn d) {ρ : Unifier n} (hρ : IsUnifier (cycleSystem n K hn) ρ)
    (hcov : Covers ρ (cycleTemplate K hn d)) :
    constCol ρ = d := by
  have hle_d : ∀ i, constCol ρ i ≤ d i := by
    intro i
    have := constCol_le_of_covers hcov i
    rw [constCol_cycleTemplate] at this
    exact this
  rcases hcov with ⟨δ, hδ⟩
  have hd_le : ∀ j : Fin n, d j ≤ constCol ρ j := by
    intro j
    let k := cycleNext hn j
    let a := cappedRotation K d k
    have ha_mem : a ∈ cycleColsBelow K hn d := cappedRotation_in_cycleColsBelow hd k
    rcases List.get_of_mem ha_mem with ⟨q, hq⟩
    let q' : Fin (cycleTemplate K hn d).params := q
    have hq_off : ∀ i, ((ρ.assign i).subst δ).offset q' = some (a i) := by
      intro i
      have h1 := ((Term.equiv_iff_normalForm _ _).mp (hδ i)).2 q'
      have h2 := congrFun (offsetCol_cycleTemplate K hn d q') i
      unfold offsetCol at h2
      have hq' : (cycleColsBelow K hn d).get q' = a := hq
      rw [h1, h2, hq']
    have hqj := hq_off j
    rw [Term.offset_subst] at hqj
    rcases BNat.exists_eq_finMax_of_some hqj with ⟨s, hs⟩
    cases hδs : (δ s).offset q' with
    | none => rw [hδs, BNat.add_none_left] at hs; cases hs
    | some t =>
      cases hρsj : (ρ.assign j).offset s with
      | none => rw [hρsj, BNat.add_none_right] at hs; cases hs
      | some usj =>
        rw [hδs, hρsj, BNat.add_some_some] at hs
        injection hs with hsum_j
        rcases cycle_full_support hρ s ⟨j, by simp [offsetCol, hρsj]⟩ with ⟨u, hu_eq, _⟩
        have hqk := hq_off k
        rw [Term.offset_subst] at hqk
        have hle_k : BNat.le (BNat.add ((δ s).offset q') ((ρ.assign k).offset s)) (some (a k)) := by
          rw [← hqk]
          exact BNat.le_finMax (fun s0 => BNat.add ((δ s0).offset q') ((ρ.assign k).offset s0)) s
        have hak : a k = 0 := by
          dsimp only [a, cappedRotation]
          have hk := k.isLt
          have : k.val + n - k.val = n := by omega
          rw [this, Nat.mod_self]
          simp
        have huk : (ρ.assign k).offset s = some (u k) := hu_eq k
        rw [hδs, huk, hak, BNat.add_some_some, BNat.le_some_some] at hle_k
        have ht0 : t = 0 := by omega
        have husj_le : usj ≤ constCol ρ j := by
          have := Term.offset_le_constVal (ρ.assign j) s
          rw [hρsj] at this
          exact this
        have haj : a j = d j := cappedRotation_recovers hd j
        omega
  funext i
  exact Nat.le_antisymm (hle_d i) (hd_le i)

/-- **Theorem 4.1 (Lower Bound)**: Every complete family for `C_{n,K}` has size at least `|D|`. -/
theorem theorem_4_1_cycle_lower (n K : Nat) (hn : 0 < n) (F : List (Unifier n))
    (hF : IsCompleteFamily (cycleSystem n K hn) F) :
    (cycleBox n K hn).length ≤ F.length := by
  apply nodup_length_le_of_image (cycleBox n K hn) F constCol (nodup_cycleBox n K hn)
  intro d hd
  have hd_inD : InCycleD K hn d := mem_cycleBox.mp hd
  rcases hF.2 (cycleTemplate K hn d) (isUnifier_cycleTemplate hd_inD) with ⟨ρ, hρF, hcov⟩
  exact ⟨ρ, hρF, cycle_covering_forces_anchor hd_inD (hF.1 ρ hρF) hcov⟩

/-- **Theorem 4.1 (Exact Cycle Minimality)**: `cycleFamily n K hn` is a minimum complete family
for `C_{n,K}`, with exact cardinality `|D|` (for all `n ≥ 1`, `K ≥ 0`). -/
theorem theorem_4_1_cycle_minimum (n K : Nat) (hn : 0 < n) :
    IsMinimumCompleteFamily (cycleSystem n K hn) (cycleFamily n K hn) ∧
    (cycleFamily n K hn).length = (cycleBox n K hn).length := by
  have ⟨hcomp, hlen⟩ := theorem_4_1_cycle_upper n K hn
  refine ⟨⟨hcomp, fun G hG => ?_⟩, hlen⟩
  rw [hlen]
  exact theorem_4_1_cycle_lower n K hn G hG

/-! ### Exact closed-form count for `n = 3`: `2 * |D| = (2K + 1)(5K^2 + 5K + 2)` -/

private theorem sum_range_tri (K : Nat) :
    2 * ((List.range K).map (fun x => K - x)).foldr (· + ·) 0 = K * (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hstep : (List.range (K + 1)).map (fun x => K + 1 - x) =
        (K + 1) :: (List.range K).map (fun x => K - x) := by
      have hr : List.range (K + 1) = 0 :: (List.range K).map (· + 1) := List.range_succ_eq_map
      rw [hr, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      simp
    rw [hstep, List.foldr_cons]
    have hmul : (K + 1) * (K + 1 + 1) = K * (K + 1) + 2 * (K + 1) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
      omega
    omega

private theorem count_viol_2d (K : Nat) :
    2 * (((List.range (2 * K + 1)).flatMap fun x =>
      (List.range (2 * K + 1)).filter (fun y => decide (x + K < y))).length) = K * (K + 1) := by
  let f : Nat → Nat := fun x => ((List.range (2 * K + 1)).filter (fun y => decide (x + K < y))).length
  have hinner : ∀ x : Nat, x < 2 * K + 1 → f x = if x < K then K - x else 0 := by
    intro x hx
    dsimp only [f]
    have hgen : ∀ m : Nat, ((List.range m).filter (fun y => decide (x + K < y))).length =
        m - (x + K + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.filter_append, List.length_append, ihm]
        simp only [List.filter_cons, List.filter_nil]
        by_cases hm : x + K < m
        · simp [hm]; omega
        · simp [hm]; omega
    rw [hgen (2 * K + 1)]
    by_cases hxk : x < K <;> simp [hxk] <;> omega
  have hflat : ∀ (l : List Nat) (g : Nat → List Nat),
      (l.flatMap g).length = (l.map (fun x => (g x).length)).foldr (· + ·) 0 := by
    intro l g
    induction l with
    | nil => simp
    | cons a xs ih => simp [List.flatMap_cons, ih]
  rw [hflat]
  change 2 * ((List.range (2 * K + 1)).map f).foldr (· + ·) 0 = K * (K + 1)
  have hsplit : List.range (2 * K + 1) = List.range K ++ (List.range (K + 1)).map (fun t => K + t) := by
    have : 2 * K + 1 = K + (K + 1) := by omega
    rw [this, List.range_add]
  have hfold_append : ∀ l1 l2 : List Nat,
      (l1 ++ l2).foldr (· + ·) 0 = l1.foldr (· + ·) 0 + l2.foldr (· + ·) 0 := by
    intro l1 l2
    induction l1 with
    | nil => simp
    | cons a xs ih => simp [ih, Nat.add_assoc]
  rw [hsplit, List.map_append, hfold_append]
  have hleft : (List.range K).map f = (List.range K).map (fun x => K - x) := by
    apply List.map_congr_left
    intro x hx
    have hxk : x < K := List.mem_range.mp hx
    rw [hinner x (by omega)]
    simp [hxk]
  have hright : (((List.range (K + 1)).map (fun t => K + t)).map f).foldr (· + ·) 0 = 0 := by
    have hzero : ∀ l : List Nat, (∀ x ∈ l, x = 0) → l.foldr (· + ·) 0 = 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a xs ih =>
        simp only [List.foldr_cons]
        rw [hl a List.mem_cons_self, ih fun b hb => hl b (List.mem_cons_of_mem _ hb)]
    apply hzero
    intro z hz
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
    have htk : t < K + 1 := List.mem_range.mp ht
    rw [hinner (K + t) (by omega)]
    have hnot : ¬ K + t < K := by omega
    simp [hnot]
  rw [hleft, hright, Nat.add_zero]
  exact sum_range_tri K

/-- **Theorem 4.1 (Three-cycle exact count)**: `2 * |D| = (2K + 1)(5K^2 + 5K + 2)`. -/
theorem theorem_4_1_three_cycle_count (K : Nat) :
    2 * (cycleBox 3 K (by omega)).length = (2 * K + 1) * (5 * K ^ 2 + 5 * K + 2) := by
  let box := enumNatVectors 3 (2 * K)
  have hbox_len : box.length = (2 * K + 1) ^ 3 := length_enumNatVectors 3 (2 * K)
  let p0 : (Fin 3 → Nat) → Bool := fun v => decide (v 0 + K < v 1)
  let p1 : (Fin 3 → Nat) → Bool := fun v => decide (v 1 + K < v 2)
  let p2 : (Fin 3 → Nat) → Bool := fun v => decide (v 2 + K < v 0)
  have hbox_bound : ∀ v ∈ box, ∀ i : Fin 3, v i ≤ 2 * K := by
    intro v hv
    simp only [box, enumNatVectors, List.mem_flatMap, List.mem_map, List.mem_singleton] at hv
    rcases hv with ⟨x0, hx0, _, ⟨x1, hx1, _, ⟨x2, hx2, _, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have h0 := List.mem_range.mp hx0
    have h1 := List.mem_range.mp hx1
    have h2 := List.mem_range.mp hx2
    intro i
    match i with
    | ⟨0, _⟩ => change x0 ≤ 2 * K; omega
    | ⟨1, _⟩ => change x1 ≤ 2 * K; omega
    | ⟨2, _⟩ => change x2 ≤ 2 * K; omega
  have hdisj01 : ∀ v ∈ box, ¬ (p0 v = true ∧ p1 v = true) := by
    intro v hv ⟨h0, h1⟩
    simp only [p0, p1, decide_eq_true_eq] at h0 h1
    have hb := hbox_bound v hv 2
    omega
  have hdisj12 : ∀ v ∈ box, ¬ (p1 v = true ∧ p2 v = true) := by
    intro v hv ⟨h1, h2⟩
    simp only [p1, p2, decide_eq_true_eq] at h1 h2
    have hb := hbox_bound v hv 0
    omega
  have hdisj20 : ∀ v ∈ box, ¬ (p2 v = true ∧ p0 v = true) := by
    intro v hv ⟨h2, h0⟩
    simp only [p2, p0, decide_eq_true_eq] at h2 h0
    have hb := hbox_bound v hv 1
    omega
  have hpart : ∀ (l : List (Fin 3 → Nat)),
      (∀ v ∈ l, ¬ (p0 v = true ∧ p1 v = true)) →
      (∀ v ∈ l, ¬ (p1 v = true ∧ p2 v = true)) →
      (∀ v ∈ l, ¬ (p2 v = true ∧ p0 v = true)) →
      l.length =
        (l.filter (fun v => !p0 v && !p1 v && !p2 v)).length +
        (l.filter p0).length + (l.filter p1).length + (l.filter p2).length := by
    intro l h01 h12 h20
    induction l with
    | nil => simp
    | cons v xs ih =>
      have ih' := ih (fun u hu => h01 u (List.mem_cons_of_mem _ hu))
                     (fun u hu => h12 u (List.mem_cons_of_mem _ hu))
                     (fun u hu => h20 u (List.mem_cons_of_mem _ hu))
      have hv01 := h01 v List.mem_cons_self
      have hv12 := h12 v List.mem_cons_self
      have hv20 := h20 v List.mem_cons_self
      simp only [List.length_cons, List.filter_cons]
      cases hp0 : p0 v <;> cases hp1 : p1 v <;> cases hp2 : p2 v <;>
        simp_all <;> omega
  have hbox_part := hpart box hdisj01 hdisj12 hdisj20
  have hcb_eq : (cycleBox 3 K (by omega)).length =
      (box.filter (fun v => !p0 v && !p1 v && !p2 v)).length := by
    unfold cycleBox
    congr 1
    apply List.filter_congr
    intro v hv
    have hb := hbox_bound v hv
    simp only [p0, p1, p2]
    cases h : decide (InCycleD K (by omega) v) with
    | true =>
      have hd : InCycleD K (by omega) v := decide_eq_true_eq.mp h
      have h0 : v 1 ≤ v 0 + K := hd.1 0
      have h1 : v 2 ≤ v 1 + K := hd.1 1
      have h2 : v 0 ≤ v 2 + K := hd.1 2
      have hf0 : decide (v 0 + K < v 1) = false := decide_eq_false (by omega)
      have hf1 : decide (v 1 + K < v 2) = false := decide_eq_false (by omega)
      have hf2 : decide (v 2 + K < v 0) = false := decide_eq_false (by omega)
      simp [hf0, hf1, hf2]
    | false =>
      have hnd : ¬ InCycleD K (by omega) v := decide_eq_false_iff_not.mp h
      have hnv : ¬ InCycleV K (by omega) v := fun hv' => hnd ⟨hv', hb⟩
      by_cases c0 : v 0 + K < v 1
      · simp [c0]
      · by_cases c1 : v 1 + K < v 2
        · simp [c1]
        · by_cases c2 : v 2 + K < v 0
          · simp [c2]
          · exfalso; apply hnv; intro i
            rcases i with ⟨val, hlt⟩
            match val, hlt with
            | 0, _ =>
              have h0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
              change v (cycleNext _ 0) ≤ v 0 + K
              change v 1 ≤ v 0 + K; omega
            | 1, _ =>
              change v (cycleNext _ 1) ≤ v 1 + K
              change v 2 ≤ v 1 + K; omega
            | 2, _ =>
              change v (cycleNext _ 2) ≤ v 2 + K
              change v 0 ≤ v 2 + K; omega
  have hviol_eq : ∀ q : (Fin 3 → Nat) → Bool,
      (q = p0 ∨ q = p1 ∨ q = p2) →
      2 * (box.filter q).length = (2 * K + 1) * (K * (K + 1)) := by
    have hrot_count : ∀ (f : (Fin 3 → Nat) → (Fin 3 → Nat)) (g : (Fin 3 → Nat) → (Fin 3 → Nat))
        (qa qb : (Fin 3 → Nat) → Bool),
        (∀ v, g (f v) = v) → (∀ v, f (g v) = v) →
        (∀ v ∈ box, f v ∈ box) → (∀ v ∈ box, g v ∈ box) →
        (∀ v, qb (f v) = qa v) →
        (box.filter qa).length = (box.filter qb).length := by
      intro f g qa qb hgf hfg hfbox hgbox hq
      apply Nat.le_antisymm
      · apply nodup_length_le_of_image (box.filter qa) (box.filter qb) g
          (nodup_filter_of_nodup _ (nodup_enumNatVectors 3 (2 * K)))
        intro v hv
        have ⟨hvb, hva⟩ := List.mem_filter.mp hv
        exact ⟨f v, List.mem_filter.mpr ⟨hfbox v hvb, by rw [hq v]; exact hva⟩, hgf v⟩
      · apply nodup_length_le_of_image (box.filter qb) (box.filter qa) f
          (nodup_filter_of_nodup _ (nodup_enumNatVectors 3 (2 * K)))
        intro v hv
        have ⟨hvb, hvbq⟩ := List.mem_filter.mp hv
        exact ⟨g v, List.mem_filter.mpr ⟨hgbox v hvb, by rw [← hq (g v), hfg v]; exact hvbq⟩, hfg v⟩
    have hp0_count : 2 * (box.filter p0).length = (2 * K + 1) * (K * (K + 1)) := by
      have hfilt_flatMap : ∀ {α β : Type} (l : List α) (f : α → List β) (p : β → Bool),
          (l.flatMap f).filter p = l.flatMap (fun a => (f a).filter p) := by
        intro α β l f p
        induction l with
        | nil => simp
        | cons a xs ih => simp [List.flatMap_cons, List.filter_append, ih]
      have hfilt_map : ∀ {α β : Type} (l : List α) (f : α → β) (p : β → Bool),
          (l.map f).filter p = (l.filter (fun a => p (f a))).map f := by
        intro α β l f p
        induction l with
        | nil => simp
        | cons a xs ih =>
          simp only [List.map_cons, List.filter_cons]
          cases p (f a) <;> simp [ih]
      have hbox_p0 : (box.filter p0).length =
          (((List.range (2 * K + 1)).flatMap fun x0 =>
            (List.range (2 * K + 1)).filter (fun x1 => decide (x0 + K < x1))).length) * (2 * K + 1) := by
        simp only [box, enumNatVectors, hfilt_flatMap, hfilt_map]
        have hsum : ∀ (l : List Nat) (f : Nat → List (Fin 3 → Nat)) (g : Nat → List Nat),
            (∀ a ∈ l, (f a).length = (g a).length * (2 * K + 1)) →
            (l.flatMap f).length = (l.flatMap g).length * (2 * K + 1) := by
          intro l f g hlen
          induction l with
          | nil => simp
          | cons a xs ih =>
            simp only [List.flatMap_cons, List.length_append]
            rw [hlen a List.mem_cons_self, ih fun b hb => hlen b (List.mem_cons_of_mem _ hb),
                Nat.add_mul]
        apply hsum
        intro x0 _
        rw [List.length_map]
        have hinner2 : ∀ (l : List Nat),
            (l.flatMap fun x1 =>
              ((List.range (2 * K + 1)).flatMap fun x2 =>
                ([Fin.elim0].filter
                  (fun (w : Fin 0 → Nat) =>
                    p0 (Fin.cases x0 (Fin.cases x1 (Fin.cases x2 w : Fin 1 → Nat))))).map
                  (fun (w : Fin 0 → Nat) => (Fin.cases x2 w : Fin 1 → Nat))).map
                (fun (v : Fin 1 → Nat) => (Fin.cases x1 v : Fin 2 → Nat))).length =
            (l.filter (fun x1 => decide (x0 + K < x1))).length * (2 * K + 1) := by
          intro l
          induction l with
          | nil => simp
          | cons x1 xs ih =>
            rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.filter_cons]
            have hconst : ((List.range (2 * K + 1)).flatMap fun x2 =>
                ([Fin.elim0].filter
                  (fun (w : Fin 0 → Nat) =>
                    p0 (Fin.cases x0 (Fin.cases x1 (Fin.cases x2 w : Fin 1 → Nat))))).map
                  (fun (w : Fin 0 → Nat) => (Fin.cases x2 w : Fin 1 → Nat))).length =
                if decide (x0 + K < x1) then 2 * K + 1 else 0 := by
              have hcond : ∀ x2, p0 (Fin.cases x0 (Fin.cases x1 (Fin.cases x2 Fin.elim0 : Fin 1 → Nat))) =
                  decide (x0 + K < x1) := fun _ => rfl
              rw [length_flatMap_const (List.range (2 * K + 1)) _ (if decide (x0 + K < x1) then 1 else 0)]
              · rw [List.length_range]
                cases decide (x0 + K < x1) <;> simp
              · intro x2 _
                simp only [List.length_map, List.filter_cons, List.filter_nil, hcond]
                cases decide (x0 + K < x1) <;> simp
            rw [hconst]
            cases decide (x0 + K < x1)
            · simp
            · simp only [↓reduceIte, List.length_cons]
              rw [Nat.add_comm]
              exact (Nat.succ_mul _ _).symm
        exact hinner2 (List.range (2 * K + 1))
      rw [hbox_p0]
      have h2d := count_viol_2d K
      calc 2 * (((List.range (2 * K + 1)).flatMap fun x0 =>
              (List.range (2 * K + 1)).filter (fun x1 => decide (x0 + K < x1))).length * (2 * K + 1))
          = (2 * ((List.range (2 * K + 1)).flatMap fun x0 =>
              (List.range (2 * K + 1)).filter (fun x1 => decide (x0 + K < x1))).length) * (2 * K + 1) := by
            rw [Nat.mul_assoc]
        _ = (K * (K + 1)) * (2 * K + 1) := by rw [h2d]
        _ = (2 * K + 1) * (K * (K + 1)) := Nat.mul_comm _ _
    let rotL : (Fin 3 → Nat) → (Fin 3 → Nat) := fun v i =>
      match i.val with | 0 => v 2 | 1 => v 0 | _ => v 1
    let rotR : (Fin 3 → Nat) → (Fin 3 → Nat) := fun v i =>
      match i.val with | 0 => v 1 | 1 => v 2 | _ => v 0
    have hLR : ∀ v, rotR (rotL v) = v := fun v => funext fun i => by
      match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    have hRL : ∀ v, rotL (rotR v) = v := fun v => funext fun i => by
      match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    have hLbox : ∀ v ∈ box, rotL v ∈ box := fun v hv =>
      mem_enumNatVectors _ fun i => by
        match i with
        | ⟨0, _⟩ => exact hbox_bound v hv 2
        | ⟨1, _⟩ => exact hbox_bound v hv 0
        | ⟨2, _⟩ => exact hbox_bound v hv 1
    have hRbox : ∀ v ∈ box, rotR v ∈ box := fun v hv =>
      mem_enumNatVectors _ fun i => by
        match i with
        | ⟨0, _⟩ => exact hbox_bound v hv 1
        | ⟨1, _⟩ => exact hbox_bound v hv 2
        | ⟨2, _⟩ => exact hbox_bound v hv 0
    have h01_len : (box.filter p0).length = (box.filter p1).length :=
      hrot_count rotL rotR p0 p1 hLR hRL hLbox hRbox (fun _ => rfl)
    have h12_len : (box.filter p1).length = (box.filter p2).length :=
      hrot_count rotL rotR p1 p2 hLR hRL hLbox hRbox (fun _ => rfl)
    intro q hq
    rcases hq with rfl | rfl | rfl
    · exact hp0_count
    · rw [← h01_len]; exact hp0_count
    · rw [← h12_len, ← h01_len]; exact hp0_count
  have hv0 := hviol_eq p0 (Or.inl rfl)
  have hv1 := hviol_eq p1 (Or.inr (Or.inl rfl))
  have hv2 := hviol_eq p2 (Or.inr (Or.inr rfl))
  rw [hbox_len, ← hcb_eq] at hbox_part
  have halg : 2 * (2 * K + 1) ^ 3 =
      (2 * K + 1) * (5 * K ^ 2 + 5 * K + 2) + 3 * ((2 * K + 1) * (K * (K + 1))) := by
    have hpow3 : (2 * K + 1) ^ 3 = (2 * K + 1) * ((2 * K + 1) * (2 * K + 1)) := by
      simp [Nat.pow_succ, Nat.mul_assoc]
    have hpow2 : K ^ 2 = K * K := by simp [Nat.pow_succ]
    rw [hpow3, hpow2]
    have hinner : 2 * ((2 * K + 1) * (2 * K + 1)) = (5 * (K * K) + 5 * K + 2) + 3 * (K * (K + 1)) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      have h1 : 2 * K * (2 * K) = 4 * (K * K) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc K 2 K, Nat.mul_comm K 2, Nat.mul_assoc, ← Nat.mul_assoc 2 2]
      have h2 : 2 * (4 * (K * K)) = 8 * (K * K) := by rw [← Nat.mul_assoc]
      have h3 : 5 * (K * K) + 3 * (K * K) = 8 * (K * K) := by rw [← Nat.add_mul]
      omega
    calc 2 * ((2 * K + 1) * ((2 * K + 1) * (2 * K + 1)))
        = (2 * K + 1) * (2 * ((2 * K + 1) * (2 * K + 1))) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 * K + 1), Nat.mul_assoc]
      _ = (2 * K + 1) * ((5 * (K * K) + 5 * K + 2) + 3 * (K * (K + 1))) := by rw [hinner]
      _ = (2 * K + 1) * (5 * (K * K) + 5 * K + 2) + (2 * K + 1) * (3 * (K * (K + 1))) := by
          rw [Nat.mul_add]
      _ = (2 * K + 1) * (5 * (K * K) + 5 * K + 2) + 3 * ((2 * K + 1) * (K * (K + 1))) := by
          rw [← Nat.mul_assoc (2 * K + 1) 3, Nat.mul_comm (2 * K + 1) 3, Nat.mul_assoc]
  omega

/-- Concrete numeric sanity checks from `main.tex` §4 (`|D| = 18` at `K = 1`, `|D| = 80` at `K = 2`). -/
theorem three_cycle_K1 : (cycleBox 3 1 (by omega)).length = 18 := by
  have h := theorem_4_1_three_cycle_count 1; omega

theorem three_cycle_K2 : (cycleBox 3 2 (by omega)).length = 80 := by
  have h := theorem_4_1_three_cycle_count 2; omega

end MaxSucc
