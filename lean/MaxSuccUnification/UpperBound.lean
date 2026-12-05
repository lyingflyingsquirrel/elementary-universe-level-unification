import MaxSuccUnification.Defs
import MaxSuccUnification.BNat
import MaxSuccUnification.NormalForm
import MaxSuccUnification.GapCompression

/-!
# Bounded Complete Family (Theorem 3.1) and Finitarity (Corollary 3.2)

Formalizes Section 3 of `main.tex`:
- Explicit computable enumeration of anchor templates `completeFamily P K`.
- **Theorem 3.1 (`theorem_3_1_upper_bound`)**: For any solvable (or arbitrary) finite system `P`
  on `r ≤ n` problem variables with all-zero input bound `K`, `completeFamily P K` is a
  complete family of unifiers with `(completeFamily P K).length ≤ (n * K + 1) ^ n`.
- **Corollary 3.2 (`corollary_3_2_minimum_family`, `corollary_3_2_finitary`, `nonunitary_P1`)**:
  Every finite system over `(0, S, max)` admits a computable **minimum** complete family
  `minimumFamily P` (via the decidable template covering test `coversTest`), and the solvable
  system `x + 1 = y ∨ z` has no single-member complete family (nonunitarity).
-/

namespace MaxSucc

/-! ### Finite enumeration of box vectors and bounded columns -/

/-- Enumerate all vectors `d : Fin r → Nat` with every coordinate `≤ H`. -/
def enumNatVectors : (r : Nat) → (H : Nat) → List (Fin r → Nat)
  | 0, _ => [Fin.elim0]
  | r + 1, H =>
    (List.range (H + 1)).flatMap fun x =>
      (enumNatVectors r H).map fun v => Fin.cases x v

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hf : ∀ a ∈ l, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf a List.mem_cons_self, ih fun b hb => hf b (List.mem_cons_of_mem _ hb)]
    rw [Nat.succ_mul, Nat.add_comm]

theorem length_enumNatVectors (r H : Nat) :
    (enumNatVectors r H).length = (H + 1) ^ r := by
  induction r with
  | zero => simp [enumNatVectors]
  | succ r ih =>
    simp only [enumNatVectors]
    rw [length_flatMap_const _ _ ((H + 1) ^ r)]
    · rw [List.length_range, Nat.pow_succ, Nat.mul_comm]
    · intro x _
      rw [List.length_map, ih]

theorem mem_enumNatVectors {r H : Nat} (d : Fin r → Nat) (hd : ∀ i, d i ≤ H) :
    d ∈ enumNatVectors r H := by
  induction r with
  | zero =>
    simp only [enumNatVectors, List.mem_singleton]
    funext i
    exact i.elim0
  | succ r ih =>
    simp only [enumNatVectors, List.mem_flatMap, List.mem_map]
    refine ⟨d 0, List.mem_range.mpr (Nat.lt_succ_of_le (hd 0)),
      fun i => d i.succ, ih (fun i => d i.succ) (fun i => hd i.succ), ?_⟩
    funext i
    refine Fin.cases rfl (fun _ => rfl) i

/-- Enumerate all `BNat` vectors `b : Fin r → BNat` with `b i ≤ some (d i)` for every `i`. -/
def enumBNatVectors : (r : Nat) → (Fin r → Nat) → List (Fin r → BNat)
  | 0, _ => [Fin.elim0]
  | r + 1, d =>
    (none :: (List.range (d 0 + 1)).map some).flatMap fun x =>
      (enumBNatVectors r (fun i => d i.succ)).map fun v => Fin.cases x v

theorem mem_enumBNatVectors {r : Nat} {d : Fin r → Nat} (b : Fin r → BNat)
    (hb : ∀ i, BNat.le (b i) (some (d i))) :
    b ∈ enumBNatVectors r d := by
  induction r with
  | zero =>
    simp only [enumBNatVectors, List.mem_singleton]
    funext i
    exact i.elim0
  | succ r ih =>
    simp only [enumBNatVectors, List.mem_flatMap, List.mem_map]
    have hx : b 0 ∈ none :: (List.range (d 0 + 1)).map some := by
      cases hb0 : b 0 with
      | none => exact List.mem_cons_self
      | some a =>
        apply List.mem_cons_of_mem
        apply List.mem_map.mpr
        have ha : a ≤ d 0 := by simpa [hb0] using hb 0
        exact ⟨a, List.mem_range.mpr (Nat.lt_succ_of_le ha), rfl⟩
    refine ⟨b 0, hx, fun i => b i.succ, ih (fun i => b i.succ) (fun i => hb i.succ), ?_⟩
    funext i
    refine Fin.cases rfl (fun _ => rfl) i

theorem enumBNatVectors_le {r : Nat} {d : Fin r → Nat} {b : Fin r → BNat}
    (hb : b ∈ enumBNatVectors r d) : ∀ i, BNat.le (b i) (some (d i)) := by
  induction r with
  | zero => intro i; exact i.elim0
  | succ r ih =>
    simp only [enumBNatVectors, List.mem_flatMap, List.mem_map] at hb
    rcases hb with ⟨x, hx, v, hv, rfl⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cases_zero]
      rcases List.mem_cons.mp hx with rfl | hxm
      · simp
      · rcases List.mem_map.mp hxm with ⟨a, ha, rfl⟩
        have hlt := List.mem_range.mp ha
        simp only [BNat.le_some_some]
        omega
    · intro j
      exact ih hv j

/-! ### Residual shift `L_b(v)` -/

/-- Auxiliary fold computing the minimum of `v_i - b_i` over coordinates `i ∈ l` where `b_i` is present.
Returns `none` if any present `b_i` fails `b_i ≤ v_i`; takes an accumulator `acc : Option Nat`
where `none` means no present coordinate of `b` has been seen yet. -/
def resShiftAux {r : Nat} (b v : Fin r → BNat) : List (Fin r) → Option (Option Nat)
  | [] => some none
  | i :: is =>
    match resShiftAux b v is with
    | none => none
    | some acc =>
      match b i with
      | none => some acc
      | some bi =>
        match v i with
        | none => none
        | some vi =>
          if bi ≤ vi then
            match acc with
            | none => some (some (vi - bi))
            | some m => some (some (Min.min (vi - bi) m))
          else none

/-- Largest nonnegative shift `L_b(v)` with `b + L_b(v) ≤ v` (`none` if none fits or `b` is empty). -/
def resShift {r : Nat} (b v : Fin r → BNat) : BNat :=
  match resShiftAux b v (List.finRange r) with
  | some (some t) => some t
  | _ => none

private theorem resShiftAux_some_le {r : Nat} (b v : Fin r → BNat) (l : List (Fin r)) :
    ∀ acc, resShiftAux b v l = some acc →
      (match acc with
       | none => ∀ i ∈ l, b i = none
       | some t => (∃ i ∈ l, (b i).isSome) ∧ ∀ i ∈ l, BNat.le (BNat.shift (b i) t) (v i)) := by
  induction l with
  | nil =>
    intro acc h
    simp only [resShiftAux] at h
    injection h with hacc
    subst hacc
    intro i hi; cases hi
  | cons a xs ih =>
    intro acc h
    simp only [resShiftAux] at h
    cases hxs : resShiftAux b v xs with
    | none => rw [hxs] at h; cases h
    | some acc0 =>
      rw [hxs] at h
      have ih0 := ih acc0 hxs
      cases hba : b a with
      | none =>
        rw [hba] at h
        injection h with hacc
        subst hacc
        cases acc0 with
        | none =>
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hmem
          · exact hba
          · exact ih0 i hmem
        | some t =>
          refine ⟨?_, ?_⟩
          · rcases ih0.1 with ⟨i, hi, his⟩
            exact ⟨i, List.mem_cons_of_mem _ hi, his⟩
          · intro i hi
            rcases List.mem_cons.mp hi with rfl | hmem
            · simp [hba]
            · exact ih0.2 i hmem
      | some ba =>
        rw [hba] at h
        cases hva : v a with
        | none => rw [hva] at h; cases h
        | some va =>
          rw [hva] at h
          by_cases hle : ba ≤ va
          · simp only [hle, ↓reduceIte] at h
            cases acc0 with
            | none =>
              injection h with hacc
              subst hacc
              refine ⟨⟨a, List.mem_cons_self, by simp [hba]⟩, fun i hi => ?_⟩
              rcases List.mem_cons.mp hi with rfl | hmem
              · simp only [hba, hva, BNat.shift_some, BNat.le_some_some]; omega
              · rw [ih0 i hmem]; simp
            | some m =>
              injection h with hacc
              subst hacc
              refine ⟨⟨a, List.mem_cons_self, by simp [hba]⟩, fun i hi => ?_⟩
              rcases List.mem_cons.mp hi with rfl | hmem
              · simp only [hba, hva, BNat.shift_some, BNat.le_some_some]; omega
              · have h2 := ih0.2 i hmem
                exact BNat.le_trans (BNat.shift_mono (BNat.le_refl _) (by omega)) h2
          · simp only [hle, ↓reduceIte] at h
            cases h

private theorem resShiftAux_ge_of_shift_le {r : Nat} (b v : Fin r → BNat) (t : Nat)
    (l : List (Fin r)) (h : ∀ i ∈ l, BNat.le (BNat.shift (b i) t) (v i)) :
    ∃ acc, resShiftAux b v l = some acc ∧
      (∀ i ∈ l, (b i).isSome → ∃ s, acc = some s ∧ t ≤ s) ∧
      (∀ s, acc = some s → t ≤ s) := by
  induction l with
  | nil =>
    exact ⟨none, rfl, fun i hi => (by cases hi), fun s hs => (by cases hs)⟩
  | cons a xs ih =>
    rcases ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) with ⟨acc0, hxs, hne0, hge0⟩
    have ha := h a List.mem_cons_self
    cases hba : b a with
    | none =>
      refine ⟨acc0, ?_, ?_, hge0⟩
      · simp [resShiftAux, hxs, hba]
      · intro i hi his
        rcases List.mem_cons.mp hi with rfl | hmem
        · simp [hba] at his
        · exact hne0 i hmem his
    | some ba =>
      cases hva : v a with
      | none => simp [hba, hva] at ha
      | some va =>
        have hba_le : ba + t ≤ va := by simpa [hba, hva] using ha
        have hle : ba ≤ va := by omega
        cases acc0 with
        | none =>
          refine ⟨some (va - ba), ?_, ?_, ?_⟩
          · simp [resShiftAux, hxs, hba, hva, hle]
          · intro _ _ _; exact ⟨va - ba, rfl, by omega⟩
          · intro s hs; injection hs with hEq; omega
        | some m =>
          have htm : t ≤ m := hge0 m rfl
          refine ⟨some (Min.min (va - ba) m), ?_, ?_, ?_⟩
          · simp [resShiftAux, hxs, hba, hva, hle]
          · intro _ _ _; exact ⟨Min.min (va - ba) m, rfl, by omega⟩
          · intro s hs; injection hs with hEq; omega

theorem resShift_some_le {r : Nat} {b v : Fin r → BNat} {t : Nat}
    (h : resShift b v = some t) : ∀ i : Fin r, BNat.le (BNat.shift (b i) t) (v i) := by
  unfold resShift at h
  cases haux : resShiftAux b v (List.finRange r) with
  | none => rw [haux] at h; cases h
  | some acc =>
    rw [haux] at h
    cases acc with
    | none => cases h
    | some s =>
      injection h with hst
      subst hst
      have hle := resShiftAux_some_le b v (List.finRange r) (some s) haux
      exact fun i => hle.2 i (List.mem_finRange i)

theorem exists_resShift_ge {r : Nat} {b v : Fin r → BNat} {t : Nat}
    (hne : ∃ i : Fin r, (b i).isSome)
    (h : ∀ i : Fin r, BNat.le (BNat.shift (b i) t) (v i)) :
    ∃ s : Nat, resShift b v = some s ∧ t ≤ s := by
  rcases resShiftAux_ge_of_shift_le b v t (List.finRange r) (fun i _ => h i) with
    ⟨acc, haux, hsome, _⟩
  rcases hne with ⟨i0, hi0⟩
  rcases hsome i0 (List.mem_finRange i0) hi0 with ⟨s, rfl, hts⟩
  refine ⟨s, ?_, hts⟩
  unfold resShift
  rw [haux]

theorem resShift_mono {r : Nat} {b v1 v2 : Fin r → BNat}
    (h12 : ∀ i : Fin r, BNat.le (v1 i) (v2 i)) :
    BNat.le (resShift b v1) (resShift b v2) := by
  cases hr1 : resShift b v1 with
  | none => simp
  | some t =>
    have hle1 := resShift_some_le hr1
    have hne : ∃ i : Fin r, (b i).isSome := by
      unfold resShift at hr1
      cases haux : resShiftAux b v1 (List.finRange r) with
      | none => rw [haux] at hr1; cases hr1
      | some acc =>
        rw [haux] at hr1
        cases acc with
        | none => cases hr1
        | some s =>
          rcases (resShiftAux_some_le b v1 (List.finRange r) (some s) haux).1 with ⟨i, _, hi⟩
          exact ⟨i, hi⟩
    have hle2 : ∀ i, BNat.le (BNat.shift (b i) t) (v2 i) :=
      fun i => BNat.le_trans (hle1 i) (h12 i)
    rcases exists_resShift_ge hne hle2 with ⟨s, hr2, hts⟩
    rw [hr2]
    exact hts

/-! ### Template construction `σ_d` and complete family -/

/-- The list `B_d` of nonempty homogeneous columns `b ≤ d` for system `P`. -/
def homColsBelow {r : Nat} (P : System r) (d : Fin r → Nat) : List (Fin r → BNat) :=
  (enumBNatVectors r d).filter fun b =>
    decide (SolvesQ (liftSystem P) (consBot b)) &&
    (List.finRange r).any (fun i => (b i).isSome)

theorem mem_homColsBelow {r : Nat} {P : System r} {d : Fin r → Nat} {b : Fin r → BNat} :
    b ∈ homColsBelow P d ↔
      (∀ i, BNat.le (b i) (some (d i))) ∧
      SolvesQ (liftSystem P) (consBot b) ∧
      (∃ i : Fin r, (b i).isSome) := by
  unfold homColsBelow
  rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ⟨hmem, hsol, ⟨i, _, hi⟩⟩
    exact ⟨enumBNatVectors_le hmem, hsol, ⟨i, hi⟩⟩
  · rintro ⟨hle, hsol, ⟨i, hi⟩⟩
    exact ⟨mem_enumBNatVectors b hle, hsol, ⟨i, List.mem_finRange i, hi⟩⟩

/-- Template unifier `σ_d` of equation (1) in `main.tex`. -/
def templateUnifier {r : Nat} (P : System r) (d : Fin r → Nat) : Unifier r where
  params := (homColsBelow P d).length
  assign := fun i => Term.ofNormalForm (d i) (fun j => (homColsBelow P d).get j i)

theorem constCol_templateUnifier {r : Nat} (P : System r) (d : Fin r → Nat) :
    constCol (templateUnifier P d) = d := by
  funext i
  unfold constCol templateUnifier
  dsimp only
  apply Term.constVal_ofNormalForm
  intro j
  have hj : (homColsBelow P d).get j ∈ homColsBelow P d := List.get_mem _ _
  exact (mem_homColsBelow.mp hj).1 i

theorem offsetCol_templateUnifier {r : Nat} (P : System r) (d : Fin r → Nat)
    (j : Fin (templateUnifier P d).params) :
    offsetCol (templateUnifier P d) j = (homColsBelow P d).get j := by
  funext i
  unfold offsetCol templateUnifier
  dsimp only
  exact Term.offset_ofNormalForm _ _ j

theorem isUnifier_templateUnifier {r : Nat} {P : System r} {d : Fin r → Nat}
    (hd : SolvesQ (liftSystem P) (consZero d)) :
    IsUnifier P (templateUnifier P d) := by
  rw [isUnifier_iff_solvesQ, constCol_templateUnifier]
  refine ⟨hd, fun j => ?_⟩
  rw [offsetCol_templateUnifier]
  have hj : (homColsBelow P d).get j ∈ homColsBelow P d := List.get_mem _ _
  exact (mem_homColsBelow.mp hj).2.1

/-- Computable complete family for `P` with all-zero bound `K`. -/
def completeFamily {r : Nat} (P : System r) (K : Nat) : List (Unifier r) :=
  ((enumNatVectors r (r * K)).filter (fun d => decide (SolvesQ (liftSystem P) (consZero d)))).map
    (templateUnifier P)

theorem length_completeFamily_le {r K : Nat} (P : System r) :
    (completeFamily P K).length ≤ (r * K + 1) ^ r := by
  unfold completeFamily
  rw [List.length_map]
  calc ((enumNatVectors r (r * K)).filter _).length
      ≤ (enumNatVectors r (r * K)).length := List.length_filter_le _ _
    _ = (r * K + 1) ^ r := length_enumNatVectors r (r * K)

private theorem pow_le_pow_of_le {a b r n : Nat} (hab : a ≤ b) (hb : 1 ≤ b) (hrn : r ≤ n) :
    a ^ r ≤ b ^ n := by
  have h1 : a ^ r ≤ b ^ r := Nat.pow_le_pow_left hab r
  have h2 : b ^ r ≤ b ^ n := Nat.pow_le_pow_right hb hrn
  exact Nat.le_trans h1 h2

theorem length_completeFamily_le_n {r n K : Nat} (hrn : r ≤ n) (P : System r) :
    (completeFamily P K).length ≤ (n * K + 1) ^ n := by
  apply Nat.le_trans (length_completeFamily_le P)
  apply pow_le_pow_of_le
  · have := Nat.mul_le_mul_right K hrn; omega
  · omega
  · exact hrn

/-! ### Theorem 3.1: Completeness of `completeFamily P K` -/

theorem isCompleteFamily_completeFamily {r K : Nat} {P : System r} (hK : AllZeroBound P K) :
    IsCompleteFamily P (completeFamily P K) := by
  constructor
  · -- Soundness: every template in `completeFamily P K` is a unifier of `P`.
    intro σ hσ
    unfold completeFamily at hσ
    rcases List.mem_map.mp hσ with ⟨d, hd, rfl⟩
    have hd_sol : SolvesQ (liftSystem P) (consZero d) :=
      decide_eq_true_eq.mp (List.mem_filter.mp hd).2
    exact isUnifier_templateUnifier hd_sol
  · -- Completeness: every target unifier `τ` of `P` is covered by some `σ_d` in `completeFamily P K`.
    intro τ hτ
    have hQ : BoundedTropSys (liftSystem P) K := boundedTropSys_liftSystem hK
    have ⟨hc_sol, ho_sol⟩ := (isUnifier_iff_solvesQ P τ).mp hτ
    -- Apply Lemma 2.2 to `(0, c)`.
    rcases gap_compression hQ hc_sol ⟨0, rfl⟩ with ⟨pieces_c, hpc_valid, hpc_rec⟩
    -- Apply Lemma 2.2 to each nonempty `(⊥, w^p)`.
    have h_param_pieces : ∀ p : Fin τ.params,
        ∃ pieces : List ((Fin (r + 1) → BNat) × Nat),
          (∀ u ∈ pieces, SolvesQ (liftSystem P) u.1 ∧
            (∀ i, BNat.le (u.1 i) (some (r * K))) ∧
            u.1 0 = none ∧
            ∀ i, BNat.le (BNat.shift (u.1 i) u.2) (consBot (offsetCol τ p) i)) ∧
          (∀ i, consBot (offsetCol τ p) i =
            BNat.listMax (pieces.map (fun u => BNat.shift (u.1 i) u.2))) := by
      intro p
      by_cases hne : ∃ i : Fin (r + 1), (consBot (offsetCol τ p) i).isSome
      · rcases gap_compression hQ (ho_sol p) hne with ⟨ps, hps_valid, hps_rec⟩
        refine ⟨ps, fun u hu => ?_, hps_rec⟩
        have hv := hps_valid u hu
        have hle_target : ∀ i, BNat.le (BNat.shift (u.1 i) u.2) (consBot (offsetCol τ p) i) := by
          intro i
          rw [hps_rec i]
          exact BNat.le_listMax (List.mem_map.mpr ⟨u, hu, rfl⟩)
        have hu0 : u.1 0 = none := by
          have h0 := hle_target 0
          simp only [consBot_zero] at h0
          cases hu0' : u.1 0 with
          | none => rfl
          | some x => simp [hu0'] at h0
        exact ⟨hv.1, by simpa using hv.2.2, hu0, hle_target⟩
      · refine ⟨[], fun u hu => (by cases hu), fun i => ?_⟩
        simp only [List.map_nil, BNat.listMax_nil]
        cases hci : consBot (offsetCol τ p) i with
        | none => rfl
        | some x => exact absurd ⟨i, by simp [hci]⟩ hne
    -- Extract a uniform function `paramPieces : Fin τ.params → List _`.
    let paramPieces : Fin τ.params → List ((Fin (r + 1) → BNat) × Nat) :=
      fun p => Classical.choose (h_param_pieces p)
    have hpp_valid := fun p => (Classical.choose_spec (h_param_pieces p)).1
    have hpp_rec := fun p => (Classical.choose_spec (h_param_pieces p)).2
    -- Every piece from `pieces_c` is bounded by `(0, c)`.
    have hpc_le_c : ∀ u ∈ pieces_c, ∀ i, BNat.le (BNat.shift (u.1 i) u.2) (consZero (constCol τ) i) := by
      intro u hu i
      rw [hpc_rec i]
      exact BNat.le_listMax (List.mem_map.mpr ⟨u, hu, rfl⟩)
    -- Collect all unshifted pieces across `(0, c)` and all `(⊥, w^p)`.
    let allPieces : List (Fin (r + 1) → BNat) :=
      pieces_c.map Prod.fst ++ (List.finRange τ.params).flatMap (fun p => (paramPieces p).map Prod.fst)
    have hall_sol : ∀ v ∈ allPieces, SolvesQ (liftSystem P) v := by
      intro v hv
      simp only [allPieces, List.mem_append, List.mem_map, List.mem_flatMap] at hv
      rcases hv with ⟨u, hu, rfl⟩ | ⟨p, _, u, hu, rfl⟩
      · exact (hpc_valid u hu).1
      · exact (hpp_valid p u hu).1
    have hall_bound : ∀ v ∈ allPieces, ∀ i, BNat.le (v i) (some (r * K)) := by
      intro v hv i
      simp only [allPieces, List.mem_append, List.mem_map, List.mem_flatMap] at hv
      rcases hv with ⟨u, hu, rfl⟩ | ⟨p, _, u, hu, rfl⟩
      · simpa using (hpc_valid u hu).2.2 i
      · exact (hpp_valid p u hu).2.1 i
    have hall_le_c : ∀ v ∈ allPieces, ∀ i, BNat.le (v i) (consZero (constCol τ) i) := by
      have hle_shift : ∀ (x : BNat) (t : Nat), BNat.le x (BNat.shift x t) := fun x t => by
        have h := BNat.shift_mono (BNat.le_refl x) (Nat.zero_le t)
        simpa using h
      intro v hv i
      simp only [allPieces, List.mem_append, List.mem_map, List.mem_flatMap] at hv
      rcases hv with ⟨u, hu, rfl⟩ | ⟨p, _, u, hu, rfl⟩
      · exact BNat.le_trans (hle_shift (u.1 i) u.2) (hpc_le_c u hu i)
      · have h1 := BNat.le_trans (hle_shift (u.1 i) u.2) ((hpp_valid p u hu).2.2.2 i)
        have h2 : BNat.le (consBot (offsetCol τ p) i) (consZero (constCol τ) i) := by
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp only [consBot_succ, consZero_succ]
            exact Term.offset_le_constVal (τ.assign j) p
        exact BNat.le_trans h1 h2
    -- Form the entrywise maximum `vMax` of all unshifted pieces.
    let vMax : Fin (r + 1) → BNat := fun i => BNat.listMax (allPieces.map (fun v => v i))
    have hvMax_sol : SolvesQ (liftSystem P) vMax := solvesQ_listMax hall_sol
    have hvMax_bound : ∀ i, BNat.le (vMax i) (some (r * K)) := fun i =>
      BNat.listMax_le fun x hx => by
        rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
        exact hall_bound v hv i
    have hvMax_le_c : ∀ i, BNat.le (vMax i) (consZero (constCol τ) i) := fun i =>
      BNat.listMax_le fun x hx => by
        rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
        exact hall_le_c v hv i
    -- Show `vMax 0 = some 0` and every `vMax i.succ` is present (`some (d i)`).
    have hvMax_isSome : ∀ i : Fin (r + 1), (vMax i).isSome = true := by
      intro i
      have hci : (consZero (constCol τ) i).isSome = true := by
        refine Fin.cases rfl (fun _ => rfl) i
      cases hval : consZero (constCol τ) i with
      | none => simp [hval] at hci
      | some m =>
        rw [hpc_rec i] at hval
        have hmem := BNat.exists_eq_listMax_of_some hval
        rcases List.mem_map.mp hmem with ⟨u, hu, hush⟩
        cases hui : u.1 i with
        | none => simp [hui] at hush
        | some x =>
          have hle : BNat.le (some x) (vMax i) := by
            rw [← hui]
            exact BNat.le_listMax (List.mem_map.mpr ⟨u.1,
              List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩), rfl⟩)
          cases hvm : vMax i with
          | none => rw [hvm] at hle; exact False.elim hle
          | some _ => rfl
    have hvMax_zero : vMax 0 = some 0 := by
      have his := hvMax_isSome 0
      have hle := hvMax_le_c 0
      cases hvm : vMax 0 with
      | none => simp [hvm] at his
      | some x =>
        rw [hvm, consZero_zero, BNat.le_some_some] at hle
        have hx0 : x = 0 := by omega
        subst hx0; rfl
    -- Extract the anchor vector `d : Fin r → Nat`.
    let d : Fin r → Nat := fun i => BNat.toNat (vMax i.succ)
    have hvMax_eq_consZero : vMax = consZero d := by
      funext i
      refine Fin.cases ?_ ?_ i
      · exact hvMax_zero
      · intro j
        have his := hvMax_isSome j.succ
        cases hvm : vMax j.succ with
        | none => simp [hvm] at his
        | some x => simp [d, hvm]
    have hd_sol : SolvesQ (liftSystem P) (consZero d) := by
      rw [← hvMax_eq_consZero]; exact hvMax_sol
    have hd_bound : ∀ i : Fin r, d i ≤ r * K := by
      intro i
      have hb := hvMax_bound i.succ
      rw [hvMax_eq_consZero, consZero_succ] at hb
      exact hb
    have hd_le_c : ∀ i : Fin r, d i ≤ constCol τ i := by
      intro i
      have hle := hvMax_le_c i.succ
      rw [hvMax_eq_consZero, consZero_succ, consZero_succ] at hle
      exact hle
    -- `templateUnifier P d` belongs to `completeFamily P K`.
    refine ⟨templateUnifier P d, ?_, ?_⟩
    · unfold completeFamily
      exact List.mem_map.mpr ⟨d, List.mem_filter.mpr
        ⟨mem_enumNatVectors d hd_bound, decide_eq_true_eq.mpr hd_sol⟩, rfl⟩
    · -- Define the simultaneous substitution `δ` of equation (2) in `main.tex`.
      let Bd := homColsBelow P d
      have hLb_c_some : ∀ j : Fin Bd.length,
          ∃ lc : Nat, resShift (Bd.get j) (fun i => some (constCol τ i)) = some lc := by
        intro j
        have hj : Bd.get j ∈ homColsBelow P d := List.get_mem _ _
        have ⟨hle_d, _, hne⟩ := mem_homColsBelow.mp hj
        have hle_c : ∀ i, BNat.le (BNat.shift (Bd.get j i) 0) (some (constCol τ i)) := by
          intro i
          simp only [BNat.shift_zero]
          exact BNat.le_trans (hle_d i) (by simp [hd_le_c i])
        rcases exists_resShift_ge hne hle_c with ⟨lc, hlc, _⟩
        exact ⟨lc, hlc⟩
      let δ : Fin (templateUnifier P d).params → Term (Fin τ.params) := fun j =>
        let b := Bd.get j
        let lc := BNat.toNat (resShift b (fun i => some (constCol τ i)))
        Term.ofNormalForm lc (fun p => resShift b (offsetCol τ p))
      have hδ_const : ∀ j : Fin Bd.length,
          some (δ j).constVal = resShift (Bd.get j) (fun i => some (constCol τ i)) := by
        intro j
        rcases hLb_c_some j with ⟨lc, hlc⟩
        have hmono : ∀ p : Fin τ.params,
            BNat.le (resShift (Bd.get j) (offsetCol τ p)) (some lc) := by
          intro p
          rw [← hlc]
          exact resShift_mono (fun i => Term.offset_le_constVal (τ.assign i) p)
        have hcv : (δ j).constVal = lc := by
          dsimp only [δ]
          rw [hlc, BNat.toNat_some]
          exact Term.constVal_ofNormalForm lc _ hmono
        rw [hcv, hlc]
      have hδ_offset : ∀ j : Fin Bd.length, ∀ p : Fin τ.params,
          (δ j).offset p = resShift (Bd.get j) (offsetCol τ p) := by
        intro j p
        dsimp only [δ]
        exact Term.offset_ofNormalForm _ _ p
      refine ⟨δ, fun i => ?_⟩
      rw [Term.equiv_iff_normalForm]
      constructor
      · -- Recover the constant column `c = constCol τ`.
        have hsub := Term.constVal_subst ((templateUnifier P d).assign i) δ
        have hct : ((templateUnifier P d).assign i).constVal = d i := by
          have := congrFun (constCol_templateUnifier P d) i
          exact this
        have hot : ∀ j, ((templateUnifier P d).assign i).offset j = Bd.get j i := by
          intro j
          have := congrFun (offsetCol_templateUnifier P d j) i
          exact this
        have heq_some : some (((templateUnifier P d).assign i).subst δ).constVal = some (constCol τ i) := by
          rw [hsub, hct]
          apply BNat.le_antisymm
          · -- Upper bound: nothing exceeds `constCol τ i`.
            apply BNat.max_le
            · simp [hd_le_c i]
            · apply BNat.finMax_le
              intro j
              rw [hδ_const j, hot j]
              cases hrc : resShift (Bd.get j) (fun k => some (constCol τ k)) with
              | none => simp
              | some lc =>
                rw [BNat.add_comm]
                exact resShift_some_le hrc i
          · -- Lower bound: every piece of `pieces_c` is recovered by `d i` or some `b ∈ Bd`.
            have hrec := hpc_rec i.succ
            simp only [consZero_succ] at hrec
            rw [hrec]
            apply BNat.listMax_le
            intro x hx
            rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
            cases hu0 : u.1 0 with
            | some z =>
              -- Star entry is present: must have `z = 0` and shift `u.2 = 0`, so `d i` supplies it.
              have h0 := hpc_le_c u hu 0
              rw [hu0, consZero_zero, BNat.shift_some, BNat.le_some_some] at h0
              have hu2 : u.2 = 0 := by omega
              rw [hu2, BNat.shift_zero]
              have hle_d : BNat.le (u.1 i.succ) (some (d i)) := by
                have hvm_d : vMax i.succ = some (d i) := by rw [hvMax_eq_consZero]; rfl
                rw [← hvm_d]
                exact BNat.le_listMax (l := allPieces.map (fun v => v i.succ))
                  (List.mem_map.mpr ⟨u.1, List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩), rfl⟩)
              exact BNat.le_trans hle_d (BNat.le_max_left _ _)
            | none =>
              -- Star entry is absent: `b := fun k => u.1 k.succ` is in `Bd` (if nonempty).
              cases hui : u.1 i.succ with
              | none => simp
              | some val =>
                let b : Fin r → BNat := fun k => u.1 k.succ
                have hb_eq : consBot b = u.1 := by
                  funext k
                  refine Fin.cases hu0.symm (fun _ => rfl) k
                have hb_mem : b ∈ Bd := by
                  apply mem_homColsBelow.mpr
                  refine ⟨fun k => ?_, ?_, ⟨i, by simp [b, hui]⟩⟩
                  · have hvm_d : vMax k.succ = some (d k) := by rw [hvMax_eq_consZero]; rfl
                    rw [← hvm_d]
                    exact BNat.le_listMax (l := allPieces.map (fun v => v k.succ))
                      (List.mem_map.mpr ⟨u.1, List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩), rfl⟩)
                  · rw [hb_eq]; exact (hpc_valid u hu).1
                rcases List.get_of_mem hb_mem with ⟨j, hj⟩
                let j' : Fin (templateUnifier P d).params := j
                have hfit : ∀ k, BNat.le (BNat.shift (b k) u.2) (some (constCol τ k)) := by
                  intro k
                  have := hpc_le_c u hu k.succ
                  simpa [b] using this
                rcases exists_resShift_ge ⟨i, by simp [b, hui]⟩ hfit with ⟨lc, hlc, hle_shift⟩
                have hterm : BNat.le (BNat.shift (some val) u.2)
                    (BNat.add (some (δ j').constVal) (((templateUnifier P d).assign i).offset j')) := by
                  rw [hδ_const j', hot j']
                  have hj' : Bd.get j' = b := hj
                  rw [hj', hlc, BNat.add_comm]
                  have hbi : b i = some val := hui
                  rw [hbi]
                  exact BNat.shift_mono (BNat.le_refl _) hle_shift
                exact BNat.le_trans hterm
                  (BNat.le_trans
                    (BNat.le_finMax (fun j0 => BNat.add (some (δ j0).constVal)
                      (((templateUnifier P d).assign i).offset j0)) j')
                    (BNat.le_max_right _ _))
        injection heq_some
      · -- Recover every parameter column `w^p = offsetCol τ p`.
        intro p
        rw [Term.offset_subst]
        have hot : ∀ j, ((templateUnifier P d).assign i).offset j = Bd.get j i := by
          intro j
          exact congrFun (offsetCol_templateUnifier P d j) i
        apply BNat.le_antisymm
        · -- Upper bound: every included shift fits below `offsetCol τ p`.
          apply BNat.finMax_le
          intro j
          rw [hδ_offset j p, hot j]
          cases hrp : resShift (Bd.get j) (offsetCol τ p) with
          | none => simp
          | some lp =>
            rw [BNat.add_comm]
            exact resShift_some_le hrp i
        · -- Lower bound: every piece of `paramPieces p` is recovered by its `b ∈ Bd`.
          have hrec := hpp_rec p i.succ
          simp only [consBot_succ] at hrec
          change BNat.le (offsetCol τ p i) _
          rw [hrec]
          apply BNat.listMax_le
          intro x hx
          rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
          cases hui : u.1 i.succ with
          | none => simp
          | some val =>
            let b : Fin r → BNat := fun k => u.1 k.succ
            have hu0 : u.1 0 = none := (hpp_valid p u hu).2.2.1
            have hb_eq : consBot b = u.1 := by
              funext k
              refine Fin.cases hu0.symm (fun _ => rfl) k
            have hu_in_all : u.1 ∈ allPieces :=
              List.mem_append_right _ (List.mem_flatMap.mpr
                ⟨p, List.mem_finRange p, List.mem_map.mpr ⟨u, hu, rfl⟩⟩)
            have hb_mem : b ∈ Bd := by
              apply mem_homColsBelow.mpr
              refine ⟨fun k => ?_, ?_, ⟨i, by simp [b, hui]⟩⟩
              · have hvm_d : vMax k.succ = some (d k) := by rw [hvMax_eq_consZero]; rfl
                rw [← hvm_d]
                exact BNat.le_listMax (l := allPieces.map (fun v => v k.succ))
                  (List.mem_map.mpr ⟨u.1, hu_in_all, rfl⟩)
              · rw [hb_eq]; exact (hpp_valid p u hu).1
            rcases List.get_of_mem hb_mem with ⟨j, hj⟩
            let j' : Fin (templateUnifier P d).params := j
            have hfit : ∀ k, BNat.le (BNat.shift (b k) u.2) (offsetCol τ p k) := by
              intro k
              have := (hpp_valid p u hu).2.2.2 k.succ
              simpa [b] using this
            rcases exists_resShift_ge ⟨i, by simp [b, hui]⟩ hfit with ⟨lp, hlp, hle_shift⟩
            have hterm : BNat.le (BNat.shift (some val) u.2)
                (BNat.add ((δ j').offset p) (((templateUnifier P d).assign i).offset j')) := by
              rw [hδ_offset j' p, hot j']
              have hj' : Bd.get j' = b := hj
              rw [hj', hlp, BNat.add_comm]
              have hbi : b i = some val := hui
              rw [hbi]
              exact BNat.shift_mono (BNat.le_refl _) hle_shift
            exact BNat.le_trans hterm
              (BNat.le_finMax (fun j0 => BNat.add ((δ j0).offset p)
                (((templateUnifier P d).assign i).offset j0)) j')

/-- **Theorem 3.1**: For every finite system `P` on `r ≤ n` problem variables with all-zero input
bound `K`, `completeFamily P K` is a computable complete family of size at most `(n * K + 1) ^ n`. -/
theorem theorem_3_1_upper_bound {r n K : Nat} (hrn : r ≤ n) {P : System r}
    (hK : AllZeroBound P K) :
    IsCompleteFamily P (completeFamily P K) ∧
    (completeFamily P K).length ≤ (n * K + 1) ^ n :=
  ⟨isCompleteFamily_completeFamily hK, length_completeFamily_le_n hrn P⟩

/-! ### Corollary 3.2: Computable covering test, minimum complete family, and nonunitarity -/

/-- Decidable equality on functions out of `Fin n`. -/
instance instDecidableEqFinFun {n : Nat} {α : Type} [DecidableEq α] : DecidableEq (Fin n → α) :=
  fun f g =>
    if h : (List.finRange n).all (fun i => decide (f i = g i)) then
      isTrue (funext fun i =>
        decide_eq_true_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i)))
    else
      isFalse fun hfg => h (List.all_eq_true.mpr fun i _ => decide_eq_true_eq.mpr (congrFun hfg i))

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hl.2⟩
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    exact hl.1 (hinj b a hfb ▸ hb)

theorem nodup_filter_of_nodup {α : Type} (p : α → Bool) {l : List α} (hl : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.filter_cons]
    cases p a with
    | false => exact ih hl.2
    | true =>
      simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => hl.1 (List.mem_filter.mp hm).1, ih hl.2⟩

/-- If `l1` has no duplicates and every element of `l1` appears in `l2`, then `l1.length ≤ l2.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] (l1 l2 : List α)
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a List.mem_cons_self
    have hxs_sub : ∀ x ∈ xs, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := ih (l2.erase a) hnd.2 hxs_sub
    have herase : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

theorem nodup_length_le_of_image {α β : Type} [DecidableEq α] (l1 : List α) (l2 : List β) (f : β → α)
    (hnd : l1.Nodup) (hsurj : ∀ a ∈ l1, ∃ b ∈ l2, f b = a) :
    l1.length ≤ l2.length := by
  have h := nodup_length_le_of_subset l1 (l2.map f) hnd (fun a ha => by
    rcases hsurj a ha with ⟨b, hb, rfl⟩
    exact List.mem_map.mpr ⟨b, hb, rfl⟩)
  simpa [List.length_map] using h

private theorem nodup_flatMap_disjoint {α β : Type} (l : List α) (f : α → List β)
    (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y ∈ f a, y ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hf a List.mem_cons_self,
      ih hl.2 (fun b hb => hf b (List.mem_cons_of_mem _ hb))
        (fun b hb c hc hbc => hdisj b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc) hbc),
      fun y hy z hz heq => ?_⟩
    subst heq
    rcases List.mem_flatMap.mp hz with ⟨b, hb, hyb⟩
    have hab : a ≠ b := fun h => hl.1 (h ▸ hb)
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hab y hy hyb

theorem nodup_enumNatVectors (r H : Nat) : (enumNatVectors r H).Nodup := by
  induction r with
  | zero => simp [enumNatVectors]
  | succ r ih =>
    simp only [enumNatVectors]
    apply nodup_flatMap_disjoint
    · exact List.nodup_range
    · intro x _
      apply nodup_map_of_inj _ ih
      intro u v huv
      funext i
      have := congrFun huv i.succ
      simpa using this
    · intro x _ y _ hxy v hv1 hv2
      rcases List.mem_map.mp hv1 with ⟨u1, _, rfl⟩
      rcases List.mem_map.mp hv2 with ⟨u2, _, hu2⟩
      have := congrFun hu2 0
      simp only [Fin.cases_zero] at this
      exact hxy this.symm

/-- Covering forces the source constant column to be entrywise `≤` the target constant column. -/
theorem constCol_le_of_covers {r : Nat} {σ τ : Unifier r} (h : Covers σ τ) :
    ∀ i : Fin r, constCol σ i ≤ constCol τ i := by
  rcases h with ⟨δ, hδ⟩
  intro i
  have h1 := ((Term.equiv_iff_normalForm _ _).mp (hδ i)).1
  have h2 := Term.constVal_subst (σ.assign i) δ
  have hle : BNat.le (some (σ.assign i).constVal) (some ((σ.assign i).subst δ).constVal) := by
    rw [h2]
    exact BNat.le_max_left _ _
  rw [h1] at hle
  exact hle

/-- Canonical maximal substitution `δ*` of eq. (2) / Appendix C for testing `Covers σ τ`. -/
def canonicalSubst {r : Nat} (σ τ : Unifier r) : Fin σ.params → Term (Fin τ.params) :=
  fun j =>
    let b := offsetCol σ j
    let lc := BNat.toNat (resShift b (fun i => some (constCol τ i)))
    Term.ofNormalForm lc (fun p => resShift b (offsetCol τ p))

/-- Computable covering test: checks `constCol σ ≤ constCol τ` and whether `σ[δ*] ≡ τ`. -/
def coversTest {r : Nat} (σ τ : Unifier r) : Bool :=
  let δ := canonicalSubst σ τ
  (List.finRange r).all (fun i => decide (constCol σ i ≤ constCol τ i)) &&
  (List.finRange r).all (fun i =>
    decide (((σ.assign i).subst δ).constVal = constCol τ i) &&
    (List.finRange τ.params).all (fun p =>
      decide (((σ.assign i).subst δ).offset p = offsetCol τ p i)))

/-- Appendix C covering test soundness and completeness: when every parameter of `σ` occurs
in at least one row, `Covers σ τ ↔ coversTest σ τ = true`. -/
theorem covers_iff_coversTest {r : Nat} {σ τ : Unifier r}
    (hne : ∀ j : Fin σ.params, ∃ i : Fin r, (offsetCol σ j i).isSome) :
    Covers σ τ ↔ coversTest σ τ = true := by
  constructor
  · intro hcov
    have hc_le : ∀ i : Fin r, constCol σ i ≤ constCol τ i := constCol_le_of_covers hcov
    rcases hcov with ⟨δ, hδ⟩
    let δs := canonicalSubst σ τ
    -- Every parameter `j` has `resShift (offsetCol σ j) (some ∘ constCol τ) = some lc`.
    have hres_c : ∀ j : Fin σ.params,
        ∃ lc : Nat, resShift (offsetCol σ j) (fun i => some (constCol τ i)) = some lc := by
      intro j
      have hfit : ∀ i, BNat.le (BNat.shift (offsetCol σ j i) 0) (some (constCol τ i)) := by
        intro i
        simp only [BNat.shift_zero]
        exact BNat.le_trans (Term.offset_le_constVal (σ.assign i) j) (hc_le i)
      rcases exists_resShift_ge (hne j) hfit with ⟨lc, hlc, _⟩
      exact ⟨lc, hlc⟩
    have hδs_const : ∀ j : Fin σ.params,
        some (δs j).constVal = resShift (offsetCol σ j) (fun i => some (constCol τ i)) := by
      intro j
      rcases hres_c j with ⟨lc, hlc⟩
      have hmono : ∀ p, BNat.le (resShift (offsetCol σ j) (offsetCol τ p)) (some lc) := by
        intro p; rw [← hlc]
        exact resShift_mono (fun i => Term.offset_le_constVal (τ.assign i) p)
      have hcv : (δs j).constVal = lc := by
        dsimp only [δs, canonicalSubst]
        rw [hlc, BNat.toNat_some]
        exact Term.constVal_ofNormalForm lc _ hmono
      rw [hcv, hlc]
    have hδs_off : ∀ j : Fin σ.params, ∀ p : Fin τ.params,
        (δs j).offset p = resShift (offsetCol σ j) (offsetCol τ p) := fun j p =>
      Term.offset_ofNormalForm _ _ p
    -- Compare any witnessing `δ` pointwise below `δs` via `resShift`.
    have hδ_le_const : ∀ j : Fin σ.params, (δ j).constVal ≤ (δs j).constVal := by
      intro j
      have hfit : ∀ i, BNat.le (BNat.shift (offsetCol σ j i) (δ j).constVal) (some (constCol τ i)) := by
        intro i
        have heq := ((Term.equiv_iff_normalForm _ _).mp (hδ i)).1
        have hsub := Term.constVal_subst (σ.assign i) δ
        have h1 : BNat.le (BNat.add (some (δ j).constVal) ((σ.assign i).offset j))
            (some ((σ.assign i).subst δ).constVal) := by
          rw [hsub]
          exact BNat.le_trans
            (BNat.le_finMax (fun j0 => BNat.add (some (δ j0).constVal) ((σ.assign i).offset j0)) j)
            (BNat.le_max_right _ _)
        rw [heq, BNat.add_comm] at h1
        exact h1
      rcases exists_resShift_ge (hne j) hfit with ⟨lc, hlc, hle⟩
      have hcv := hδs_const j
      rw [hlc] at hcv
      injection hcv with hcv'
      omega
    have hδ_le_off : ∀ j : Fin σ.params, ∀ p : Fin τ.params,
        BNat.le ((δ j).offset p) ((δs j).offset p) := by
      intro j p
      cases hjp : (δ j).offset p with
      | none => simp
      | some t =>
        have hfit : ∀ i, BNat.le (BNat.shift (offsetCol σ j i) t) (offsetCol τ p i) := by
          intro i
          have heq := ((Term.equiv_iff_normalForm _ _).mp (hδ i)).2 p
          have hsub := Term.offset_subst (σ.assign i) δ p
          have h1 : BNat.le (BNat.add ((δ j).offset p) ((σ.assign i).offset j))
              (((σ.assign i).subst δ).offset p) := by
            rw [hsub]
            exact BNat.le_finMax (fun j0 => BNat.add ((δ j0).offset p) ((σ.assign i).offset j0)) j
          rw [heq, hjp, BNat.add_comm] at h1
          exact h1
        rcases exists_resShift_ge (hne j) hfit with ⟨lp, hlp, hle⟩
        rw [hδs_off j p, hlp]
        exact hle
    -- Therefore `σ[δs]` is sandwiched between `τ = σ[δ]` and `τ` on every row.
    have hconst_eq : ∀ i : Fin r, ((σ.assign i).subst δs).constVal = constCol τ i := by
      intro i
      have hge : BNat.le (some (constCol τ i)) (some ((σ.assign i).subst δs).constVal) := by
        have heq := ((Term.equiv_iff_normalForm _ _).mp (hδ i)).1
        change BNat.le (some (τ.assign i).constVal) _
        rw [← heq, Term.constVal_subst, Term.constVal_subst]
        exact BNat.max_mono (BNat.le_refl _) (BNat.finMax_mono fun j =>
          BNat.add_mono (by simp [hδ_le_const j]) (BNat.le_refl _))
      have hle : BNat.le (some ((σ.assign i).subst δs).constVal) (some (constCol τ i)) := by
        rw [Term.constVal_subst]
        apply BNat.max_le
        · exact hc_le i
        · apply BNat.finMax_le
          intro j
          rw [hδs_const j]
          cases hrc : resShift (offsetCol σ j) (fun k => some (constCol τ k)) with
          | none => simp
          | some lc => rw [BNat.add_comm]; exact resShift_some_le hrc i
      exact Nat.le_antisymm hle hge
    have hoff_eq : ∀ i : Fin r, ∀ p : Fin τ.params,
        ((σ.assign i).subst δs).offset p = offsetCol τ p i := by
      intro i p
      apply BNat.le_antisymm
      · rw [Term.offset_subst]
        apply BNat.finMax_le
        intro j
        rw [hδs_off j p]
        cases hrp : resShift (offsetCol σ j) (offsetCol τ p) with
        | none => simp
        | some lp => rw [BNat.add_comm]; exact resShift_some_le hrp i
      · have heq := ((Term.equiv_iff_normalForm _ _).mp (hδ i)).2 p
        change BNat.le ((τ.assign i).offset p) _
        rw [← heq, Term.offset_subst, Term.offset_subst]
        exact BNat.finMax_mono fun j => BNat.add_mono (hδ_le_off j p) (BNat.le_refl _)
    unfold coversTest
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    refine ⟨fun i _ => decide_eq_true_eq.mpr (hc_le i), fun i _ => ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨hconst_eq i, fun p _ => decide_eq_true_eq.mpr (hoff_eq i p)⟩
  · intro htest
    unfold coversTest at htest
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at htest
    refine ⟨canonicalSubst σ τ, fun i => ?_⟩
    have hi := htest.2 i (List.mem_finRange i)
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hi
    rw [Term.equiv_iff_normalForm]
    exact ⟨hi.1, fun p => decide_eq_true_eq.mp (hi.2 p (List.mem_finRange p))⟩

theorem templateUnifier_params_nonempty {r : Nat} (P : System r) (d : Fin r → Nat)
    (j : Fin (templateUnifier P d).params) :
    ∃ i : Fin r, (offsetCol (templateUnifier P d) j i).isSome := by
  rw [offsetCol_templateUnifier]
  exact (mem_homColsBelow.mp (List.get_mem _ j)).2.2

/-- Maximum all-zero value over all sides of a finite system `P`. -/
def maxAllZero {r : Nat} : System r → Nat
  | [] => 0
  | eq :: rest => Max.max (Max.max eq.1.constVal eq.2.constVal) (maxAllZero rest)

theorem allZeroBound_maxAllZero {r : Nat} (P : System r) :
    AllZeroBound P (maxAllZero P) := by
  induction P with
  | nil => intro eq heq; cases heq
  | cons eq rest ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · simp only [maxAllZero, Term.constVal]
      exact ⟨by omega, by omega⟩
    · have ⟨h1, h2⟩ := ih e hmem
      simp only [maxAllZero]
      exact ⟨by omega, by omega⟩

/-- Maximal anchors in `[0, r*K]^r` not strictly covered by any other anchor template. -/
def minimalAnchors {r : Nat} (P : System r) (K : Nat) : List (Fin r → Nat) :=
  let A := (enumNatVectors r (r * K)).filter (fun d => decide (SolvesQ (liftSystem P) (consZero d)))
  A.filter fun e => A.all fun d =>
    decide (d = e) || !coversTest (templateUnifier P d) (templateUnifier P e)

/-- Computable minimum complete family for `P` given all-zero bound `K`. -/
def minimumFamilyWithBound {r : Nat} (P : System r) (K : Nat) : List (Unifier r) :=
  (minimalAnchors P K).map (templateUnifier P)

/-- Computable minimum complete family for any finite system `P` (Corollary 3.2). -/
def minimumFamily {r : Nat} (P : System r) : List (Unifier r) :=
  minimumFamilyWithBound P (maxAllZero P)

private def sumFin {r : Nat} (d : Fin r → Nat) : Nat :=
  (List.finRange r).foldr (fun i acc => d i + acc) 0

private theorem sumFin_lt_of_le_ne {r : Nat} {d e : Fin r → Nat}
    (hle : ∀ i, d i ≤ e i) (hne : d ≠ e) :
    sumFin d < sumFin e := by
  have hex : ∃ i : Fin r, d i < e i := by
    apply Classical.byContradiction
    intro hno
    apply hne
    funext i
    have h1 := hle i
    have h2 : ¬ d i < e i := fun h => hno ⟨i, h⟩
    omega
  rcases hex with ⟨i0, hi0⟩
  unfold sumFin
  have hmem : i0 ∈ List.finRange r := List.mem_finRange i0
  have hfold_le : ∀ l : List (Fin r),
      l.foldr (fun i acc => d i + acc) 0 ≤ l.foldr (fun i acc => e i + acc) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a xs ih => simp only [List.foldr_cons]; have := hle a; omega
  generalize List.finRange r = l at hmem ⊢
  induction l with
  | nil => cases hmem
  | cons a xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | hm
    · have := hfold_le xs; omega
    · have := ih hm; have := hle a; omega

theorem length_minimumFamilyWithBound_le {r K : Nat} (P : System r) :
    (minimumFamilyWithBound P K).length ≤ (r * K + 1) ^ r := by
  unfold minimumFamilyWithBound minimalAnchors
  rw [List.length_map]
  calc ((_ : List (Fin r → Nat)).filter _).length
      ≤ ((enumNatVectors r (r * K)).filter _).length := List.length_filter_le _ _
    _ ≤ (enumNatVectors r (r * K)).length := List.length_filter_le _ _
    _ = (r * K + 1) ^ r := length_enumNatVectors r (r * K)

/-- `minimumFamilyWithBound P K` is a minimum-size complete family whenever `AllZeroBound P K`. -/
theorem isMinimumCompleteFamily_minimumFamilyWithBound {r K : Nat} {P : System r}
    (hK : AllZeroBound P K) :
    IsMinimumCompleteFamily P (minimumFamilyWithBound P K) := by
  let A := (enumNatVectors r (r * K)).filter (fun d => decide (SolvesQ (liftSystem P) (consZero d)))
  have hA_nodup : A.Nodup := nodup_filter_of_nodup _ (nodup_enumNatVectors r (r * K))
  have hmin_nodup : (minimalAnchors P K).Nodup := nodup_filter_of_nodup _ hA_nodup
  have hA_sol : ∀ d ∈ A, SolvesQ (liftSystem P) (consZero d) := fun d hd =>
    decide_eq_true_eq.mp (List.mem_filter.mp hd).2
  have hmin_iff : ∀ e, e ∈ minimalAnchors P K ↔
      e ∈ A ∧ ∀ d ∈ A, Covers (templateUnifier P d) (templateUnifier P e) → d = e := by
    intro e
    unfold minimalAnchors
    rw [List.mem_filter, List.all_eq_true]
    constructor
    · rintro ⟨heA, hall⟩
      refine ⟨heA, fun d hdA hcov => ?_⟩
      have htrue := (covers_iff_coversTest (templateUnifier_params_nonempty P d)).mp hcov
      have hbool := hall d hdA
      rw [htrue] at hbool
      simp only [Bool.not_true, Bool.or_false, decide_eq_true_eq] at hbool
      exact hbool
    · rintro ⟨heA, hall⟩
      refine ⟨heA, fun d hdA => ?_⟩
      by_cases hde : d = e
      · simp [hde]
      · have hnotcov : ¬ Covers (templateUnifier P d) (templateUnifier P e) :=
          fun h => hde (hall d hdA h)
        have hfalse : coversTest (templateUnifier P d) (templateUnifier P e) = false := by
          cases ht : coversTest (templateUnifier P d) (templateUnifier P e) with
          | false => rfl
          | true =>
            exact absurd ((covers_iff_coversTest (templateUnifier_params_nonempty P d)).mpr ht) hnotcov
        simp [hfalse]
  -- Every anchor `e ∈ A` is covered by some maximal anchor in `minimalAnchors P K`.
  have hcover_A : ∀ s : Nat, ∀ e ∈ A, sumFin e = s →
      ∃ d ∈ minimalAnchors P K, Covers (templateUnifier P d) (templateUnifier P e) := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro e heA hse
      by_cases hmin : e ∈ minimalAnchors P K
      · exact ⟨e, hmin, Covers.refl _⟩
      · have hnot : ¬ ∀ d ∈ A, Covers (templateUnifier P d) (templateUnifier P e) → d = e :=
          fun hall => hmin ((hmin_iff e).mpr ⟨heA, hall⟩)
        have hex : ∃ d ∈ A, Covers (templateUnifier P d) (templateUnifier P e) ∧ d ≠ e := by
          apply Classical.byContradiction
          intro hno
          apply hnot
          intro d hdA hcov
          apply Classical.byContradiction
          intro hne
          exact hno ⟨d, hdA, hcov, hne⟩
        rcases hex with ⟨d', hd'A, hcov', hne'⟩
        have hle' : ∀ i, d' i ≤ e i := by
          intro i
          have := constCol_le_of_covers hcov' i
          rw [constCol_templateUnifier, constCol_templateUnifier] at this
          exact this
        have hlt : sumFin d' < s := hse ▸ sumFin_lt_of_le_ne hle' hne'
        rcases ih (sumFin d') hlt d' hd'A rfl with ⟨d, hdmin, hcov_d⟩
        exact ⟨d, hdmin, hcov_d.trans hcov'⟩
  have hcomp_full := isCompleteFamily_completeFamily hK
  -- 1. Soundness and completeness of `minimumFamilyWithBound P K`.
  have hcomp_min : IsCompleteFamily P (minimumFamilyWithBound P K) := by
    constructor
    · intro σ hσ
      rcases List.mem_map.mp hσ with ⟨d, hd, rfl⟩
      exact isUnifier_templateUnifier (hA_sol d ((hmin_iff d).mp hd).1)
    · intro τ hτ
      rcases hcomp_full.2 τ hτ with ⟨σ, hσ, hcov_στ⟩
      rcases List.mem_map.mp hσ with ⟨e, heA, rfl⟩
      rcases hcover_A (sumFin e) e heA rfl with ⟨d, hdmin, hcov_de⟩
      exact ⟨templateUnifier P d, List.mem_map.mpr ⟨d, hdmin, rfl⟩, hcov_de.trans hcov_στ⟩
  -- 2. Minimality: every `e ∈ minimalAnchors P K` forces a distinct member `g ∈ G` with `constCol g = e`.
  refine ⟨hcomp_min, fun G hG => ?_⟩
  unfold minimumFamilyWithBound
  rw [List.length_map]
  apply nodup_length_le_of_image (minimalAnchors P K) G constCol hmin_nodup
  intro e hemin
  have ⟨heA, hemax⟩ := (hmin_iff e).mp hemin
  rcases hG.2 (templateUnifier P e) (isUnifier_templateUnifier (hA_sol e heA)) with ⟨g, hgG, hcov_ge⟩
  rcases hcomp_full.2 g (hG.1 g hgG) with ⟨σ, hσ, hcov_σg⟩
  rcases List.mem_map.mp hσ with ⟨d, hdA, rfl⟩
  have hde : d = e := hemax d hdA (hcov_σg.trans hcov_ge)
  rw [hde] at hcov_σg
  have hle1 : ∀ i, constCol g i ≤ e i := by
    intro i
    have := constCol_le_of_covers hcov_ge i
    rw [constCol_templateUnifier] at this
    exact this
  have hle2 : ∀ i, e i ≤ constCol g i := by
    intro i
    have := constCol_le_of_covers hcov_σg i
    rw [constCol_templateUnifier] at this
    exact this
  exact ⟨g, hgG, funext fun i => Nat.le_antisymm (hle1 i) (hle2 i)⟩

/-- **Corollary 3.2 (Computable Minimum Complete Family)**: Every finite system `P` over
`(0, S, max)` admits a computable minimum complete family `minimumFamily P`. -/
theorem corollary_3_2_minimum_family {r : Nat} (P : System r) :
    IsMinimumCompleteFamily P (minimumFamily P) :=
  isMinimumCompleteFamily_minimumFamilyWithBound (allZeroBound_maxAllZero P)

/-- **Corollary 3.2 (Finitarity)**: Every finite system over `(0, S, max)` admits a finite
complete family of unifiers. -/
theorem corollary_3_2_finitary {r : Nat} (P : System r) :
    ∃ F : List (Unifier r), IsCompleteFamily P F :=
  ⟨minimumFamily P, (corollary_3_2_minimum_family P).1⟩

/-- The nonunitarity witness `P₁ = { x + 1 = y ∨ z }` on 3 variables. -/
def systemP1 : System 3 :=
  [(Term.succ (Term.var 0), Term.max (Term.var 1) (Term.var 2))]

theorem solvable_systemP1 : Solvable systemP1 := by
  refine ⟨fun i => match i.val with | 0 => 0 | 1 => 1 | _ => 0, fun eq heq => ?_⟩
  simp only [systemP1, List.mem_singleton] at heq
  subst heq
  decide

/-- **Corollary 3.2 (Nonunitarity)**: `P₁ = { x + 1 = y ∨ z }` has no single-member complete family. -/
theorem nonunitary_P1 : ¬ ∃ σ : Unifier 3, IsCompleteFamily systemP1 [σ] := by
  rintro ⟨σ, hsound, hcomp⟩
  have hσ : IsUnifier systemP1 σ := hsound σ List.mem_cons_self
  let v1 : Fin 3 → Nat := fun i => match i.val with | 0 => 0 | 1 => 1 | _ => 0
  let v2 : Fin 3 → Nat := fun i => match i.val with | 0 => 0 | 1 => 0 | _ => 1
  have hv1 : IsSolution systemP1 v1 := by
    intro eq heq; simp only [systemP1, List.mem_singleton] at heq; subst heq; decide
  have hv2 : IsSolution systemP1 v2 := by
    intro eq heq; simp only [systemP1, List.mem_singleton] at heq; subst heq; decide
  rcases hcomp (groundUnifier v1) (isUnifier_groundUnifier hv1) with ⟨σ1, hσ1, hcov1⟩
  rcases hcomp (groundUnifier v2) (isUnifier_groundUnifier hv2) with ⟨σ2, hσ2, hcov2⟩
  simp only [List.mem_singleton] at hσ1 hσ2
  rw [hσ1] at hcov1
  rw [hσ2] at hcov2
  have hc1 := constCol_le_of_covers hcov1
  have hc2 := constCol_le_of_covers hcov2
  have hgc : ∀ (v : Fin 3 → Nat) (i : Fin 3), constCol (groundUnifier v) i = v i :=
    fun v i => Term.constVal_const (v i)
  have hy0 : constCol σ 1 = 0 := by
    have := hc2 1; rw [hgc] at this; change constCol σ 1 ≤ 0 at this; omega
  have hz0 : constCol σ 2 = 0 := by
    have := hc1 2; rw [hgc] at this; change constCol σ 2 ≤ 0 at this; omega
  have hsol : IsSolution systemP1 (constCol σ) :=
    (isSolution_iff_solvesQ systemP1 (constCol σ)).mpr ((isUnifier_iff_solvesQ systemP1 σ).mp hσ).1
  have heq := hsol (Term.succ (Term.var 0), Term.max (Term.var 1) (Term.var 2)) List.mem_cons_self
  simp only [Term.eval_succ, Term.eval_max, Term.eval_var, hy0, hz0] at heq
  omega

end MaxSucc
