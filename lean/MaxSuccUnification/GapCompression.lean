import MaxSuccUnification.Defs
import MaxSuccUnification.BNat
import MaxSuccUnification.NormalForm

/-!
# Gap Compression (Lemma 2.2) and Lifted Column Test (§2.5)

Formalizes:
- Lemma 2.2 (`gap_compression`): any nonempty solution `v` of a bounded tropical
  linear system `Q` on `N` coordinates with offsets `≤ K` decomposes as a finite
  entrywise maximum of shifted solutions `b + t` with `min b = 0` and `b ≤ (N - 1) * K`.
- Section 2.5 (`liftSystem`, `isUnifier_iff_solvesQ`, `isSolution_iff_solvesQ`):
  lifting a system `P` on `r` problem variables to a tropical system `Q` on `r + 1`
  coordinates (`*` plus `Fin r`).
-/

namespace MaxSucc

abbrev TropSide (N : Nat) := Fin N → BNat
abbrev TropSys (N : Nat) := List (TropSide N × TropSide N)

/-- Evaluate a tropical linear form `max_i (α_i + v_i)`. -/
def evalTrop {N : Nat} (α v : Fin N → BNat) : BNat :=
  BNat.finMax (fun i => BNat.add (α i) (v i))

/-- All offsets in `Q` are at most `K`. -/
def BoundedTropSys {N : Nat} (Q : TropSys N) (K : Nat) : Prop :=
  ∀ eq ∈ Q, (∀ i, BNat.le (eq.1 i) (some K)) ∧ (∀ i, BNat.le (eq.2 i) (some K))

/-- `v` solves every tropical equation in `Q`. -/
def SolvesQ {N : Nat} (Q : TropSys N) (v : Fin N → BNat) : Prop :=
  ∀ eq ∈ Q, evalTrop eq.1 v = evalTrop eq.2 v

instance {N : Nat} (Q : TropSys N) (v : Fin N → BNat) : Decidable (SolvesQ Q v) := by
  unfold SolvesQ
  infer_instance

theorem evalTrop_max {N : Nat} (α u v : Fin N → BNat) :
    evalTrop α (fun i => BNat.max (u i) (v i)) = BNat.max (evalTrop α u) (evalTrop α v) := by
  unfold evalTrop
  rw [← BNat.finMax_max]
  apply BNat.finMax_congr
  intro i
  exact BNat.add_max_right _ _ _

theorem solvesQ_max {N : Nat} {Q : TropSys N} {u v : Fin N → BNat}
    (hu : SolvesQ Q u) (hv : SolvesQ Q v) :
    SolvesQ Q (fun i => BNat.max (u i) (v i)) := by
  intro eq heq
  rw [evalTrop_max, evalTrop_max, hu eq heq, hv eq heq]

theorem evalTrop_listMax {N : Nat} (α : TropSide N) (vs : List (Fin N → BNat)) :
    evalTrop α (fun i => BNat.listMax (vs.map (fun v => v i))) =
      BNat.listMax (vs.map (fun v => evalTrop α v)) := by
  induction vs with
  | nil =>
    simp only [List.map_nil, BNat.listMax_nil]
    unfold evalTrop
    exact BNat.finMax_eq_none_iff.mpr fun _ => BNat.add_none_right _
  | cons v rest ih =>
    simp only [List.map_cons, BNat.listMax_cons]
    rw [evalTrop_max, ih]

theorem solvesQ_listMax {N : Nat} {Q : TropSys N} {vs : List (Fin N → BNat)}
    (h : ∀ v ∈ vs, SolvesQ Q v) :
    SolvesQ Q (fun i => BNat.listMax (vs.map (fun v => v i))) := by
  intro eq heq
  rw [evalTrop_listMax, evalTrop_listMax]
  have hm : vs.map (fun v => evalTrop eq.1 v) = vs.map (fun v => evalTrop eq.2 v) := by
    apply List.map_congr_left
    intro v hv
    exact h v hv eq heq
  rw [hm]

theorem evalTrop_shift {N : Nat} (α v : Fin N → BNat) (t : Nat) :
    evalTrop α (fun i => BNat.shift (v i) t) = BNat.shift (evalTrop α v) t := by
  unfold evalTrop
  rw [BNat.shift_finMax]
  apply BNat.finMax_congr
  intro i
  simp [BNat.shift, BNat.add_assoc]

theorem solvesQ_shift {N : Nat} {Q : TropSys N} {v : Fin N → BNat}
    (hv : SolvesQ Q v) (t : Nat) :
    SolvesQ Q (fun i => BNat.shift (v i) t) := by
  intro eq heq
  rw [evalTrop_shift, evalTrop_shift, hv eq heq]

theorem BNat.shift_inj {x y : BNat} {t : Nat} (h : BNat.shift x t = BNat.shift y t) : x = y := by
  cases x <;> cases y <;> simp_all <;> omega

theorem solvesQ_sub {N : Nat} {Q : TropSys N} {v : Fin N → BNat} {m : Nat}
    (hm : ∀ i x, v i = some x → m ≤ x) (hv : SolvesQ Q v) :
    SolvesQ Q (fun i => (v i).map (· - m)) := by
  intro eq heq
  apply BNat.shift_inj (t := m)
  rw [← evalTrop_shift, ← evalTrop_shift]
  have hfun : (fun i => BNat.shift ((v i).map (· - m)) m) = v := by
    funext i
    cases hvi : v i with
    | none => simp
    | some x =>
      have hmx := hm i x hvi
      simp only [Option.map_some, BNat.shift_some]
      congr 1
      omega
  rw [hfun]
  exact hv eq heq

/-! ### Support count, sum, and gap dichotomy -/

def supportCount {N : Nat} (v : Fin N → BNat) : Nat :=
  ((List.finRange N).filter (fun i => (v i).isSome)).length

def sumPresent {N : Nat} (v : Fin N → BNat) : Nat :=
  ((List.finRange N).map (fun i => BNat.toNat (v i))).foldr (· + ·) 0

def countLe {N : Nat} (v : Fin N → BNat) (B : Nat) : Nat :=
  ((List.finRange N).filter (fun i => match v i with | some x => x ≤ B | none => false)).length

private theorem filter_length_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filter_cons]
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases hp : p a with
    | false =>
      cases q a <;> simp <;> omega
    | true =>
      have hq : q a = true := h a List.mem_cons_self hp
      simp [hq]
      omega

private theorem filter_length_lt_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true)
    (a0 : α) (ha0 : a0 ∈ l) (hp0 : p a0 = false) (hq0 : q a0 = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => cases ha0
  | cons a xs ih =>
    simp only [List.filter_cons]
    simp only [List.mem_cons] at ha0
    have hrest : ∀ x ∈ xs, p x = true → q x = true := fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases ha0 with rfl | hmem
    · simp only [hp0, hq0, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hle := filter_length_le_of_imp xs p q hrest
      omega
    · have hlt := ih hrest hmem
      cases hp : p a with
      | false =>
        cases q a <;> simp <;> omega
      | true =>
        have hq : q a = true := h a List.mem_cons_self hp
        simp [hq]
        omega

private theorem foldr_add_lt {α : Type} (l : List α) (f g : α → Nat)
    (hle : ∀ x ∈ l, f x ≤ g x)
    (a0 : α) (ha0 : a0 ∈ l) (hlt : f a0 < g a0) :
    (l.map f).foldr (· + ·) 0 < (l.map g).foldr (· + ·) 0 := by
  induction l with
  | nil => cases ha0
  | cons a xs ih =>
    simp only [List.map_cons, List.foldr_cons]
    simp only [List.mem_cons] at ha0
    have hle_rest : ∀ x ∈ xs, f x ≤ g x := fun x hx => hle x (List.mem_cons_of_mem _ hx)
    have hsum_le : ∀ l' : List α, (∀ x ∈ l', f x ≤ g x) →
        (l'.map f).foldr (· + ·) 0 ≤ (l'.map g).foldr (· + ·) 0 := by
      intro l' hl'
      induction l' with
      | nil => simp
      | cons b ys ihy =>
        simp only [List.map_cons, List.foldr_cons]
        have hb := hl' b List.mem_cons_self
        have hys := ihy fun x hx => hl' x (List.mem_cons_of_mem _ hx)
        omega
    rcases ha0 with rfl | hmem
    · have := hsum_le xs hle_rest
      omega
    · have := ih hle_rest hmem
      have ha := hle a List.mem_cons_self
      omega

theorem supportCount_le {N : Nat} (v : Fin N → BNat) : supportCount v ≤ N := by
  unfold supportCount
  calc ((List.finRange N).filter _).length
      ≤ (List.finRange N).length := List.length_filter_le _ _
    _ = N := List.length_finRange

theorem exists_min_of_list {α : Type} (l : List α) (f : α → Nat) (hne : l ≠ []) :
    ∃ a ∈ l, ∀ b ∈ l, f a ≤ f b := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, List.mem_cons_self, fun b hb => by simp at hb; subst hb; exact Nat.le_refl _⟩
    | cons y ys =>
      rcases ih (by simp) with ⟨a, ha, hmin⟩
      by_cases hxa : f x ≤ f a
      · refine ⟨x, List.mem_cons_self, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact Nat.le_refl _
        · exact Nat.le_trans hxa (hmin b hb')
      · refine ⟨a, List.mem_cons_of_mem _ ha, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · omega
        · exact hmin b hb'

theorem exists_max_of_list {α : Type} (l : List α) (f : α → Nat) (hne : l ≠ []) :
    ∃ a ∈ l, ∀ b ∈ l, f b ≤ f a := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, List.mem_cons_self, fun b hb => by simp at hb; subst hb; exact Nat.le_refl _⟩
    | cons y ys =>
      rcases ih (by simp) with ⟨a, ha, hmax⟩
      by_cases hxa : f a ≤ f x
      · refine ⟨x, List.mem_cons_self, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax b hb') hxa
      · refine ⟨a, List.mem_cons_of_mem _ ha, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · omega
        · exact hmax b hb'

theorem exists_min_present {N : Nat} (v : Fin N → BNat) (h : ∃ i, (v i).isSome) :
    ∃ i0 m, v i0 = some m ∧ ∀ i x, v i = some x → m ≤ x := by
  let pres := (List.finRange N).filter (fun i => (v i).isSome)
  have hne : pres ≠ [] := by
    rcases h with ⟨i, hi⟩
    intro hemp
    have hmem : i ∈ pres := List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩
    rw [hemp] at hmem
    cases hmem
  rcases exists_min_of_list pres (fun i => BNat.toNat (v i)) hne with ⟨i0, hi0, hmin⟩
  have his : (v i0).isSome = true := (List.mem_filter.mp hi0).2
  cases hvi0 : v i0 with
  | none => simp [hvi0] at his
  | some m =>
    refine ⟨i0, m, hvi0, fun i x hvi => ?_⟩
    have hi_mem : i ∈ pres := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hvi]⟩
    have := hmin i hi_mem
    simpa [hvi0, hvi] using this

theorem countLe_le_supportCount {N : Nat} (v : Fin N → BNat) (B : Nat) :
    countLe v B ≤ supportCount v := by
  apply filter_length_le_of_imp
  intro i _ hi
  cases hvi : v i with
  | none => simp [hvi] at hi
  | some _ => simp

/-- Gap dichotomy: either every entry of `v` is at most `(supportCount v - 1) * K`,
or there is a consecutive gap `L + K < U` between two present values of `v`. -/
theorem gap_dichotomy {N : Nat} (v : Fin N → BNat) (K : Nat)
    (h0 : ∃ i0, v i0 = some 0) :
    (∀ i, BNat.le (v i) (some ((supportCount v - 1) * K))) ∨
    (∃ L U : Nat, L + K < U ∧ (∃ i, v i = some L) ∧ (∃ j, v j = some U) ∧
      (∀ i x, v i = some x → x ≤ L ∨ U ≤ x)) := by
  by_cases hgap : ∃ L U : Nat, L + K < U ∧ (∃ i, v i = some L) ∧ (∃ j, v j = some U) ∧
      (∀ i x, v i = some x → x ≤ L ∨ U ≤ x)
  · exact Or.inr hgap
  · left
    -- Without any gap > K, `countLe v (d * K)` grows by at least 1 each step until reaching `supportCount v`.
    have hstep : ∀ d : Nat, countLe v (d * K) < supportCount v →
        countLe v (d * K) + 1 ≤ countLe v ((d + 1) * K) := by
      intro d hlt
      -- There exists a present entry > d * K.
      have hgt_exists : ∃ j y, v j = some y ∧ d * K < y := by
        apply Classical.byContradiction
        intro hnone
        have hge : supportCount v ≤ countLe v (d * K) := by
          apply filter_length_le_of_imp
          intro i _ hi
          cases hvi : v i with
          | none => simp [hvi] at hi
          | some x =>
            have hle : x ≤ d * K := by
              apply Classical.byContradiction
              intro hgt
              exact hnone ⟨i, x, hvi, by omega⟩
            simp [hle]
        omega
      -- Let `L` be the maximum present value `≤ d * K`.
      let lowList := (List.finRange N).filter (fun i => match v i with | some x => x ≤ d * K | none => false)
      have hlow_ne : lowList ≠ [] := by
        rcases h0 with ⟨i0, hi0⟩
        intro hemp
        have hmem : i0 ∈ lowList := List.mem_filter.mpr ⟨List.mem_finRange i0, by simp [hi0]⟩
        rw [hemp] at hmem
        cases hmem
      rcases exists_max_of_list lowList (fun i => BNat.toNat (v i)) hlow_ne with ⟨iL, hiL, hLmax⟩
      have hiL_cond := (List.mem_filter.mp hiL).2
      cases hvL : v iL with
      | none => simp [hvL] at hiL_cond
      | some L =>
        have hL_le : L ≤ d * K := by simpa [hvL] using hiL_cond
        -- Let `U` be the minimum present value `> d * K`.
        let highList := (List.finRange N).filter (fun i => match v i with | some x => d * K < x | none => false)
        have hhigh_ne : highList ≠ [] := by
          rcases hgt_exists with ⟨j, y, hvj, hgt⟩
          intro hemp
          have hmem : j ∈ highList := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hvj, hgt]⟩
          rw [hemp] at hmem
          cases hmem
        rcases exists_min_of_list highList (fun i => BNat.toNat (v i)) hhigh_ne with ⟨iU, hiU, hUmin⟩
        have hiU_cond := (List.mem_filter.mp hiU).2
        cases hvU : v iU with
        | none => simp [hvU] at hiU_cond
        | some U =>
          have hU_gt : d * K < U := by simpa [hvU] using hiU_cond
          -- Every present entry is `≤ L` or `≥ U`.
          have hsplit : ∀ i x, v i = some x → x ≤ L ∨ U ≤ x := by
            intro i x hvi
            by_cases hx : x ≤ d * K
            · left
              have hm : i ∈ lowList := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hvi, hx]⟩
              have := hLmax i hm
              simpa [hvL, hvi] using this
            · right
              have hgt : d * K < x := by omega
              have hm : i ∈ highList := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hvi, hgt]⟩
              have := hUmin i hm
              simpa [hvU, hvi] using this
          -- Since there is no gap > K, we must have U ≤ L + K ≤ (d + 1) * K.
          have hU_le : U ≤ (d + 1) * K := by
            have hnotgt : ¬ L + K < U := fun h => hgap ⟨L, U, h, ⟨iL, hvL⟩, ⟨iU, hvU⟩, hsplit⟩
            have : (d + 1) * K = d * K + K := Nat.succ_mul d K
            omega
          -- Therefore `iU` is newly counted in `countLe v ((d + 1) * K)`.
          have hlt' : countLe v (d * K) < countLe v ((d + 1) * K) := by
            refine filter_length_lt_of_imp (List.finRange N) _ _ ?_ iU (List.mem_finRange iU) ?_ ?_
            · intro i _ hi
              cases hvi : v i with
              | none => simp [hvi] at hi
              | some x =>
                have hx : x ≤ d * K := by simpa [hvi] using hi
                have hdk : d * K ≤ (d + 1) * K := Nat.mul_le_mul_right K (Nat.le_succ d)
                simp [Nat.le_trans hx hdk]
            · simp only [hvU, decide_eq_false_iff_not]; omega
            · simp only [hvU, decide_eq_true_eq]; exact hU_le
          omega
    -- By induction on `d`, `countLe v (d * K) ≥ min (d + 1) (supportCount v)`.
    have hcount_ge : ∀ d : Nat, d + 1 ≤ countLe v (d * K) ∨ countLe v (d * K) = supportCount v := by
      intro d
      induction d with
      | zero =>
        left
        rcases h0 with ⟨i0, hi0⟩
        have hmem : i0 ∈ (List.finRange N).filter (fun i => match v i with | some x => x ≤ 0 * K | none => false) :=
          List.mem_filter.mpr ⟨List.mem_finRange i0, by simp [hi0]⟩
        unfold countLe
        cases hfl : (List.finRange N).filter (fun i => match v i with | some x => x ≤ 0 * K | none => false) with
        | nil => rw [hfl] at hmem; cases hmem
        | cons _ _ => simp
      | succ d ih =>
        rcases ih with hge | heq
        · by_cases hlt : countLe v (d * K) < supportCount v
          · left
            have := hstep d hlt
            omega
          · right
            have hle1 := countLe_le_supportCount v ((d + 1) * K)
            have hle2 : countLe v (d * K) ≤ countLe v ((d + 1) * K) := by
              apply filter_length_le_of_imp
              intro i _ hi
              cases hvi : v i with
              | none => simp [hvi] at hi
              | some x =>
                have hx : x ≤ d * K := by simpa [hvi] using hi
                have hdk : d * K ≤ (d + 1) * K := Nat.mul_le_mul_right K (Nat.le_succ d)
                simp [Nat.le_trans hx hdk]
            omega
        · right
          have hle1 := countLe_le_supportCount v ((d + 1) * K)
          have hle2 : countLe v (d * K) ≤ countLe v ((d + 1) * K) := by
            apply filter_length_le_of_imp
            intro i _ hi
            cases hvi : v i with
            | none => simp [hvi] at hi
            | some x =>
              have hx : x ≤ d * K := by simpa [hvi] using hi
              have hdk : d * K ≤ (d + 1) * K := Nat.mul_le_mul_right K (Nat.le_succ d)
              simp [Nat.le_trans hx hdk]
          omega
    -- Apply at `d = supportCount v - 1`.
    have hs_pos : 1 ≤ supportCount v := by
      rcases h0 with ⟨i0, hi0⟩
      have hmem : i0 ∈ (List.finRange N).filter (fun i => (v i).isSome) :=
        List.mem_filter.mpr ⟨List.mem_finRange i0, by simp [hi0]⟩
      unfold supportCount
      cases hfl : (List.finRange N).filter (fun i => (v i).isSome) with
      | nil => rw [hfl] at hmem; cases hmem
      | cons _ _ => simp
    have hfull : countLe v ((supportCount v - 1) * K) = supportCount v := by
      have hle := countLe_le_supportCount v ((supportCount v - 1) * K)
      rcases hcount_ge (supportCount v - 1) with hge | heq
      · omega
      · exact heq
    intro i
    cases hvi : v i with
    | none => simp
    | some x =>
      simp only [BNat.le_some_some]
      apply Classical.byContradiction
      intro hgt
      have hlt : countLe v ((supportCount v - 1) * K) < supportCount v := by
        refine filter_length_lt_of_imp (List.finRange N) _ _ ?_ i (List.mem_finRange i) ?_ ?_
        · intro j _ hj
          cases hvj : v j with
          | none => simp [hvj] at hj
          | some _ => simp
        · simp only [hvi, decide_eq_false_iff_not]; exact hgt
        · simp [hvi]
      omega

/-! ### Lemma 2.2: Compressing a gap -/

private theorem evalTrop_split_upper {N : Nat} {α v : Fin N → BNat} {K L U : Nat}
    (hα : ∀ i, BNat.le (α i) (some K))
    (hLU : L + K < U)
    (hsplit : ∀ i x, v i = some x → x ≤ L ∨ U ≤ x) :
    let q : Fin N → BNat := fun i => match v i with | some x => if U ≤ x then some x else none | none => none
    let v' : Fin N → BNat := fun i => match v i with | some x => if U ≤ x then some (x - (U - L - K)) else some x | none => none
    (evalTrop α q = match evalTrop α v with | some m => if U ≤ m then some m else none | none => none) ∧
    (evalTrop α v' = match evalTrop α v with | some m => if U ≤ m then some (m - (U - L - K)) else some m | none => none) := by
  intro q v'
  -- Helper: evaluate whether any term is in the upper group.
  cases hm : evalTrop α v with
  | none =>
    have hall_none : ∀ i, BNat.add (α i) (v i) = none := BNat.finMax_eq_none_iff.mp hm
    constructor
    · apply BNat.finMax_eq_none_iff.mpr
      intro i
      have hi := hall_none i
      cases hαi : α i <;> cases hvi : v i <;> simp_all [q]
    · apply BNat.finMax_eq_none_iff.mpr
      intro i
      have hi := hall_none i
      cases hαi : α i <;> cases hvi : v i <;> simp_all [v']
  | some m =>
    by_cases hUm : U ≤ m
    · -- Upper terms determine the maximum.
      simp only [hUm, ↓reduceIte]
      rcases BNat.exists_eq_finMax_of_some hm with ⟨i0, hi0⟩
      -- `i0` must be an upper term (since lower terms give at most `L + K < U ≤ m`).
      have hi0_upper : ∃ a x, α i0 = some a ∧ v i0 = some x ∧ U ≤ x ∧ a + x = m := by
        cases hα0 : α i0 with
        | none => simp [hα0] at hi0
        | some a =>
          cases hv0 : v i0 with
          | none => simp [hα0, hv0] at hi0
          | some x =>
            rw [hα0, hv0, BNat.add_some_some] at hi0
            injection hi0 with hax
            have haK : a ≤ K := by simpa [hα0] using hα i0
            rcases hsplit i0 x hv0 with hxL | hxU
            · omega
            · exact ⟨a, x, rfl, rfl, hxU, hax⟩
      rcases hi0_upper with ⟨a0, x0, hα0, hv0, hx0U, hax0⟩
      constructor
      · apply BNat.le_antisymm
        · apply BNat.finMax_le
          intro i
          have hle_m : BNat.le (BNat.add (α i) (v i)) (some m) := by
            rw [← hm]; exact BNat.le_finMax (fun j => BNat.add (α j) (v j)) i
          have hqi : BNat.le (q i) (v i) := by
            cases hvi : v i with
            | none => simp [q, hvi]
            | some x => by_cases hx : U ≤ x <;> simp [q, hvi, hx]
          exact BNat.le_trans (BNat.add_mono (BNat.le_refl _) hqi) hle_m
        · have hterm : BNat.add (α i0) (q i0) = some m := by
            simp [q, hα0, hv0, hx0U, hax0]
          rw [← hterm]
          exact BNat.le_finMax (fun j => BNat.add (α j) (q j)) i0
      · apply BNat.le_antisymm
        · apply BNat.finMax_le
          intro i
          cases hαi : α i with
          | none => simp
          | some a =>
            cases hvi : v i with
            | none => simp [v', hvi]
            | some x =>
              have haK : a ≤ K := by simpa [hαi] using hα i
              have hax_le : a + x ≤ m := by
                have hle_m : BNat.le (BNat.add (α i) (v i)) (some m) := by
                  rw [← hm]; exact BNat.le_finMax (fun j => BNat.add (α j) (v j)) i
                simpa [hαi, hvi] using hle_m
              by_cases hxU : U ≤ x
              · simp only [v', hvi, hxU, ↓reduceIte, BNat.add_some_some, BNat.le_some_some]
                omega
              · rcases hsplit i x hvi with hxL | hxU'
                · simp only [v', hvi, hxU, ↓reduceIte, BNat.add_some_some, BNat.le_some_some]
                  omega
                · exact absurd hxU' hxU
        · have hterm : BNat.add (α i0) (v' i0) = some (m - (U - L - K)) := by
            simp only [v', hα0, hv0, hx0U, ↓reduceIte, BNat.add_some_some]
            congr 1
            omega
          rw [← hterm]
          exact BNat.le_finMax (fun j => BNat.add (α j) (v' j)) i0
    · -- No upper term appears in `α` (because any upper term would give `≥ U > m`).
      simp only [hUm, ↓reduceIte]
      have hno_upper : ∀ i a x, α i = some a → v i = some x → ¬ U ≤ x := by
        intro i a x hαi hvi hxU
        have hle_m : BNat.le (BNat.add (α i) (v i)) (some m) := by
          rw [← hm]; exact BNat.le_finMax (fun j => BNat.add (α j) (v j)) i
        simp only [hαi, hvi, BNat.add_some_some, BNat.le_some_some] at hle_m
        omega
      constructor
      · apply BNat.finMax_eq_none_iff.mpr
        intro i
        cases hαi : α i with
        | none => simp
        | some a =>
          cases hvi : v i with
          | none => simp [q, hvi]
          | some x =>
            have hnu := hno_upper i a x hαi hvi
            simp [q, hvi, hnu]
      · rw [← hm]
        apply BNat.finMax_congr
        intro i
        cases hαi : α i with
        | none => simp
        | some a =>
          cases hvi : v i with
          | none => simp [v', hvi]
          | some x =>
            have hnu := hno_upper i a x hαi hvi
            simp [v', hvi, hnu]

/-- Core recursive form of Lemma 2.2 on a vector whose minimum present entry is `0`. -/
private theorem gap_compression_zero {N : Nat} {Q : TropSys N} {K : Nat}
    (hQ : BoundedTropSys Q K) :
    ∀ s : Nat, ∀ sum : Nat, ∀ v : Fin N → BNat,
      supportCount v = s →
      sumPresent v = sum →
      SolvesQ Q v →
      (∃ i0, v i0 = some 0) →
      ∃ pieces : List ((Fin N → BNat) × Nat),
        (∀ p ∈ pieces, SolvesQ Q p.1 ∧ (∃ i, p.1 i = some 0) ∧
          (∀ i, BNat.le (p.1 i) (some ((N - 1) * K)))) ∧
        (∀ i, v i = BNat.listMax (pieces.map (fun p => BNat.shift (p.1 i) p.2))) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih_s =>
    intro sum
    induction sum using Nat.strongRecOn with
    | ind sum ih_sum =>
      intro v hs hsum hsol h0
      rcases gap_dichotomy v K h0 with hbounded | ⟨L, U, hLU, ⟨iL, hvL⟩, ⟨iU, hvU⟩, hsplit⟩
      · -- Base case: no gap > K, single piece `(v, 0)`.
        refine ⟨[(v, 0)], ?_, ?_⟩
        · intro p hp
          simp only [List.mem_singleton] at hp
          subst hp
          refine ⟨hsol, h0, fun i => ?_⟩
          have hleN : (supportCount v - 1) * K ≤ (N - 1) * K :=
            Nat.mul_le_mul_right K (Nat.sub_le_sub_right (supportCount_le v) 1)
          exact BNat.le_trans (hbounded i) (by simp [hleN])
        · intro i
          simp
      · -- Recursive split into `q` (fewer present entries) and `v'` (same support, smaller sum).
        let q : Fin N → BNat := fun i =>
          match v i with | some x => if U ≤ x then some x else none | none => none
        let v' : Fin N → BNat := fun i =>
          match v i with | some x => if U ≤ x then some (x - (U - L - K)) else some x | none => none
        have hq_sol : SolvesQ Q q := by
          intro eq heq
          have h1 := evalTrop_split_upper (hQ eq heq).1 hLU hsplit
          have h2 := evalTrop_split_upper (hQ eq heq).2 hLU hsplit
          rw [h1.1, h2.1, hsol eq heq]
        have hv'_sol : SolvesQ Q v' := by
          intro eq heq
          have h1 := evalTrop_split_upper (hQ eq heq).1 hLU hsplit
          have h2 := evalTrop_split_upper (hQ eq heq).2 hLU hsplit
          rw [h1.2, h2.2, hsol eq heq]
        have hmax_eq : ∀ i, v i = BNat.max (q i) (v' i) := by
          intro i
          cases hvi : v i with
          | none => simp [q, v', hvi]
          | some x =>
            by_cases hxU : U ≤ x
            · simp only [q, v', hvi, hxU, ↓reduceIte, BNat.max_some_some]
              congr 1; omega
            · simp [q, v', hvi, hxU]
        -- Shift `q` down by its minimum present entry `mq` so it has a 0 entry.
        have hq_pres : ∃ i, (q i).isSome := ⟨iU, by simp [q, hvU]⟩
        rcases exists_min_present q hq_pres with ⟨iq0, mq, hq0, hq_min⟩
        let q0 : Fin N → BNat := fun i => (q i).map (· - mq)
        have hq0_sol : SolvesQ Q q0 := solvesQ_sub hq_min hq_sol
        have hq0_zero : ∃ i, q0 i = some 0 := ⟨iq0, by simp [q0, hq0]⟩
        have hq0_supp_lt : supportCount q0 < s := by
          rw [← hs]
          refine filter_length_lt_of_imp (List.finRange N) _ _ ?_ iL (List.mem_finRange iL) ?_ ?_
          · intro i _ hi
            cases hvi : v i with
            | none => simp [q0, q, hvi] at hi
            | some _ => simp
          · have hnotU : ¬ U ≤ L := by omega
            simp [q0, q, hvL, hnotU]
          · simp [hvL]
        rcases ih_s (supportCount q0) hq0_supp_lt (sumPresent q0) q0 rfl rfl hq0_sol hq0_zero with
          ⟨pq, hpq_valid, hpq_rec⟩
        -- `v'` has the same support count, still has a 0 entry, and strictly smaller sum.
        have hv'_zero : ∃ i, v' i = some 0 := by
          rcases h0 with ⟨i0, hi0⟩
          have hnotU : ¬ U ≤ 0 := by omega
          exact ⟨i0, by simp [v', hi0, hnotU]⟩
        have hv'_supp : supportCount v' = s := by
          rw [← hs]
          unfold supportCount
          congr 1
          apply List.filter_congr
          intro i _
          cases hvi : v i with
          | none => simp [v', hvi]
          | some x => by_cases hxU : U ≤ x <;> simp [v', hvi, hxU]
        have hv'_sum_lt : sumPresent v' < sum := by
          rw [← hsum]
          unfold sumPresent
          refine foldr_add_lt (List.finRange N) _ _ ?_ iU (List.mem_finRange iU) ?_
          · intro i _
            cases hvi : v i with
            | none => simp [v', hvi]
            | some x => by_cases hxU : U ≤ x <;> simp [v', hvi, hxU] <;> omega
          · simp only [v', hvU, Nat.le_refl, ↓reduceIte, BNat.toNat_some]
            omega
        rcases ih_sum (sumPresent v') hv'_sum_lt v' hv'_supp rfl hv'_sol hv'_zero with
          ⟨pv', hpv'_valid, hpv'_rec⟩
        -- Combine pieces: shift `pq` shifts by `+ mq`, keep `pv'`.
        let pieces := pq.map (fun p => (p.1, p.2 + mq)) ++ pv'
        refine ⟨pieces, ?_, ?_⟩
        · intro p hp
          simp only [pieces, List.mem_append, List.mem_map] at hp
          rcases hp with ⟨p0, hp0, rfl⟩ | hp'
          · exact hpq_valid p0 hp0
          · exact hpv'_valid p hp'
        · intro i
          rw [hmax_eq i]
          simp only [pieces, List.map_append, BNat.listMax_append, List.map_map]
          have hq_rec_i : q i = BNat.listMax (pq.map (fun p => BNat.shift (p.1 i) (p.2 + mq))) := by
            have hqi_shift : q i = BNat.shift (q0 i) mq := by
              cases hqi : q i with
              | none => simp [q0, hqi]
              | some x =>
                have hmx := hq_min i x hqi
                simp only [q0, hqi, Option.map_some, BNat.shift_some]
                congr 1; omega
            rw [hqi_shift, hpq_rec i, BNat.shift_listMax, List.map_map]
            congr 1
            apply List.map_congr_left
            intro p _
            exact BNat.shift_add (p.1 i) p.2 mq
          dsimp only [Function.comp_def]
          rw [← hq_rec_i, ← hpv'_rec i]

/-- Lemma 2.2 (Compressing a gap). -/
theorem gap_compression {N : Nat} {Q : TropSys N} {K : Nat}
    (hQ : BoundedTropSys Q K) {v : Fin N → BNat} (hv : SolvesQ Q v)
    (hne : ∃ i, (v i).isSome) :
    ∃ pieces : List ((Fin N → BNat) × Nat),
      (∀ p ∈ pieces, SolvesQ Q p.1 ∧ (∃ i, p.1 i = some 0) ∧
        (∀ i, BNat.le (p.1 i) (some ((N - 1) * K)))) ∧
      (∀ i, v i = BNat.listMax (pieces.map (fun p => BNat.shift (p.1 i) p.2))) := by
  rcases exists_min_present v hne with ⟨i0, m, hvi0, hmin⟩
  let v0 : Fin N → BNat := fun i => (v i).map (· - m)
  have hv0_sol : SolvesQ Q v0 := solvesQ_sub hmin hv
  have hv0_zero : ∃ i, v0 i = some 0 := ⟨i0, by simp [v0, hvi0]⟩
  rcases gap_compression_zero hQ (supportCount v0) (sumPresent v0) v0 rfl rfl hv0_sol hv0_zero with
    ⟨pieces0, hvalid, hrec⟩
  refine ⟨pieces0.map (fun p => (p.1, p.2 + m)), ?_, ?_⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩
    exact hvalid p0 hp0
  · intro i
    have hvi_shift : v i = BNat.shift (v0 i) m := by
      cases hvi : v i with
      | none => simp [v0, hvi]
      | some x =>
        have hmx := hmin i x hvi
        simp only [v0, hvi, Option.map_some, BNat.shift_some]
        congr 1; omega
    rw [hvi_shift, hrec i, BNat.shift_listMax, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    exact BNat.shift_add (p.1 i) p.2 m

/-! ### Section 2.5: Testing the constants and the offsets -/

/-- Prepend coordinate `* = 0` to a constant vector `c : Fin r → Nat`. -/
def consZero {r : Nat} (c : Fin r → Nat) : Fin (r + 1) → BNat :=
  Fin.cases (some 0) (fun i => some (c i))

/-- Prepend coordinate `* = ⊥` to an offset column `b : Fin r → BNat`. -/
def consBot {r : Nat} (b : Fin r → BNat) : Fin (r + 1) → BNat :=
  Fin.cases none b

/-- Lift a term side `t` on `Fin r` to a tropical linear form on `Fin (r + 1)`. -/
def liftSide {r : Nat} (t : Term (Fin r)) : TropSide (r + 1) :=
  Fin.cases (some t.constVal) (fun i => t.offset i)

/-- Lift a system `P` on `Fin r` to its tropical system `Q` on `Fin (r + 1)`. -/
def liftSystem {r : Nat} (P : System r) : TropSys (r + 1) :=
  P.map (fun eq => (liftSide eq.1, liftSide eq.2))

@[simp] theorem consZero_zero {r : Nat} (c : Fin r → Nat) : consZero c 0 = some 0 := rfl
@[simp] theorem consZero_succ {r : Nat} (c : Fin r → Nat) (i : Fin r) :
    consZero c i.succ = some (c i) := rfl
@[simp] theorem consBot_zero {r : Nat} (b : Fin r → BNat) : consBot b 0 = none := rfl
@[simp] theorem consBot_succ {r : Nat} (b : Fin r → BNat) (i : Fin r) :
    consBot b i.succ = b i := rfl
@[simp] theorem liftSide_zero {r : Nat} (t : Term (Fin r)) :
    liftSide t 0 = some t.constVal := rfl
@[simp] theorem liftSide_succ {r : Nat} (t : Term (Fin r)) (i : Fin r) :
    liftSide t i.succ = t.offset i := rfl

theorem boundedTropSys_liftSystem {r K : Nat} {P : System r} (hK : AllZeroBound P K) :
    BoundedTropSys (liftSystem P) K := by
  intro eq heq
  rcases List.mem_map.mp heq with ⟨peq, hpeq, rfl⟩
  have ⟨h1, h2⟩ := hK peq hpeq
  constructor
  · intro i
    refine Fin.cases ?_ ?_ i
    · simp only [liftSide_zero, BNat.le_some_some]; exact h1
    · intro j
      exact BNat.le_trans (Term.offset_le_constVal peq.1 j) (by simp [Term.constVal, h1])
  · intro i
    refine Fin.cases ?_ ?_ i
    · simp only [liftSide_zero, BNat.le_some_some]; exact h2
    · intro j
      exact BNat.le_trans (Term.offset_le_constVal peq.2 j) (by simp [Term.constVal, h2])

theorem evalTrop_liftSide_consZero {r : Nat} (t : Term (Fin r)) (c : Fin r → Nat) :
    evalTrop (liftSide t) (consZero c) = some (t.eval c) := by
  unfold evalTrop
  rw [BNat.finMax_succ, liftSide_zero, consZero_zero, BNat.add_zero_right, Term.eval_eq_normalForm]
  congr 1
  apply BNat.finMax_congr
  intro i
  rw [liftSide_succ, consZero_succ, BNat.add_comm]

theorem evalTrop_liftSide_consBot {r : Nat} (t : Term (Fin r)) (w : Fin r → BNat) :
    evalTrop (liftSide t) (consBot w) =
      BNat.finMax (fun i => BNat.add (w i) (t.offset i)) := by
  unfold evalTrop
  rw [BNat.finMax_succ, liftSide_zero, consBot_zero, BNat.add_none_right, BNat.max_none_left]
  apply BNat.finMax_congr
  intro i
  rw [liftSide_succ, consBot_succ, BNat.add_comm]

/-- Section 2.5: `d ∈ ℕ^r` is a numerical solution of `P` iff `(0, d)` solves `Q`. -/
theorem isSolution_iff_solvesQ {r : Nat} (P : System r) (d : Fin r → Nat) :
    IsSolution P d ↔ SolvesQ (liftSystem P) (consZero d) := by
  constructor
  · intro hd eq heq
    rcases List.mem_map.mp heq with ⟨peq, hpeq, rfl⟩
    rw [evalTrop_liftSide_consZero, evalTrop_liftSide_consZero, hd peq hpeq]
  · intro hQ peq hpeq
    have h := hQ (liftSide peq.1, liftSide peq.2) (List.mem_map.mpr ⟨peq, hpeq, rfl⟩)
    rw [evalTrop_liftSide_consZero, evalTrop_liftSide_consZero] at h
    injection h

/-- Constant column of a unifier `σ`. -/
def constCol {r : Nat} (σ : Unifier r) : Fin r → Nat :=
  fun i => (σ.assign i).constVal

/-- Parameter column `w^p` of a unifier `σ`. -/
def offsetCol {r : Nat} (σ : Unifier r) (p : Fin σ.params) : Fin r → BNat :=
  fun i => (σ.assign i).offset p

/-- Section 2.5: `σ` is a unifier of `P` iff `(0, c)` and every `(⊥, w^p)` solve `Q`. -/
theorem isUnifier_iff_solvesQ {r : Nat} (P : System r) (σ : Unifier r) :
    IsUnifier P σ ↔
      SolvesQ (liftSystem P) (consZero (constCol σ)) ∧
      ∀ p : Fin σ.params, SolvesQ (liftSystem P) (consBot (offsetCol σ p)) := by
  constructor
  · intro hσ
    constructor
    · intro eq heq
      rcases List.mem_map.mp heq with ⟨peq, hpeq, rfl⟩
      have heqv := (Term.equiv_iff_normalForm _ _).mp (hσ peq hpeq)
      have hc1 := Term.constVal_subst peq.1 σ.assign
      have hc2 := Term.constVal_subst peq.2 σ.assign
      rw [evalTrop_liftSide_consZero, evalTrop_liftSide_consZero]
      have hl1 : some (peq.1.eval (constCol σ)) = some (peq.1.subst σ.assign).constVal := by
        rw [hc1, Term.eval_eq_normalForm]; rfl
      have hl2 : some (peq.2.eval (constCol σ)) = some (peq.2.subst σ.assign).constVal := by
        rw [hc2, Term.eval_eq_normalForm]; rfl
      rw [hl1, hl2, heqv.1]
    · intro p eq heq
      rcases List.mem_map.mp heq with ⟨peq, hpeq, rfl⟩
      have heqv := (Term.equiv_iff_normalForm _ _).mp (hσ peq hpeq)
      rw [evalTrop_liftSide_consBot, evalTrop_liftSide_consBot]
      unfold offsetCol
      rw [← Term.offset_subst peq.1 σ.assign p, ← Term.offset_subst peq.2 σ.assign p]
      exact heqv.2 p
  · rintro ⟨hc, ho⟩ peq hpeq
    rw [Term.equiv_iff_normalForm]
    constructor
    · have h := hc (liftSide peq.1, liftSide peq.2) (List.mem_map.mpr ⟨peq, hpeq, rfl⟩)
      rw [evalTrop_liftSide_consZero, evalTrop_liftSide_consZero] at h
      have hl1 : some (peq.1.eval (constCol σ)) = some (peq.1.subst σ.assign).constVal := by
        rw [Term.constVal_subst, Term.eval_eq_normalForm]; rfl
      have hl2 : some (peq.2.eval (constCol σ)) = some (peq.2.subst σ.assign).constVal := by
        rw [Term.constVal_subst, Term.eval_eq_normalForm]; rfl
      rw [hl1, hl2] at h
      injection h
    · intro p
      have h := ho p (liftSide peq.1, liftSide peq.2) (List.mem_map.mpr ⟨peq, hpeq, rfl⟩)
      rw [evalTrop_liftSide_consBot, evalTrop_liftSide_consBot] at h
      rw [Term.offset_subst, Term.offset_subst]
      exact h

end MaxSucc
