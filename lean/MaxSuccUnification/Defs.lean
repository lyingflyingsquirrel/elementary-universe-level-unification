/-!
# Core Definitions for Max–Successor Unification (§2.1–§2.2)

Pure Lean 4 formalization of the syntax, valuation semantics, semantic equivalence,
substitutions, unifiers, restricted covering preorder, and complete families from
`main.tex` (Sections 2.1–2.2).
-/

namespace MaxSucc

/-- Terms over `0`, successor `S`, and binary maximum `∨` on variable set `α`. -/
inductive Term (α : Type) where
  | zero : Term α
  | var : α → Term α
  | succ : Term α → Term α
  | max : Term α → Term α → Term α
  deriving DecidableEq, Repr

namespace Term

/-- Evaluate a term under a valuation `v : α → Nat`. -/
def eval {α : Type} (v : α → Nat) : Term α → Nat
  | .zero => 0
  | .var a => v a
  | .succ t => t.eval v + 1
  | .max t u => Max.max (t.eval v) (u.eval v)

/-- Apply successor `k` times (`t + k`). -/
def addK {α : Type} (t : Term α) : Nat → Term α
  | 0 => t
  | k + 1 => .succ (t.addK k)

/-- The ground constant term `0 + k`. -/
def const {α : Type} (k : Nat) : Term α := Term.zero.addK k

@[simp] theorem eval_zero {α : Type} (v : α → Nat) :
    (Term.zero : Term α).eval v = 0 := rfl

@[simp] theorem eval_var {α : Type} (v : α → Nat) (a : α) :
    (Term.var a).eval v = v a := rfl

@[simp] theorem eval_succ {α : Type} (v : α → Nat) (t : Term α) :
    (Term.succ t).eval v = t.eval v + 1 := rfl

@[simp] theorem eval_max {α : Type} (v : α → Nat) (t u : Term α) :
    (Term.max t u).eval v = Max.max (t.eval v) (u.eval v) := rfl

@[simp] theorem eval_addK {α : Type} (v : α → Nat) (t : Term α) (k : Nat) :
    (t.addK k).eval v = t.eval v + k := by
  induction k with
  | zero => simp [addK]
  | succ k ih => simp [addK, ih, Nat.add_assoc]

@[simp] theorem eval_const {α : Type} (v : α → Nat) (k : Nat) :
    (Term.const k : Term α).eval v = k := by
  simp [const]

/-- Simultaneous substitution `t[σ]`. -/
def subst {α β : Type} (σ : α → Term β) : Term α → Term β
  | .zero => .zero
  | .var a => σ a
  | .succ t => .succ (t.subst σ)
  | .max t u => .max (t.subst σ) (u.subst σ)

@[simp] theorem eval_subst {α β : Type} (σ : α → Term β) (v : β → Nat) (t : Term α) :
    (t.subst σ).eval v = t.eval (fun a => (σ a).eval v) := by
  induction t with
  | zero => rfl
  | var a => rfl
  | succ t ih => simp [subst, ih]
  | max t u iht ihu => simp [subst, iht, ihu]

theorem subst_comp {α β γ : Type} (σ : α → Term β) (δ : β → Term γ) (t : Term α) :
    (t.subst σ).subst δ = t.subst (fun a => (σ a).subst δ) := by
  induction t with
  | zero => rfl
  | var a => rfl
  | succ t ih => simp [subst, ih]
  | max t u iht ihu => simp [subst, iht, ihu]

/-- Semantic equivalence `t ≡ u`: equal value at every valuation. -/
def Equiv {α : Type} (t u : Term α) : Prop :=
  ∀ v : α → Nat, t.eval v = u.eval v

/-- Pointwise semantic order `t ≤ u` at every valuation. -/
def Le {α : Type} (t u : Term α) : Prop :=
  ∀ v : α → Nat, t.eval v ≤ u.eval v

theorem Equiv.refl {α : Type} (t : Term α) : t.Equiv t := fun _ => rfl

theorem Equiv.symm {α : Type} {t u : Term α} (h : t.Equiv u) : u.Equiv t :=
  fun v => (h v).symm

theorem Equiv.trans {α : Type} {t u w : Term α} (h1 : t.Equiv u) (h2 : u.Equiv w) :
    t.Equiv w := fun v => (h1 v).trans (h2 v)

theorem equiv_iff_le {α : Type} (t u : Term α) :
    t.Equiv u ↔ t.Le u ∧ u.Le t := by
  constructor
  · intro h
    exact ⟨fun v => Nat.le_of_eq (h v), fun v => Nat.le_of_eq (h v).symm⟩
  · rintro ⟨h1, h2⟩ v
    exact Nat.le_antisymm (h1 v) (h2 v)

theorem subst_congr {α β : Type} {σ τ : α → Term β} (h : ∀ a, (σ a).Equiv (τ a))
    (t : Term α) : (t.subst σ).Equiv (t.subst τ) := by
  intro v
  simp only [eval_subst]
  have hfun : (fun a => (σ a).eval v) = (fun a => (τ a).eval v) := funext fun a => h a v
  rw [hfun]

theorem subst_equiv {α β : Type} {t u : Term α} (h : t.Equiv u) (σ : α → Term β) :
    (t.subst σ).Equiv (u.subst σ) := by
  intro v
  simp only [eval_subst]
  exact h (fun a => (σ a).eval v)

end Term

/-- An equation `t = u` on `r` problem variables `Fin r`. -/
abbrev Equation (r : Nat) := Term (Fin r) × Term (Fin r)

/-- A finite system of equations on `r` problem variables. -/
abbrev System (r : Nat) := List (Equation r)

/-- Inequality shorthand `t ≤ u`, encoded as `t ∨ u = u`. -/
def leEq {r : Nat} (t u : Term (Fin r)) : Equation r := (Term.max t u, u)

/-- A numerical solution `v : Fin r → Nat` of `P`. -/
def IsSolution {r : Nat} (P : System r) (v : Fin r → Nat) : Prop :=
  ∀ eq ∈ P, eq.1.eval v = eq.2.eval v

/-- A system is solvable if it has a numerical solution. -/
def Solvable {r : Nat} (P : System r) : Prop :=
  ∃ v : Fin r → Nat, IsSolution P v

/-- Every side of every equation in `P` evaluates to at most `K` at the zero valuation. -/
def AllZeroBound {r : Nat} (P : System r) (K : Nat) : Prop :=
  ∀ eq ∈ P, eq.1.eval (fun _ => 0) ≤ K ∧ eq.2.eval (fun _ => 0) ≤ K

/-- A substitution on `Fin r` with a finite parameter set `Fin params`. -/
structure Unifier (r : Nat) where
  params : Nat
  assign : Fin r → Term (Fin params)

/-- `σ` is a unifier of `P` if `t[σ] ≡ u[σ]` for every equation `(t, u)` in `P`. -/
def IsUnifier {r : Nat} (P : System r) (σ : Unifier r) : Prop :=
  ∀ eq ∈ P, (eq.1.subst σ.assign).Equiv (eq.2.subst σ.assign)

/-- A ground unifier built from a numerical solution `v`. -/
def groundUnifier {r : Nat} (v : Fin r → Nat) : Unifier r where
  params := 0
  assign := fun i => Term.const (v i)

theorem isUnifier_groundUnifier {r : Nat} {P : System r} {v : Fin r → Nat}
    (hv : IsSolution P v) : IsUnifier P (groundUnifier v) := by
  intro eq heq w
  rw [Term.eval_subst, Term.eval_subst]
  have hfun : (fun a => ((groundUnifier v).assign a).eval w) = v := by
    funext a
    exact Term.eval_const w (v a)
  rw [hfun]
  exact hv eq heq

/-- Restricted covering preorder: `σ` covers `τ` via one simultaneous substitution `δ`. -/
def Covers {r : Nat} (σ τ : Unifier r) : Prop :=
  ∃ δ : Fin σ.params → Term (Fin τ.params),
    ∀ i : Fin r, ((σ.assign i).subst δ).Equiv (τ.assign i)

theorem Covers.refl {r : Nat} (σ : Unifier r) : Covers σ σ := by
  refine ⟨fun p => Term.var p, fun i v => ?_⟩
  simp [Term.eval_subst]

theorem Covers.trans {r : Nat} {σ τ ρ : Unifier r}
    (h1 : Covers σ τ) (h2 : Covers τ ρ) : Covers σ ρ := by
  rcases h1 with ⟨δ1, hδ1⟩
  rcases h2 with ⟨δ2, hδ2⟩
  refine ⟨fun p => (δ1 p).subst δ2, fun i => ?_⟩
  rw [← Term.subst_comp]
  exact (Term.subst_equiv (hδ1 i) δ2).trans (hδ2 i)

/-- A finite complete family of unifiers for `P`. -/
def IsCompleteFamily {r : Nat} (P : System r) (F : List (Unifier r)) : Prop :=
  (∀ σ ∈ F, IsUnifier P σ) ∧
  (∀ τ : Unifier r, IsUnifier P τ → ∃ σ ∈ F, Covers σ τ)

/-- A finite complete family of minimum possible cardinality for `P`. -/
def IsMinimumCompleteFamily {r : Nat} (P : System r) (F : List (Unifier r)) : Prop :=
  IsCompleteFamily P F ∧ ∀ G : List (Unifier r), IsCompleteFamily P G → F.length ≤ G.length

end MaxSucc
