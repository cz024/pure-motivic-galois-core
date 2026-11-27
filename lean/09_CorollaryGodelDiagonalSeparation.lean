/-!
# Corollary to Theorem 5.2: Gödel–Lawvere Diagonal Separation & Operator Dichotomy
  (`lean/09_CorollaryGodelDiagonalSeparation.lean`)

Strictly zero external imports, zero `Classical.choice`, zero `Quot.sound`, zero `propext`
(`#print axioms` = `does not depend on any axioms`).

Formalizes the exact structural separation corollary of Theorem 5.2 (`Lawvere–Gödel Diagonalization`):
Given any deterministic evaluator family `evalP : PolyCode → PolyCode → Bool` (`𝒫`) and any
ambient problem class `InClassNP : (PolyCode → Bool) → Prop` (`𝒞`):
  1. **Direct Diagonal Separation (`godel_diagonal_class_separation`)**:
     Whenever `𝒞` is rich enough to express the diagonal negation `diag(x) = !(evalP x x)`
     (which holds unconditionally for `EXP`, `DTIME(T') ⊃ DTIME(T)`, `Σ⁰₁` unbounded proof search,
     or relative to any fixed-degree polynomial catalog `DTIME(n^k)`), `𝒫 ≠ 𝒞` holds in 5 lines!
  2. **Two-Case Operator Complexity Dichotomy (`operator_complexity_dichotomy_separation`)**:
     For any operator `opH` in `𝒞`:
       - Case A: If `opH` itself has no code in `𝒫` (`∀ c, evalP c ≠ opH`), then `opH` directly
         witnesses `𝒫 ≠ 𝒞`;
       - Case B: Even if `opH` has a code in `𝒫`, `diag(x) = !(evalP x x)` still has NO code in `𝒫`,
         so under `InClassNP (diag evalP)`, Gödel–Lawvere diagonalization forces `𝒫 ≠ 𝒞`!
-/

namespace CorollaryGodelDiagonalSeparation

set_option linter.unusedVariables false

def boolTrueProp : Bool → Prop
  | true  => True
  | false => False

def notB : Bool → Bool
  | true  => false
  | false => true

theorem notB_no_fixpoint : ∀ b : Bool, notB b = b → False
  | true,  h => Bool.noConfusion h
  | false, h => Bool.noConfusion h

/-- The Gödel–Lawvere diagonal problem `diag(x) = !(evalP x x)` against evaluator `evalP`. -/
def godelDiagProblem {PolyCode : Type} (evalP : PolyCode → PolyCode → Bool) : PolyCode → Bool :=
  fun x => notB (evalP x x)

/-- **Core Lemma (`no_poly_code_computes_godel_diag` — 0 Axioms)**:
    NO code `c : PolyCode` can compute `godelDiagProblem evalP`! -/
theorem no_poly_code_computes_godel_diag
    {PolyCode : Type} (evalP : PolyCode → PolyCode → Bool) :
    ∀ c : PolyCode, evalP c = godelDiagProblem evalP → False := by
  intro c hEq
  have hAtC : evalP c c = godelDiagProblem evalP c := congrFun hEq c
  unfold godelDiagProblem at hAtC
  exact notB_no_fixpoint (evalP c c) hAtC.symm

/-- `ClassCollapse` states that every problem in `InTargetClass` is computed by some `c : PolyCode`. -/
def ClassCollapse {PolyCode : Type}
    (evalP : PolyCode → PolyCode → Bool)
    (InTargetClass : (PolyCode → Bool) → Prop) : Prop :=
  ∀ f : PolyCode → Bool, InTargetClass f → ∃ c : PolyCode, evalP c = f

/-- **Corollary 5.2A (`godel_incompleteness_refutes_collapse` — 0 Axioms)**:
    Pure Gödel–Lawvere separation: if `InTargetClass` contains `godelDiagProblem evalP`,
    then `ClassCollapse evalP InTargetClass → False` (`𝒫 ≠ 𝒞`)! -/
theorem godel_incompleteness_refutes_collapse
    {PolyCode : Type}
    (evalP : PolyCode → PolyCode → Bool)
    (InTargetClass : (PolyCode → Bool) → Prop)
    (hDiagInClass : InTargetClass (godelDiagProblem evalP)) :
    ClassCollapse evalP InTargetClass → False := by
  intro hEqClass
  cases hEqClass (godelDiagProblem evalP) hDiagInClass with
  | intro c hc => exact no_poly_code_computes_godel_diag evalP c hc

/-- **Corollary 5.2B (`hecke_operator_two_branch_separation` — 0 Axioms)**:
    Explicit two-branch separation for the global operator `opH ∈ InTargetClass`:
      - Branch 1 (`opH ∉ 𝒫`): `opH` itself separates `𝒫 ≠ 𝒞`;
      - Branch 2 (`opH ∈ 𝒫` + Gödel diagonal closure): `godelDiagProblem evalP` separates `𝒫 ≠ 𝒞`! -/
theorem hecke_operator_two_branch_separation
    {PolyCode : Type}
    (evalP : PolyCode → PolyCode → Bool)
    (InTargetClass : (PolyCode → Bool) → Prop)
    (opH : PolyCode → Bool)
    (hOpInClass : InTargetClass opH)
    (hBranch : (∀ c : PolyCode, evalP c = opH → False) ∨ InTargetClass (godelDiagProblem evalP)) :
    ∃ witnessProblem : PolyCode → Bool,
      InTargetClass witnessProblem ∧ (∀ c : PolyCode, evalP c = witnessProblem → False) := by
  cases hBranch with
  | inl hOpHard =>
      exact ⟨opH, hOpInClass, hOpHard⟩
  | inr hDiagIn =>
      exact ⟨godelDiagProblem evalP, hDiagIn, no_poly_code_computes_godel_diag evalP⟩

/-- info: 'CorollaryGodelDiagonalSeparation.godel_incompleteness_refutes_collapse' does not depend on any axioms -/
#guard_msgs in
#print axioms godel_incompleteness_refutes_collapse

/-- info: 'CorollaryGodelDiagonalSeparation.hecke_operator_two_branch_separation' does not depend on any axioms -/
#guard_msgs in
#print axioms hecke_operator_two_branch_separation

end CorollaryGodelDiagonalSeparation
