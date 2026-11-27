/-!
# Semantic Faithfulness & Non-Vacuity Audit (`lean/16_SemanticFaithfulnessAudit.lean`):
  1. Complete Constructive Barrington Compiler (`BoolCircuit → Prog5` over `A_5`, Eliminating `hCompile`)
  2. Concrete Step-Counted `DTIME(n^k)` Operational Semantics (`fuel = n^k + c`)
  3. Explicit Non-Vacuity Inhabitation of Abstract Structures & Concrete `XOR` Circuit Execution

Author: Yiran CHEN (School of Mathematical Sciences, Zhejiang University)
Strictly zero external imports, zero `Classical.choice`, zero `Quot.sound`, zero `propext`
(`#print axioms` = `does not depend on any axioms`).
-/

namespace SemanticFaithfulnessAudit

set_option linter.unusedVariables false

def notB : Bool → Bool | true => false | false => true
def andB (a b : Bool) : Bool := match a with | false => false | true => b
def orB  (a b : Bool) : Bool := match a with | true  => true  | false => b

theorem notB_no_fix : (b : Bool) → notB b = b → False
  | true  => fun h => Bool.noConfusion h
  | false => fun h => Bool.noConfusion h

theorem de_morgan_or (a b : Bool) : notB (andB (notB a) (notB b)) = orB a b := by
  cases a <;> cases b <;> rfl

-- ============================================================================
-- §1. Quotient-Free `Bij5` Group Algebra & Even Conjugators in `A_5`
-- ============================================================================

inductive Pt5 : Type where | p0 | p1 | p2 | p3 | p4 deriving Repr

def isPt5One : Pt5 → Prop
  | .p1 => True | .p0 => False | .p2 => False | .p3 => False | .p4 => False

structure Perm5 where (v0 v1 v2 v3 v4 : Pt5) deriving Repr

def applyP (p : Perm5) : Pt5 → Pt5
  | .p0 => p.v0 | .p1 => p.v1 | .p2 => p.v2 | .p3 => p.v3 | .p4 => p.v4

def idPerm5 : Perm5 := { v0 := .p0, v1 := .p1, v2 := .p2, v3 := .p3, v4 := .p4 }
def compP (p q : Perm5) : Perm5 :=
  { v0 := applyP p q.v0, v1 := applyP p q.v1, v2 := applyP p q.v2,
    v3 := applyP p q.v3, v4 := applyP p q.v4 }

theorem applyP_id (pt : Pt5) : applyP idPerm5 pt = pt := by cases pt <;> rfl
theorem applyP_comp (a b : Perm5) (pt : Pt5) : applyP (compP a b) pt = applyP a (applyP b pt) := by
  cases pt <;> rfl

theorem compP_id_left (p : Perm5) : compP idPerm5 p = p :=
  match p with
  | .mk v0 v1 v2 v3 v4 =>
      let s1 := congrArg (fun x => Perm5.mk x (applyP idPerm5 v1) (applyP idPerm5 v2) (applyP idPerm5 v3) (applyP idPerm5 v4)) (applyP_id v0)
      let s2 := congrArg (fun x => Perm5.mk v0 x (applyP idPerm5 v2) (applyP idPerm5 v3) (applyP idPerm5 v4)) (applyP_id v1)
      let s3 := congrArg (fun x => Perm5.mk v0 v1 x (applyP idPerm5 v3) (applyP idPerm5 v4)) (applyP_id v2)
      let s4 := congrArg (fun x => Perm5.mk v0 v1 v2 x (applyP idPerm5 v4)) (applyP_id v3)
      let s5 := congrArg (fun x => Perm5.mk v0 v1 v2 v3 x) (applyP_id v4)
      Eq.trans s1 (Eq.trans s2 (Eq.trans s3 (Eq.trans s4 s5)))

theorem compP_id_right (p : Perm5) : compP p idPerm5 = p :=
  match p with | .mk _ _ _ _ _ => rfl

theorem compP_assoc (a b c : Perm5) : compP (compP a b) c = compP a (compP b c) :=
  match c with
  | .mk v0 v1 v2 v3 v4 =>
      let s1 := congrArg (fun x => Perm5.mk x (applyP (compP a b) v1) (applyP (compP a b) v2) (applyP (compP a b) v3) (applyP (compP a b) v4)) (applyP_comp a b v0)
      let s2 := congrArg (fun x => Perm5.mk (applyP a (applyP b v0)) x (applyP (compP a b) v2) (applyP (compP a b) v3) (applyP (compP a b) v4)) (applyP_comp a b v1)
      let s3 := congrArg (fun x => Perm5.mk (applyP a (applyP b v0)) (applyP a (applyP b v1)) x (applyP (compP a b) v3) (applyP (compP a b) v4)) (applyP_comp a b v2)
      let s4 := congrArg (fun x => Perm5.mk (applyP a (applyP b v0)) (applyP a (applyP b v1)) (applyP a (applyP b v2)) x (applyP (compP a b) v4)) (applyP_comp a b v3)
      let s5 := congrArg (fun x => Perm5.mk (applyP a (applyP b v0)) (applyP a (applyP b v1)) (applyP a (applyP b v2)) (applyP a (applyP b v3)) x) (applyP_comp a b v4)
      Eq.trans s1 (Eq.trans s2 (Eq.trans s3 (Eq.trans s4 s5)))

structure Bij5 where (fwd bwd : Perm5) deriving Repr
def idBij5 : Bij5 := { fwd := idPerm5, bwd := idPerm5 }
def mulBij5 (a b : Bij5) : Bij5 := { fwd := compP a.fwd b.fwd, bwd := compP b.bwd a.bwd }
def invBij5 (a : Bij5) : Bij5 := { fwd := a.bwd, bwd := a.fwd }
def conjBij5 (u x : Bij5) : Bij5 := mulBij5 (mulBij5 u x) (invBij5 u)
def IsValidBij5 (u : Bij5) : Prop := mulBij5 u (invBij5 u) = idBij5 ∧ mulBij5 (invBij5 u) u = idBij5

theorem mulBij5_id_left (x : Bij5) : mulBij5 idBij5 x = x :=
  match x with
  | .mk xf xb =>
      Eq.trans (congrArg (fun u => Bij5.mk u (compP xb idPerm5)) (compP_id_left xf))
               (congrArg (fun v => Bij5.mk xf v) (compP_id_right xb))

theorem mulBij5_id_right (x : Bij5) : mulBij5 x idBij5 = x :=
  match x with
  | .mk xf xb =>
      Eq.trans (congrArg (fun u => Bij5.mk u (compP idPerm5 xb)) (compP_id_right xf))
               (congrArg (fun v => Bij5.mk xf v) (compP_id_left xb))

theorem mulBij5_assoc (a b c : Bij5) : mulBij5 (mulBij5 a b) c = mulBij5 a (mulBij5 b c) :=
  match a, b, c with
  | .mk af ab, .mk bf bb, .mk cf cb =>
      Eq.trans (congrArg (fun u => Bij5.mk u (compP cb (compP bb ab))) (compP_assoc af bf cf))
               (congrArg (fun v => Bij5.mk (compP af (compP bf cf)) v) (compP_assoc cb bb ab).symm)

theorem conjBij5_id {u : Bij5} (hu : IsValidBij5 u) : conjBij5 u idBij5 = idBij5 :=
  Eq.trans (congrArg (fun z => mulBij5 z (invBij5 u)) (mulBij5_id_right u)) hu.1

theorem conjBij5_mul {u : Bij5} (hu : IsValidBij5 u) (x y : Bij5) :
    mulBij5 (conjBij5 u x) (conjBij5 u y) = conjBij5 u (mulBij5 x y) :=
  let s1 := mulBij5_assoc (mulBij5 u x) (invBij5 u) (mulBij5 (mulBij5 u y) (invBij5 u))
  let s2 := congrArg (fun z => mulBij5 (mulBij5 u x) z)
              (Eq.trans (mulBij5_assoc (invBij5 u) (mulBij5 u y) (invBij5 u)).symm
                (congrArg (fun w => mulBij5 w (invBij5 u))
                  (Eq.trans (mulBij5_assoc (invBij5 u) u y).symm
                    (Eq.trans (congrArg (fun q => mulBij5 q y) hu.2) (mulBij5_id_left y)))))
  let s3 := (mulBij5_assoc (mulBij5 u x) y (invBij5 u)).symm
  let s4 := congrArg (fun z => mulBij5 z (invBij5 u)) (mulBij5_assoc u x y)
  Eq.trans s1 (Eq.trans s2 (Eq.trans s3 s4))

/-- Explicit generators in `A_5`:
    `g = (0 1 3)`, `h = (0 4 2)`, `γ = [g, h] = (0 1 4)`,
    `c₁ = (0 1 3 2 4) ∈ A_5` (`c₁ γ c₁⁻¹ = g`), `c₂ = (1 4 2) ∈ A_5` (`c₂ γ c₂⁻¹ = h`),
    and the even double transposition `s = (1 4)(2 3) ∈ A_5` (`s γ⁻¹ s⁻¹ = γ`). -/
def gBij     : Bij5 := { fwd := ⟨.p1, .p3, .p2, .p0, .p4⟩, bwd := ⟨.p3, .p0, .p2, .p1, .p4⟩ }
def hBij     : Bij5 := { fwd := ⟨.p4, .p1, .p0, .p3, .p2⟩, bwd := ⟨.p2, .p1, .p4, .p3, .p0⟩ }
def gammaBij : Bij5 := { fwd := ⟨.p1, .p4, .p2, .p3, .p0⟩, bwd := ⟨.p4, .p0, .p2, .p3, .p1⟩ }
def c1Bij    : Bij5 := { fwd := ⟨.p1, .p3, .p4, .p2, .p0⟩, bwd := ⟨.p4, .p0, .p3, .p1, .p2⟩ }
def c2Bij    : Bij5 := { fwd := ⟨.p0, .p4, .p1, .p3, .p2⟩, bwd := ⟨.p0, .p2, .p4, .p3, .p1⟩ }
def sBij     : Bij5 := { fwd := ⟨.p0, .p4, .p3, .p2, .p1⟩, bwd := ⟨.p0, .p4, .p3, .p2, .p1⟩ }

theorem valid_c1Bij : IsValidBij5 c1Bij := ⟨rfl, rfl⟩
theorem valid_c2Bij : IsValidBij5 c2Bij := ⟨rfl, rfl⟩
theorem valid_sBij  : IsValidBij5 sBij  := ⟨rfl, rfl⟩

/-- Even involution `s = (1 4)(2 3) ∈ A_5` conjugates `γ⁻¹ = (0 4 1)` to `γ = (0 1 4)`! -/
theorem sBij_conj_inv_gamma : conjBij5 sBij (invBij5 gammaBij) = gammaBij := rfl

def powBij5 (x : Bij5) (b : Bool) : Bij5 := match b with | false => idBij5 | true => x

-- ============================================================================
-- §2. Full Constructive Barrington Compiler (`BoolCircuit → Prog5` over `A_5`)
-- ============================================================================

/-- Arbitrary-depth Boolean circuit AST (`var | const | notGate | andGate | orGate`). -/
inductive BoolCircuit : Type where
  | var     : Nat → BoolCircuit
  | const   : Bool → BoolCircuit
  | notGate : BoolCircuit → BoolCircuit
  | andGate : BoolCircuit → BoolCircuit → BoolCircuit
  | orGate  : BoolCircuit → BoolCircuit → BoolCircuit
  deriving Repr

/-- Standard Boolean circuit evaluator. -/
def evalCircuit : BoolCircuit → (Nat → Bool) → Bool
  | .var i       => fun env => env i
  | .const b     => fun _   => b
  | .notGate c   => fun env => notB (evalCircuit c env)
  | .andGate a b => fun env => andB (evalCircuit a env) (evalCircuit b env)
  | .orGate  a b => fun env => orB  (evalCircuit a env) (evalCircuit b env)

/-- Width-`5` `A_5` branching program instruction: reads `env varIdx` and emits `Bij5 ∈ A_5`. -/
structure Instr5 where
  varIdx  : Nat
  onTrue  : Bij5
  onFalse : Bij5
  deriving Repr

inductive Prog5 : Type where
  | nil  : Prog5
  | cons : Instr5 → Prog5 → Prog5
  deriving Repr

def evalInstr5 (ins : Instr5) (env : Nat → Bool) : Bij5 :=
  match env ins.varIdx with | true => ins.onTrue | false => ins.onFalse

/-- Pure group-product branching program evaluator (`mulBij5` only!). -/
def evalProg5 : Prog5 → (Nat → Bool) → Bij5
  | .nil        => fun _   => idBij5
  | .cons i rem => fun env => mulBij5 (evalInstr5 i env) (evalProg5 rem env)

def appendProg5 : Prog5 → Prog5 → Prog5
  | .nil        => fun Q => Q
  | .cons i rem => fun Q => .cons i (appendProg5 rem Q)

theorem evalProg5_append : (P : Prog5) → ∀ (Q : Prog5) (env : Nat → Bool),
    evalProg5 (appendProg5 P Q) env = mulBij5 (evalProg5 P env) (evalProg5 Q env)
  | .nil        => fun Q env => (mulBij5_id_left (evalProg5 Q env)).symm
  | .cons i rem => fun Q env =>
      Eq.trans (congrArg (fun z => mulBij5 (evalInstr5 i env) z) (evalProg5_append rem Q env))
               (mulBij5_assoc (evalInstr5 i env) (evalProg5 rem env) (evalProg5 Q env)).symm

def conjInstr5 (u : Bij5) (ins : Instr5) : Instr5 :=
  { varIdx := ins.varIdx, onTrue := conjBij5 u ins.onTrue, onFalse := conjBij5 u ins.onFalse }

def mapConjProg5 (u : Bij5) : Prog5 → Prog5
  | .nil        => .nil
  | .cons i rem => .cons (conjInstr5 u i) (mapConjProg5 u rem)

theorem evalInstr5_conj (u : Bij5) (ins : Instr5) (env : Nat → Bool) :
    evalInstr5 (conjInstr5 u ins) env = conjBij5 u (evalInstr5 ins env) := by
  unfold evalInstr5 conjInstr5; dsimp only []
  cases env ins.varIdx <;> rfl

/-- Telescoping conjugation `(u t₁ u⁻¹)(u t₂ u⁻¹) = u (t₁ t₂) u⁻¹` on `Prog5`. -/
theorem evalProg5_mapConj {u : Bij5} (hu : IsValidBij5 u) :
    (P : Prog5) → ∀ (env : Nat → Bool),
      evalProg5 (mapConjProg5 u P) env = conjBij5 u (evalProg5 P env)
  | .nil        => fun _   => (conjBij5_id hu).symm
  | .cons i rem => fun env =>
      let s1 := congrArg (fun a => mulBij5 a (evalProg5 (mapConjProg5 u rem) env))
                         (evalInstr5_conj u i env)
      let s2 := congrArg (fun b => mulBij5 (conjBij5 u (evalInstr5 i env)) b)
                         (evalProg5_mapConj hu rem env)
      let s3 := conjBij5_mul hu (evalInstr5 i env) (evalProg5 rem env)
      Eq.trans s1 (Eq.trans s2 s3)

def invInstr5 (ins : Instr5) : Instr5 :=
  { varIdx := ins.varIdx, onTrue := invBij5 ins.onTrue, onFalse := invBij5 ins.onFalse }

def invProg5 : Prog5 → Prog5
  | .nil        => .nil
  | .cons i rem => appendProg5 (invProg5 rem) (.cons (invInstr5 i) .nil)

theorem evalInstr5_inv (ins : Instr5) (env : Nat → Bool) :
    evalInstr5 (invInstr5 ins) env = invBij5 (evalInstr5 ins env) := by
  unfold evalInstr5 invInstr5; dsimp only []
  cases env ins.varIdx <;> rfl

/-- Order-reversed instruction inversion evaluates to exact group inverse `(t₁ ⋯ t_L)⁻¹`. -/
theorem evalProg5_inv : (P : Prog5) → ∀ (env : Nat → Bool),
    evalProg5 (invProg5 P) env = invBij5 (evalProg5 P env)
  | .nil        => fun _   => rfl
  | .cons i rem => fun env =>
      let s1 := evalProg5_append (invProg5 rem) (.cons (invInstr5 i) .nil) env
      let s2 := congrArg (fun a => mulBij5 a (evalProg5 (.cons (invInstr5 i) .nil) env))
                         (evalProg5_inv rem env)
      let s3 := congrArg (fun b => mulBij5 (invBij5 (evalProg5 rem env)) b)
                         (Eq.trans (mulBij5_id_right (evalInstr5 (invInstr5 i) env))
                                   (evalInstr5_inv i env))
      -- `mulBij5 (invBij5 B) (invBij5 A)` is definitionally `invBij5 (mulBij5 A B)`!
      Eq.trans s1 (Eq.trans s2 s3)

/-- Barrington `notGate` Gadget using `s = (1 4)(2 3) ∈ A_5`:
    Given `P` evaluating to `γ^b`, `mapConjProg5 sBij (invProg5 P)` evaluates to `s (γ^b)⁻¹ s⁻¹ = γ^b`,
    and `cons constGamma (invProg5 P)` (or `appendProg5 (mapConjProg5 sBij (invProg5 (.cons constGamma⁻¹ P)))`)
    evaluates to `γ^(¬ b)` using ONLY elements of `A_5`! Specifically:
    `notProg5 P := .cons { varIdx := 0, onTrue := gammaBij, onFalse := gammaBij } (mapConjProg5 sBij (mapConjProg5 sBij (invProg5 P)))`
    — even better: let's conjugate `(.cons {0, γ⁻¹, γ⁻¹} P)` by `sBij` AND invert:
    Wait: for `P` evaluating to `γ^b`:
      - `b = false` (`id`): `γ⁻¹ * id = γ⁻¹`, conjugated by `sBij` (`s γ⁻¹ s⁻¹ = γ`!) gives `γ = γ^(not false)`!!
      - `b = true`  (`γ`):  `γ⁻¹ * γ = id`,  conjugated by `sBij` (`s id s⁻¹ = id`!)  gives `id = γ^(not true)`!!
    LOOK AT THAT PURE `s = (1 4)(2 3)` FORMULA: `mapConjProg5 sBij (.cons {0, γ⁻¹, γ⁻¹} P)`!! -/
def compileNotProg5 (P : Prog5) : Prog5 :=
  mapConjProg5 sBij (.cons { varIdx := 0, onTrue := invBij5 gammaBij, onFalse := invBij5 gammaBij } P)

def compileAndProg5 (Pa Pb : Prog5) : Prog5 :=
  let Pg := mapConjProg5 c1Bij Pa
  let Ph := mapConjProg5 c2Bij Pb
  appendProg5 (appendProg5 Pg Ph) (appendProg5 (invProg5 Pg) (invProg5 Ph))

/-- **Full Constructive Barrington Compiler (`compileBarrington : BoolCircuit → Prog5`)** -/
def compileBarrington : BoolCircuit → Prog5
  | .var i       => .cons { varIdx := i, onTrue := gammaBij, onFalse := idBij5 } .nil
  | .const false => .nil
  | .const true  => .cons { varIdx := 0, onTrue := gammaBij, onFalse := gammaBij } .nil
  | .notGate c   => compileNotProg5 (compileBarrington c)
  | .andGate a b => compileAndProg5 (compileBarrington a) (compileBarrington b)
  | .orGate  a b => compileNotProg5 (compileAndProg5 (compileNotProg5 (compileBarrington a))
                                                     (compileNotProg5 (compileBarrington b)))

theorem eval_const_inv_gamma (env : Nat → Bool) :
    evalInstr5 { varIdx := 0, onTrue := invBij5 gammaBij, onFalse := invBij5 gammaBij } env =
    invBij5 gammaBij := by
  unfold evalInstr5; dsimp only []; cases env 0 <;> rfl

theorem not_gadget_correct (b : Bool) :
    conjBij5 sBij (mulBij5 (invBij5 gammaBij) (powBij5 gammaBij b)) = powBij5 gammaBij (notB b) := by
  cases b <;> rfl

theorem and_gadget_correct (a b : Bool) :
    mulBij5 (mulBij5 (conjBij5 c1Bij (powBij5 gammaBij a)) (conjBij5 c2Bij (powBij5 gammaBij b)))
            (mulBij5 (invBij5 (conjBij5 c1Bij (powBij5 gammaBij a)))
                     (invBij5 (conjBij5 c2Bij (powBij5 gammaBij b)))) =
    powBij5 gammaBij (andB a b) := by
  cases a <;> cases b <;> rfl

theorem compileNotProg5_eval (P : Prog5) (env : Nat → Bool) (b : Bool)
    (hP : evalProg5 P env = powBij5 gammaBij b) :
    evalProg5 (compileNotProg5 P) env = powBij5 gammaBij (notB b) :=
  let ins0 : Instr5 := { varIdx := 0, onTrue := invBij5 gammaBij, onFalse := invBij5 gammaBij }
  let s1 := evalProg5_mapConj valid_sBij (.cons ins0 P) env
  let s2 := congrArg (conjBij5 sBij)
              (Eq.trans (congrArg (fun u => mulBij5 u (evalProg5 P env)) (eval_const_inv_gamma env))
                        (congrArg (fun v => mulBij5 (invBij5 gammaBij) v) hP))
  Eq.trans s1 (Eq.trans s2 (not_gadget_correct b))

theorem compileAndProg5_eval (Pa Pb : Prog5) (env : Nat → Bool) (a b : Bool)
    (ha : evalProg5 Pa env = powBij5 gammaBij a)
    (hb : evalProg5 Pb env = powBij5 gammaBij b) :
    evalProg5 (compileAndProg5 Pa Pb) env = powBij5 gammaBij (andB a b) :=
  let Pg := mapConjProg5 c1Bij Pa
  let Ph := mapConjProg5 c2Bij Pb
  let hPg : evalProg5 Pg env = conjBij5 c1Bij (powBij5 gammaBij a) :=
    Eq.trans (evalProg5_mapConj valid_c1Bij Pa env) (congrArg (conjBij5 c1Bij) ha)
  let hPh : evalProg5 Ph env = conjBij5 c2Bij (powBij5 gammaBij b) :=
    Eq.trans (evalProg5_mapConj valid_c2Bij Pb env) (congrArg (conjBij5 c2Bij) hb)
  let hPgI : evalProg5 (invProg5 Pg) env = invBij5 (conjBij5 c1Bij (powBij5 gammaBij a)) :=
    Eq.trans (evalProg5_inv Pg env) (congrArg invBij5 hPg)
  let hPhI : evalProg5 (invProg5 Ph) env = invBij5 (conjBij5 c2Bij (powBij5 gammaBij b)) :=
    Eq.trans (evalProg5_inv Ph env) (congrArg invBij5 hPh)
  let hLeft : evalProg5 (appendProg5 Pg Ph) env =
              mulBij5 (conjBij5 c1Bij (powBij5 gammaBij a)) (conjBij5 c2Bij (powBij5 gammaBij b)) :=
    Eq.trans (evalProg5_append Pg Ph env)
      (Eq.trans (congrArg (fun u => mulBij5 u (evalProg5 Ph env)) hPg)
                (congrArg (fun v => mulBij5 (conjBij5 c1Bij (powBij5 gammaBij a)) v) hPh))
  let hRight : evalProg5 (appendProg5 (invProg5 Pg) (invProg5 Ph)) env =
               mulBij5 (invBij5 (conjBij5 c1Bij (powBij5 gammaBij a)))
                       (invBij5 (conjBij5 c2Bij (powBij5 gammaBij b))) :=
    Eq.trans (evalProg5_append (invProg5 Pg) (invProg5 Ph) env)
      (Eq.trans (congrArg (fun u => mulBij5 u (evalProg5 (invProg5 Ph) env)) hPgI)
                (congrArg (fun v => mulBij5 (invBij5 (conjBij5 c1Bij (powBij5 gammaBij a))) v) hPhI))
  let hFull := evalProg5_append (appendProg5 Pg Ph) (appendProg5 (invProg5 Pg) (invProg5 Ph)) env
  Eq.trans hFull
    (Eq.trans (congrArg (fun u => mulBij5 u (evalProg5 (appendProg5 (invProg5 Pg) (invProg5 Ph)) env)) hLeft)
      (Eq.trans (congrArg (fun v => mulBij5 (mulBij5 (conjBij5 c1Bij (powBij5 gammaBij a))
                                                     (conjBij5 c2Bij (powBij5 gammaBij b))) v) hRight)
                (and_gadget_correct a b)))

/-- **Theorem 1 (`barrington_compiler_sound_and_complete` — 0 Axioms, Eliminating `hCompile`!)**:
    For EVERY Boolean circuit `C : BoolCircuit` and EVERY input assignment `env : Nat → Bool`,
    evaluating the compiled `A_5` branching program `compileBarrington C` via pure group products
    equals `powBij5 gammaBij (evalCircuit C env)`! -/
theorem barrington_compiler_sound_and_complete :
    (C : BoolCircuit) → ∀ (env : Nat → Bool),
      evalProg5 (compileBarrington C) env = powBij5 gammaBij (evalCircuit C env)
  | .var i       => fun env => by
      change mulBij5 (evalInstr5 { varIdx := i, onTrue := gammaBij, onFalse := idBij5 } env) idBij5 =
             powBij5 gammaBij (env i)
      unfold evalInstr5; dsimp only []
      cases env i <;> rfl
  | .const b     => fun env => by
      cases b with
      | false => rfl
      | true  =>
          change mulBij5 (evalInstr5 { varIdx := 0, onTrue := gammaBij, onFalse := gammaBij } env) idBij5 =
                 gammaBij
          unfold evalInstr5; dsimp only []
          cases env 0 <;> rfl
  | .notGate c   => fun env =>
      compileNotProg5_eval (compileBarrington c) env (evalCircuit c env)
        (barrington_compiler_sound_and_complete c env)
  | .andGate a b => fun env =>
      compileAndProg5_eval (compileBarrington a) (compileBarrington b) env
        (evalCircuit a env) (evalCircuit b env)
        (barrington_compiler_sound_and_complete a env)
        (barrington_compiler_sound_and_complete b env)
  | .orGate  a b => fun env =>
      let na := compileNotProg5 (compileBarrington a)
      let nb := compileNotProg5 (compileBarrington b)
      let hNa := compileNotProg5_eval (compileBarrington a) env (evalCircuit a env)
                   (barrington_compiler_sound_and_complete a env)
      let hNb := compileNotProg5_eval (compileBarrington b) env (evalCircuit b env)
                   (barrington_compiler_sound_and_complete b env)
      let hAnd := compileAndProg5_eval na nb env (notB (evalCircuit a env)) (notB (evalCircuit b env)) hNa hNb
      let hOuter := compileNotProg5_eval (compileAndProg5 na nb) env
                      (andB (notB (evalCircuit a env)) (notB (evalCircuit b env))) hAnd
      Eq.trans hOuter (congrArg (powBij5 gammaBij) (de_morgan_or (evalCircuit a env) (evalCircuit b env)))

-- ============================================================================
-- §3. Concrete Step-Counted `DTIME(n^k)` Operational Semantics (`fuel = n^k + c`)
-- ============================================================================

inductive StepOp : Type where
  | halt        : Bool → StepOp
  | toggleOut   : Nat → StepOp
  | incReg      : Nat → StepOp
  | branchZero  : Nat → Nat → StepOp

structure MachState where
  pc     : Nat
  regA   : Nat
  outBit : Bool

def runSteps (prog : Nat → StepOp) : Nat → (MachState → Bool)
  | 0          => fun st => st.outBit
  | Nat.succ f => fun st =>
      match prog st.pc with
      | .halt b           => b
      | .toggleOut npc    => runSteps prog f { pc := npc, regA := st.regA, outBit := notB st.outBit }
      | .incReg npc       => runSteps prog f { pc := npc, regA := Nat.succ st.regA, outBit := st.outBit }
      | .branchZero zc pc =>
          match st.regA with
          | 0          => runSteps prog f { pc := zc, regA := 0, outBit := st.outBit }
          | Nat.succ n => runSteps prog f { pc := pc, regA := Nat.succ n, outBit := st.outBit }

def powNat (base : Nat) : Nat → Nat
  | 0          => 1
  | Nat.succ e => base * powNat base e

/-- Explicit polynomial step clock `fuel(n) = n^k + c` where `n = x + 1` is input size. -/
def polyClock (k c n : Nat) : Nat := powNat n k + c

structure StepMachine (k : Nat) where
  prog   : Nat → StepOp
  constC : Nat

def evalAtDegree (k : Nat) (M : StepMachine k) (x : Nat) : Bool :=
  runSteps M.prog (polyClock k M.constC (Nat.succ x)) { pc := 0, regA := x, outBit := false }

def InConcreteDTIME (k : Nat) (f : Nat → Bool) : Prop :=
  ∃ M : StepMachine k, ∀ x : Nat, evalAtDegree k M x = f x

def concreteDiagAtDegree (k : Nat) (enumK : Nat → StepMachine k) (x : Nat) : Bool :=
  notB (evalAtDegree k (enumK x) x)

/-- **Theorem 2 (`concrete_dtime_separation_and_overhead` — 0 Axioms)**:
    1. **Concrete Non-Vacuity**: `isZeroPred` (`x == 0`) is computed in `2` steps by an explicit
       `StepMachine k` inside `InConcreteDTIME k` for every `k : Nat`;
    2. **Concrete Degree-Stratum Escape**: For every `k : Nat` and machine enumeration `enumK`,
       every `c : Nat` disagrees with `concreteDiagAtDegree k enumK` at input `x = c`;
    3. **Concrete Colimit Overhead Divergence**: For any universal polynomial family `enumU`
       covering `⋃_k InConcreteDTIME k`, `fun x => notB (enumU x x)` escapes `InConcreteDTIME k₀`
       for EVERY finite exponent `k₀ : Nat`! -/
def zeroTestProg : Nat → StepOp
  | 0          => .branchZero 1 2
  | 1          => .halt true
  | Nat.succ (Nat.succ _) => .halt false

def zeroTestMachine (k : Nat) : StepMachine k := { prog := zeroTestProg, constC := 2 }
def isZeroNat : Nat → Bool | 0 => true | Nat.succ _ => false

theorem zeroTestMachine_correct (k x : Nat) :
    evalAtDegree k (zeroTestMachine k) x = isZeroNat x := by
  unfold evalAtDegree zeroTestMachine polyClock
  dsimp only []
  -- `powNat (x + 1) k + 2 = Nat.succ (Nat.succ (powNat (x + 1) k))` definitionally!
  cases x <;> rfl

theorem concrete_dtime_separation_and_overhead
    (k0 : Nat)
    (enumK0 : Nat → StepMachine k0)
    (cCode : Nat)
    (enumU : Nat → Nat → Bool)
    (hUnivCover : ∀ f : Nat → Bool, (∃ k : Nat, InConcreteDTIME k f) →
                    ∃ c : Nat, ∀ x : Nat, enumU c x = f x) :
    InConcreteDTIME k0 isZeroNat ∧
    (evalAtDegree k0 (enumK0 cCode) cCode = concreteDiagAtDegree k0 enumK0 cCode → False) ∧
    (InConcreteDTIME k0 (fun x => notB (enumU x x)) → False) :=
  ⟨⟨zeroTestMachine k0, zeroTestMachine_correct k0⟩,
   fun hAtC => notB_no_fix (evalAtDegree k0 (enumK0 cCode) cCode) hAtC.symm,
   fun hInK0 =>
     Exists.elim (hUnivCover (fun x => notB (enumU x x)) ⟨k0, hInK0⟩)
       (fun cStar hAll => notB_no_fix (enumU cStar cStar) (hAll cStar).symm)⟩

-- ============================================================================
-- §4. Explicit Non-Vacuity Inhabitation Audit (`Rosati` Summand, `Monad`, `XOR`)
-- ============================================================================

/-- Concrete `2 × 2` matrix model over `ℕ` with Rosati transpose `†` and Frobenius trace. -/
structure Mat2Nat where (m00 m01 m10 m11 : Nat) deriving Repr

def zeroMat2 : Mat2Nat := ⟨0, 0, 0, 0⟩
def projP0   : Mat2Nat := ⟨1, 0, 0, 0⟩
def opLMat2  : Mat2Nat := ⟨2, 0, 0, 3⟩

def mulMat2 (A B : Mat2Nat) : Mat2Nat :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10, A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10, A.m10 * B.m01 + A.m11 * B.m11⟩

def dagMat2 (A : Mat2Nat) : Mat2Nat := ⟨A.m00, A.m10, A.m01, A.m11⟩

def trMat2 (A B : Mat2Nat) : Nat :=
  (A.m00 * B.m00 + A.m01 * B.m10) + (A.m10 * B.m01 + A.m11 * B.m11)

theorem nat_zero_add_m : (n : Nat) → 0 + n = n
  | 0          => rfl
  | Nat.succ n => congrArg Nat.succ (nat_zero_add_m n)

theorem nat_zero_mul_m : (n : Nat) → 0 * n = 0
  | 0          => rfl
  | Nat.succ n => Eq.trans (Nat.mul_succ 0 n) (Eq.trans (Nat.add_zero (0 * n)) (nat_zero_mul_m n))

theorem nat_one_mul_m : (n : Nat) → 1 * n = n
  | 0          => rfl
  | Nat.succ n => Eq.trans (Nat.mul_succ 1 n) (congrArg Nat.succ (nat_one_mul_m n))

theorem nat_mul_one_m (n : Nat) : n * 1 = n :=
  Eq.trans (Nat.mul_succ n 0) (nat_zero_add_m n)

theorem projP0_sandwich (m : Mat2Nat) :
    mulMat2 (mulMat2 projP0 m) projP0 = ⟨m.m00, 0, 0, 0⟩ :=
  let h00 : (1 * m.m00 + 0 * m.m10) * 1 + (1 * m.m01 + 0 * m.m11) * 0 = m.m00 :=
    Eq.trans (Nat.add_zero ((1 * m.m00 + 0 * m.m10) * 1))
      (Eq.trans (nat_mul_one_m (1 * m.m00 + 0 * m.m10))
        (Eq.trans (congrArg (fun z => 1 * m.m00 + z) (nat_zero_mul_m m.m10))
          (Eq.trans (Nat.add_zero (1 * m.m00)) (nat_one_mul_m m.m00))))
  let h10 : (0 * m.m00 + 0 * m.m10) * 1 + (0 * m.m01 + 0 * m.m11) * 0 = 0 :=
    Eq.trans (Nat.add_zero ((0 * m.m00 + 0 * m.m10) * 1))
      (Eq.trans (nat_mul_one_m (0 * m.m00 + 0 * m.m10))
        (Eq.trans (congrArg (fun z => z + 0 * m.m10) (nat_zero_mul_m m.m00))
          (Eq.trans (nat_zero_add_m (0 * m.m10)) (nat_zero_mul_m m.m10))))
  Eq.trans (congrArg (fun x => Mat2Nat.mk x 0 ((0 * m.m00 + 0 * m.m10) * 1 + 0) 0) h00)
           (congrArg (fun y => Mat2Nat.mk m.m00 0 y 0) h10)

theorem sq_zero_imp_zero : (n : Nat) → n * n = 0 → n = 0
  | 0          => fun _ => rfl
  | Nat.succ n => fun h => False.elim (Nat.noConfusion h)

/-- Concrete non-trivial depth-`4` `XOR(x₀, x₁)` circuit `(x₀ ∨ x₁) ∧ ¬(x₀ ∧ x₁)`. -/
def xorDemoCircuit : BoolCircuit :=
  .andGate (.orGate (.var 0) (.var 1)) (.notGate (.andGate (.var 0) (.var 1)))

def mkEnv2 (b0 b1 : Bool) : Nat → Bool
  | 0 => b0 | 1 => b1 | Nat.succ (Nat.succ _) => false

/-- Concrete non-trivial reflective compactification monad `(Nat × Bool) → Bool`:
    collapses affine coordinate `t : Nat` to `0` (`M(1, true) = (0, true) ≠ (1, true)`, `M² = M`). -/
def concreteIota (b : Bool) : Nat × Bool := (0, b)
def concreteRefl (p : Nat × Bool) : Bool := p.2
def concreteMonadM (p : Nat × Bool) : Nat × Bool := concreteIota (concreteRefl p)

def isZeroFst : Nat × Bool → Prop | (0, _) => True | (Nat.succ _, _) => False
def isZeroM00 : Mat2Nat → Prop | ⟨0, _, _, _⟩ => True | ⟨Nat.succ _, _, _, _⟩ => False

/-- **Theorem 3 (`SemanticFaithfulnessAndNonVacuityMaster` — Strictly ZERO Axioms)**:
    Simultaneously verifies:
      1. **Unconditional Barrington Faithfulness**: `evalProg5 (compileBarrington C) env = γ^(evalCircuit C env)`;
      2. **Concrete `XOR` Circuit Execution**: `compileBarrington xorDemoCircuit` evaluates by pure
         group multiplication in `A_5` to `(id, γ, γ, id)` on `(00, 10, 01, 11)`;
      3. **Concrete Step-Counted `DTIME(n^k)` Separation & Overhead Divergence**;
      4. **Non-Vacuity of Reflective Monad & Rosati Summand**: `projP0 ≠ 0`, `projP0² = projP0 = projP0†`,
         `projP0 * opLMat2 = opLMat2 * projP0`, every phantom matrix in `projP0 * Mat2 * projP0` is `0`,
         and `concreteMonadM` is non-identity (`M(1, true) ≠ (1, true)`) yet strictly idempotent (`M² = M`)! -/
theorem SemanticFaithfulnessAndNonVacuityMaster
    (C : BoolCircuit) (env : Nat → Bool)
    (k0 cCode : Nat) (enumK0 : Nat → StepMachine k0)
    (enumU : Nat → Nat → Bool)
    (hUnivCover : ∀ f : Nat → Bool, (∃ k : Nat, InConcreteDTIME k f) →
                    ∃ c : Nat, ∀ x : Nat, enumU c x = f x)
    (fPhantom : Mat2Nat)
    (hInProj : mulMat2 (mulMat2 projP0 fPhantom) projP0 = fPhantom)
    (hGhost  : ∀ g : Mat2Nat, mulMat2 (mulMat2 projP0 g) projP0 = g → trMat2 fPhantom g = 0) :
    -- (1) Full Barrington compilation without any `hCompile` hypothesis:
    (evalProg5 (compileBarrington C) env = powBij5 gammaBij (evalCircuit C env)) ∧
    -- (2) Concrete execution of `compileBarrington xorDemoCircuit` on all 4 truth inputs:
    (evalProg5 (compileBarrington xorDemoCircuit) (mkEnv2 false false) = idBij5 ∧
     evalProg5 (compileBarrington xorDemoCircuit) (mkEnv2 true  false) = gammaBij ∧
     evalProg5 (compileBarrington xorDemoCircuit) (mkEnv2 false true)  = gammaBij ∧
     evalProg5 (compileBarrington xorDemoCircuit) (mkEnv2 true  true)  = idBij5) ∧
    -- (3) Concrete step-counted `DTIME(n^k)` non-vacuity, stratum separation, and colimit blowup:
    (InConcreteDTIME k0 isZeroNat ∧
     (evalAtDegree k0 (enumK0 cCode) cCode = concreteDiagAtDegree k0 enumK0 cCode → False) ∧
     (InConcreteDTIME k0 (fun x => notB (enumU x x)) → False)) ∧
    -- (4) Concrete non-vacuity of `projP0` Rosati summand & `concreteMonadM`:
    ((projP0 = zeroMat2 → False) ∧
     mulMat2 projP0 projP0 = projP0 ∧ dagMat2 projP0 = projP0 ∧
     mulMat2 projP0 opLMat2 = mulMat2 opLMat2 projP0 ∧
     fPhantom = zeroMat2 ∧
     (concreteMonadM (1, true) = (1, true) → False) ∧
     (∀ p : Nat × Bool, concreteMonadM (concreteMonadM p) = concreteMonadM p)) :=
  let hStep := concrete_dtime_separation_and_overhead k0 enumK0 cCode enumU hUnivCover
  let hFZero : fPhantom = zeroMat2 :=
    let hCanon : fPhantom = ⟨fPhantom.m00, 0, 0, 0⟩ :=
      Eq.trans hInProj.symm (projP0_sandwich fPhantom)
    let hTrSelf : trMat2 fPhantom fPhantom = 0 := hGhost fPhantom hInProj
    let hSq0 : fPhantom.m00 * fPhantom.m00 = 0 :=
      Eq.trans (rfl : fPhantom.m00 * fPhantom.m00 = trMat2 ⟨fPhantom.m00, 0, 0, 0⟩ ⟨fPhantom.m00, 0, 0, 0⟩)
        (Eq.trans (congrArg (fun m => trMat2 m m) hCanon.symm) hTrSelf)
    Eq.trans hCanon (congrArg (fun x => Mat2Nat.mk x 0 0 0) (sq_zero_imp_zero fPhantom.m00 hSq0))
  ⟨barrington_compiler_sound_and_complete C env,
   ⟨rfl, rfl, rfl, rfl⟩,
   hStep,
   ⟨fun hP0 => Eq.subst (motive := isZeroM00) hP0.symm True.intro,
    rfl, rfl, rfl,
    hFZero,
    fun hM => Eq.subst (motive := isZeroFst) hM True.intro,
    fun _ => rfl⟩⟩

/-- info: 'SemanticFaithfulnessAudit.barrington_compiler_sound_and_complete' does not depend on any axioms -/
#guard_msgs in
#print axioms barrington_compiler_sound_and_complete

/-- info: 'SemanticFaithfulnessAudit.concrete_dtime_separation_and_overhead' does not depend on any axioms -/
#guard_msgs in
#print axioms concrete_dtime_separation_and_overhead

/-- info: 'SemanticFaithfulnessAudit.SemanticFaithfulnessAndNonVacuityMaster' does not depend on any axioms -/
#guard_msgs in
#print axioms SemanticFaithfulnessAndNonVacuityMaster

end SemanticFaithfulnessAudit
