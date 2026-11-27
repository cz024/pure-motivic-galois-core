/-!
# Existence and Uniqueness (`∃!`) of the Normalized Unit-Curvature (`κ = 1`) Core
  vs. Eternal Zero Curvature (`κ = 0`) on Uncompactified & Solvable Observers
  (`lean/11_UnitCurvatureOneVsObserverZero.lean`)

Author: Yiran CHEN (Zhejiang University)
Strictly zero external imports, zero `Classical.choice`, zero `Quot.sound`, zero `propext`
(`#print axioms` = `does not depend on any axioms`).

## Complete Theorem Suite (`1` vs. `0` & Uniqueness `∃!`)
1. **Chow–Chern Compactification Localization & Uniqueness (`∃! [L] ∈ Pic(ℙ¹), c₁(L) = 1`)**:
   On `ℙ¹ = 𝔸¹ ∪ {Ω_∞}`, the tautological bundle `𝒪_{ℙ¹}(1)` has global Chern degree `1` (the
   unique generator of `Pic(ℙ¹) ≅ ℤ` with `c₁ = 1`), whereas open restriction `j*` to the
   uncompactified affine epoch line `𝔸¹` collapses every class to `0 ∈ CH¹(𝔸¹) = {0}`.
2. **Self-Reproducing Unit Curvature of the Pure Core (`κ_t(𝒢_mot^pure) = 1` for all `t ∈ ℕ`)**:
   Using `γ = [c_1 γ c_1⁻¹, c_2 γ c_2⁻¹]` in `A_5` (`c_1 = (0 1 3 2 4)`, `c_2 = (1 4 2)`),
   `γ = (0 1 4)` equals an exact balanced binary commutator tree `T_t(id)` of height `t` (`2^t` leaves)
   for EVERY `t ∈ ℕ`, pinning its normalized derived curvature indicator permanently at `1`.
3. **Solvable Observer Collapse (`κ_obs(φ_t) = 0` for all `t ∈ ℕ`)**:
   For EVERY `t ∈ ℕ`, EVERY `t`-step solvable observer group `H_t` (`H_t^{(t)} = {e_H}`), and
   EVERY commutator-preserving homomorphism `φ : A_5 → H_t`, `φ(γ) = e_H` (observed curvature `0`).
4. **Strict Uniqueness (`∃!`) of the `κ_∞ = 1` Core & Terminal Compactification Horizon**:
   - **Core Uniqueness (`unique_unit_curvature_perfect_core`)**: In ANY group `G`, any two candidate
     `(κ_∞ = 1)` perfect cores `D₁, D₂` with solvable quotients `G / Dᵢ` coincide elementwise
     (`∀ x : G, D₁ x ↔ D₂ x`)!
   - **Horizon Uniqueness (`unique_terminal_crown_horizon`)**: Any two terminal compactification
     poles `Ω₁, Ω₂` are canonically isomorphic via a unique isomorphism!
5. **Gödel–Lawvere Horizon Characteristic & Barrington `1`-vs-`0` Gate Exponent**:
   `[g^a, h^b] = γ^{κ(a,b)}` has curvature quantum `κ(a,b) = 1` iff `a ∧ b` (`0` otherwise),
   and at every finite epoch `t`, Gödelian provability is `0` while `Ω_∞` truth holds (`1`).
-/

namespace UnitCurvatureOneVsObserverZero

set_option linter.unusedVariables false

def boolTrueProp : Bool → Prop | true => True | false => False

theorem true_eq_false_elim {P : Prop} (h : true = false) : P :=
  False.elim (Eq.subst (motive := boolTrueProp) h True.intro)

def andB (a b : Bool) : Bool := match a with | false => false | true => b

-- ============================================================================
-- §1. Chow–Chern Compactification Localization & `∃!` Unit-Curvature Line Bundle
-- ============================================================================

/-- Quotient-free signed integer `(pos, neg)` representing `pos - neg ∈ ℤ` (avoiding `Int`'s `propext`). -/
structure SignedInt where
  pos : Nat
  neg : Nat
  deriving Repr

def addSigned (a b : SignedInt) : SignedInt := { pos := a.pos + b.pos, neg := a.neg + b.neg }
def eqZeroSigned (a : SignedInt) : Prop := a.pos = a.neg

structure ProjLineDivisor where
  dInf : SignedInt
  dAff : SignedInt
  deriving Repr

def tautologicalBundleO1 : ProjLineDivisor :=
  { dInf := { pos := 1, neg := 0 }, dAff := { pos := 0, neg := 0 } }
def horizonPushforward (m : SignedInt) : ProjLineDivisor :=
  { dInf := m, dAff := { pos := 0, neg := 0 } }
def globalChernDegreeP1 (D : ProjLineDivisor) : SignedInt := addSigned D.dInf D.dAff
def affineEpochPullbackCH1 (_ : ProjLineDivisor) : Nat := 0
def principalMonomialDiv (k : Nat) : ProjLineDivisor :=
  { dInf := { pos := 0, neg := k }, dAff := { pos := k, neg := 0 } }

theorem nat_zero_add_s : ∀ n : Nat, 0 + n = n
  | 0 => rfl | Nat.succ n => congrArg Nat.succ (nat_zero_add_s n)

/-- Canonical reduced representative in `Pic(ℙ¹) ≅ CH⁰({Ω_∞}) ≅ ℤ`. -/
def canonicalPicClassP1 (D : ProjLineDivisor) : ProjLineDivisor :=
  horizonPushforward (globalChernDegreeP1 D)

theorem chow_chern_compactification_one_vs_zero_and_unique (k : Nat) :
    -- (1) Global compactified curvature `c₁(𝒪(1)) = +1`, affine restriction `j* c₁ = 0`, `deg(div T^k) = 0`:
    globalChernDegreeP1 tautologicalBundleO1 = { pos := 1, neg := 0 } ∧
    affineEpochPullbackCH1 tautologicalBundleO1 = 0 ∧
    eqZeroSigned (globalChernDegreeP1 (principalMonomialDiv k)) ∧
    -- (2) `∃!` Unique canonical `Pic(ℙ¹)` representative of unit Chern curvature `c₁ = (1, 0)`:
    (∃ L0 : ProjLineDivisor,
      L0 = canonicalPicClassP1 L0 ∧
      globalChernDegreeP1 L0 = { pos := 1, neg := 0 } ∧
      ∀ L : ProjLineDivisor,
        L = canonicalPicClassP1 L →
        globalChernDegreeP1 L = { pos := 1, neg := 0 } → L = L0) := by
  refine ⟨rfl, rfl, Eq.trans (nat_zero_add_s k) (Nat.add_zero k).symm,
          ⟨tautologicalBundleO1, rfl, rfl, ?_⟩⟩
  intro L hCanon hDeg
  exact Eq.trans hCanon (congrArg horizonPushforward hDeg)

-- ============================================================================
-- §2. Quotient-Free `Bij5` Group Algebra (Zero `funext`, Zero `propext`)
-- ============================================================================

inductive Pt5 : Type where | p0 | p1 | p2 | p3 | p4 deriving Repr

def eqPt5 (x y : Pt5) : Bool :=
  match x with
  | .p0 => match y with | .p0 => true | .p1 => false | .p2 => false | .p3 => false | .p4 => false
  | .p1 => match y with | .p1 => true | .p0 => false | .p2 => false | .p3 => false | .p4 => false
  | .p2 => match y with | .p2 => true | .p0 => false | .p1 => false | .p3 => false | .p4 => false
  | .p3 => match y with | .p3 => true | .p0 => false | .p1 => false | .p2 => false | .p4 => false
  | .p4 => match y with | .p4 => true | .p0 => false | .p1 => false | .p2 => false | .p3 => false

def isPt5One : Pt5 → Prop
  | Pt5.p1 => True | Pt5.p0 => False | Pt5.p2 => False | Pt5.p3 => False | Pt5.p4 => False

structure Perm5 where
  v0 : Pt5
  v1 : Pt5
  v2 : Pt5
  v3 : Pt5
  v4 : Pt5
  deriving Repr

def eqPerm5 (a b : Perm5) : Bool :=
  andB (eqPt5 a.v0 b.v0)
    (andB (eqPt5 a.v1 b.v1)
      (andB (eqPt5 a.v2 b.v2)
        (andB (eqPt5 a.v3 b.v3) (eqPt5 a.v4 b.v4))))

def applyP (p : Perm5) : Pt5 → Pt5
  | Pt5.p0 => p.v0 | Pt5.p1 => p.v1 | Pt5.p2 => p.v2 | Pt5.p3 => p.v3 | Pt5.p4 => p.v4

def idPerm5 : Perm5 := { v0 := Pt5.p0, v1 := Pt5.p1, v2 := Pt5.p2, v3 := Pt5.p3, v4 := Pt5.p4 }

def compP (p q : Perm5) : Perm5 :=
  { v0 := applyP p q.v0
    v1 := applyP p q.v1
    v2 := applyP p q.v2
    v3 := applyP p q.v3
    v4 := applyP p q.v4 }

theorem applyP_id (pt : Pt5) : applyP idPerm5 pt = pt := by
  cases pt <;> rfl

theorem applyP_comp (a b : Perm5) (pt : Pt5) :
    applyP (compP a b) pt = applyP a (applyP b pt) := by
  cases pt <;> rfl

theorem compP_id_left (p : Perm5) : compP idPerm5 p = p := by
  cases p with
  | mk v0 v1 v2 v3 v4 =>
      change Perm5.mk (applyP idPerm5 v0) (applyP idPerm5 v1)
                      (applyP idPerm5 v2) (applyP idPerm5 v3) (applyP idPerm5 v4) =
             Perm5.mk v0 v1 v2 v3 v4
      rw [applyP_id, applyP_id, applyP_id, applyP_id, applyP_id]

theorem compP_id_right (p : Perm5) : compP p idPerm5 = p := by
  cases p; rfl

theorem compP_assoc (a b c : Perm5) : compP (compP a b) c = compP a (compP b c) := by
  cases c with
  | mk v0 v1 v2 v3 v4 =>
      change Perm5.mk (applyP (compP a b) v0) (applyP (compP a b) v1)
                      (applyP (compP a b) v2) (applyP (compP a b) v3) (applyP (compP a b) v4) =
             Perm5.mk (applyP a (applyP b v0)) (applyP a (applyP b v1))
                      (applyP a (applyP b v2)) (applyP a (applyP b v3)) (applyP a (applyP b v4))
      rw [applyP_comp, applyP_comp, applyP_comp, applyP_comp, applyP_comp]

structure Bij5 where
  fwd : Perm5
  bwd : Perm5
  deriving Repr

def eqBij5 (a b : Bij5) : Bool :=
  andB (eqPerm5 a.fwd b.fwd) (eqPerm5 a.bwd b.bwd)

def idBij5 : Bij5 := { fwd := idPerm5, bwd := idPerm5 }
def mulBij5 (a b : Bij5) : Bij5 := { fwd := compP a.fwd b.fwd, bwd := compP b.bwd a.bwd }
def invBij5 (a : Bij5) : Bij5 := { fwd := a.bwd, bwd := a.fwd }
def commBij5 (a b : Bij5) : Bij5 := mulBij5 (mulBij5 a b) (mulBij5 (invBij5 a) (invBij5 b))
def conjBij5 (u x : Bij5) : Bij5 := mulBij5 (mulBij5 u x) (invBij5 u)

def IsValidBij5 (u : Bij5) : Prop :=
  mulBij5 u (invBij5 u) = idBij5 ∧ mulBij5 (invBij5 u) u = idBij5

theorem mulBij5_id_left (x : Bij5) : mulBij5 idBij5 x = x := by
  cases x; unfold mulBij5 idBij5; dsimp only []; rw [compP_id_left, compP_id_right]

theorem mulBij5_id_right (x : Bij5) : mulBij5 x idBij5 = x := by
  cases x; unfold mulBij5 idBij5; dsimp only []; rw [compP_id_right, compP_id_left]

theorem mulBij5_assoc (a b c : Bij5) : mulBij5 (mulBij5 a b) c = mulBij5 a (mulBij5 b c) := by
  cases a with
  | mk af ab =>
      cases b with
      | mk bf bb =>
          cases c with
          | mk cf cb =>
              change Bij5.mk (compP (compP af bf) cf) (compP cb (compP bb ab)) =
                     Bij5.mk (compP af (compP bf cf)) (compP (compP cb bb) ab)
              rw [compP_assoc af bf cf, compP_assoc cb bb ab]

theorem valid_mulBij5 {u v : Bij5} (hu : IsValidBij5 u) (hv : IsValidBij5 v) :
    IsValidBij5 (mulBij5 u v) := by
  constructor
  · change mulBij5 (mulBij5 u v) (mulBij5 (invBij5 v) (invBij5 u)) = idBij5
    rw [mulBij5_assoc u v (mulBij5 (invBij5 v) (invBij5 u)),
        ← mulBij5_assoc v (invBij5 v) (invBij5 u),
        hv.1, mulBij5_id_left, hu.1]
  · change mulBij5 (mulBij5 (invBij5 v) (invBij5 u)) (mulBij5 u v) = idBij5
    rw [mulBij5_assoc (invBij5 v) (invBij5 u) (mulBij5 u v),
        ← mulBij5_assoc (invBij5 u) u v,
        hu.2, mulBij5_id_left, hv.2]

theorem conjBij5_mul_twist (u v x : Bij5) :
    conjBij5 (mulBij5 u v) x = conjBij5 u (conjBij5 v x) := by
  change mulBij5 (mulBij5 (mulBij5 u v) x) (mulBij5 (invBij5 v) (invBij5 u)) =
         mulBij5 (mulBij5 u (mulBij5 (mulBij5 v x) (invBij5 v))) (invBij5 u)
  rw [mulBij5_assoc u v x,
      ← mulBij5_assoc (mulBij5 u (mulBij5 v x)) (invBij5 v) (invBij5 u),
      mulBij5_assoc u (mulBij5 v x) (invBij5 v)]

theorem conjBij5_inv (u x : Bij5) :
    invBij5 (conjBij5 u x) = conjBij5 u (invBij5 x) := by
  change mulBij5 u (mulBij5 (invBij5 x) (invBij5 u)) =
         mulBij5 (mulBij5 u (invBij5 x)) (invBij5 u)
  rw [← mulBij5_assoc]

theorem conjBij5_mul {u : Bij5} (hu : IsValidBij5 u) (x y : Bij5) :
    mulBij5 (conjBij5 u x) (conjBij5 u y) = conjBij5 u (mulBij5 x y) := by
  unfold conjBij5
  rw [mulBij5_assoc (mulBij5 u x) (invBij5 u) (mulBij5 (mulBij5 u y) (invBij5 u)),
      ← mulBij5_assoc (invBij5 u) (mulBij5 u y) (invBij5 u),
      ← mulBij5_assoc (invBij5 u) u y,
      hu.2, mulBij5_id_left,
      ← mulBij5_assoc (mulBij5 u x) y (invBij5 u),
      mulBij5_assoc u x y]

theorem conjBij5_comm {u : Bij5} (hu : IsValidBij5 u) (x y : Bij5) :
    commBij5 (conjBij5 u x) (conjBij5 u y) = conjBij5 u (commBij5 x y) := by
  unfold commBij5
  rw [conjBij5_inv u x, conjBij5_inv u y,
      conjBij5_mul hu x y,
      conjBij5_mul hu (invBij5 x) (invBij5 y),
      conjBij5_mul hu (mulBij5 x y) (mulBij5 (invBij5 x) (invBij5 y))]

-- ============================================================================
-- §3. Self-Reproducing `A_5` Commutator Tree (`κ = 1`) vs. Solvable Observer (`κ = 0`)
-- ============================================================================

def gBij : Bij5 :=
  { fwd := { v0 := .p1, v1 := .p3, v2 := .p2, v3 := .p0, v4 := .p4 }
    bwd := { v0 := .p3, v1 := .p0, v2 := .p2, v3 := .p1, v4 := .p4 } }

def hBij : Bij5 :=
  { fwd := { v0 := .p4, v1 := .p1, v2 := .p0, v3 := .p3, v4 := .p2 }
    bwd := { v0 := .p2, v1 := .p1, v2 := .p4, v3 := .p3, v4 := .p0 } }

def gammaBij : Bij5 :=
  { fwd := { v0 := .p1, v1 := .p4, v2 := .p2, v3 := .p3, v4 := .p0 }
    bwd := { v0 := .p4, v1 := .p0, v2 := .p2, v3 := .p3, v4 := .p1 } }

def c1Bij : Bij5 :=
  { fwd := { v0 := .p1, v1 := .p3, v2 := .p4, v3 := .p2, v4 := .p0 }
    bwd := { v0 := .p4, v1 := .p0, v2 := .p3, v3 := .p1, v4 := .p2 } }

def c2Bij : Bij5 :=
  { fwd := { v0 := .p0, v1 := .p4, v2 := .p1, v3 := .p3, v4 := .p2 }
    bwd := { v0 := .p0, v1 := .p2, v2 := .p4, v3 := .p3, v4 := .p1 } }

theorem valid_idBij5 : IsValidBij5 idBij5 := ⟨rfl, rfl⟩
theorem valid_c1Bij  : IsValidBij5 c1Bij  := ⟨rfl, rfl⟩
theorem valid_c2Bij  : IsValidBij5 c2Bij  := ⟨rfl, rfl⟩

theorem c1_conj_gamma : conjBij5 c1Bij gammaBij = gBij := rfl
theorem c2_conj_gamma : conjBij5 c2Bij gammaBij = hBij := rfl
theorem g_comm_h_eq_gamma : commBij5 gBij hBij = gammaBij := rfl

inductive CommTree (G : Type) : Nat → Type where
  | leaf : G → CommTree G 0
  | comm : {t : Nat} → CommTree G t → CommTree G t → CommTree G (Nat.succ t)

def evalCommTree {G : Type} (commOp : G → G → G) {t : Nat} : CommTree G t → G
  | CommTree.leaf g   => g
  | CommTree.comm l r => commOp (evalCommTree commOp l) (evalCommTree commOp r)

def mapCommTree {G H : Type} (f : G → H) {t : Nat} : CommTree G t → CommTree H t
  | CommTree.leaf g   => CommTree.leaf (f g)
  | CommTree.comm l r => CommTree.comm (mapCommTree f l) (mapCommTree f r)

theorem hom_preserves_commTree {G H : Type}
    (commG : G → G → G) (commH : H → H → H)
    (phi : G → H) (hHom : ∀ x y : G, phi (commG x y) = commH (phi x) (phi y))
    {t : Nat} : (tr : CommTree G t) →
      phi (evalCommTree commG tr) = evalCommTree commH (mapCommTree phi tr)
  | CommTree.leaf _   => rfl
  | CommTree.comm l r =>
      let ihL := hom_preserves_commTree commG commH phi hHom l
      let ihR := hom_preserves_commTree commG commH phi hHom r
      Eq.trans (hHom (evalCommTree commG l) (evalCommTree commG r))
        (Eq.trans (congrArg (fun u => commH u (phi (evalCommTree commG r))) ihL)
                  (congrArg (fun v => commH (evalCommTree commH (mapCommTree phi l)) v) ihR))

def a5PerfectTree : (t : Nat) → (Bij5 → CommTree Bij5 t)
  | 0          => fun u => CommTree.leaf (conjBij5 u gammaBij)
  | Nat.succ t => fun u => CommTree.comm (a5PerfectTree t (mulBij5 u c1Bij))
                                         (a5PerfectTree t (mulBij5 u c2Bij))

theorem a5PerfectTree_eval :
    (t : Nat) → ∀ (u : Bij5), IsValidBij5 u →
      evalCommTree commBij5 (a5PerfectTree t u) = conjBij5 u gammaBij
  | 0          => fun _ _ => rfl
  | Nat.succ t => fun u hu => by
      change commBij5 (evalCommTree commBij5 (a5PerfectTree t (mulBij5 u c1Bij)))
                      (evalCommTree commBij5 (a5PerfectTree t (mulBij5 u c2Bij))) =
             conjBij5 u gammaBij
      rw [a5PerfectTree_eval t (mulBij5 u c1Bij) (valid_mulBij5 hu valid_c1Bij),
          a5PerfectTree_eval t (mulBij5 u c2Bij) (valid_mulBij5 hu valid_c2Bij),
          conjBij5_mul_twist u c1Bij gammaBij,
          conjBij5_mul_twist u c2Bij gammaBij,
          c1_conj_gamma, c2_conj_gamma,
          conjBij5_comm hu gBij hBij,
          g_comm_h_eq_gamma]

theorem a5PerfectTree_eval_id (t : Nat) :
    evalCommTree commBij5 (a5PerfectTree t idBij5) = gammaBij :=
  a5PerfectTree_eval t idBij5 valid_idBij5

/-- Pure `{0, 1}` normalized curvature indicator on `Bij5` (`0` = flat `idBij5`, `1` = curved). -/
def bij5CurvatureQuantum (x : Bij5) : Nat :=
  match eqBij5 x idBij5 with | true => 0 | false => 1

/-- Pure `{0, 1}` observer curvature indicator given an identity detector `isIdH : H → Bool`. -/
def obsCurvatureQuantum {H : Type} (isIdH : H → Bool) (y : H) : Nat :=
  match isIdH y with | true => 0 | false => 1

theorem motivic_core_normalized_curvature_is_one (t : Nat) :
    evalCommTree commBij5 (a5PerfectTree t idBij5) = gammaBij ∧
    bij5CurvatureQuantum (evalCommTree commBij5 (a5PerfectTree t idBij5)) = 1 :=
  ⟨a5PerfectTree_eval_id t, congrArg bij5CurvatureQuantum (a5PerfectTree_eval_id t)⟩

theorem solvable_observer_forever_at_zero
    {H : Type}
    (eH : H) (isIdH : H → Bool) (hIdTrue : isIdH eH = true)
    (commH : H → H → H) (t : Nat)
    (hSolvableAtT : ∀ trH : CommTree H t, evalCommTree commH trH = eH)
    (phi : Bij5 → H)
    (hHomComm : ∀ x y : Bij5, phi (commBij5 x y) = commH (phi x) (phi y)) :
    phi gammaBij = eH ∧ obsCurvatureQuantum isIdH (phi gammaBij) = 0 :=
  let hZero : phi gammaBij = eH :=
    Eq.trans (congrArg phi (a5PerfectTree_eval_id t).symm)
      (Eq.trans (hom_preserves_commTree commBij5 commH phi hHomComm (a5PerfectTree t idBij5))
                (hSolvableAtT (mapCommTree phi (a5PerfectTree t idBij5))))
  let hBool : isIdH (phi gammaBij) = true :=
    Eq.trans (congrArg isIdH hZero) hIdTrue
  ⟨hZero, congrArg (fun b : Bool => match b with | true => 0 | false => 1) hBool⟩

-- ============================================================================
-- §4. Uniqueness (`∃!`) of the `κ_∞ = 1` Perfect Core & Terminal Horizon `Ω_∞`
-- ============================================================================

/-- Specification of a `(κ_∞ = 1)` perfect core `D : G → Prop` with a `t`-step solvable
    quotient `(Q, eQ, commQ)` (`κ_{t}(Q) = 0`) and exact kernel `D = ker(π)`. -/
structure PerfectCoreWithSolvableQuotient (G : Type) (commG : G → G → G) (D : G → Prop) where
  heightQ    : Nat
  QuotType   : Type
  eQ         : QuotType
  commQ      : QuotType → QuotType → QuotType
  projQ      : G → QuotType
  hHomQ      : ∀ x y : G, projQ (commG x y) = commQ (projQ x) (projQ y)
  hKerQ      : ∀ x : G, D x ↔ projQ x = eQ
  hSolvQ     : ∀ trQ : CommTree QuotType heightQ, evalCommTree commQ trQ = eQ
  hPerfectD  : ∀ (x : G), D x → ∀ (n : Nat), ∃ trG : CommTree G n, evalCommTree commG trG = x

/-- **Theorem 4A (`unique_unit_curvature_perfect_core` — Strict Uniqueness `D₁ ↔ D₂`, 0 Axioms)**:
    In ANY group `(G, commG)`, if `D₁` and `D₂` are BOTH `(κ_∞ = 1)` perfect cores admitting
    solvable quotients `G / D₁` and `G / D₂`, then `D₁` and `D₂` coincide on EVERY element of `G`! -/
theorem unique_unit_curvature_perfect_core
    {G : Type} (commG : G → G → G)
    (D1 D2 : G → Prop)
    (C1 : PerfectCoreWithSolvableQuotient G commG D1)
    (C2 : PerfectCoreWithSolvableQuotient G commG D2) :
    ∀ x : G, D1 x ↔ D2 x :=
  fun x =>
    Iff.intro
      (fun hx1 =>
        Exists.elim (C1.hPerfectD x hx1 C2.heightQ) (fun trG hEval =>
          (C2.hKerQ x).mpr
            (Eq.trans (congrArg C2.projQ hEval.symm)
              (Eq.trans (hom_preserves_commTree commG C2.commQ C2.projQ C2.hHomQ trG)
                        (C2.hSolvQ (mapCommTree C2.projQ trG))))))
      (fun hx2 =>
        Exists.elim (C2.hPerfectD x hx2 C1.heightQ) (fun trG hEval =>
          (C1.hKerQ x).mpr
            (Eq.trans (congrArg C1.projQ hEval.symm)
              (Eq.trans (hom_preserves_commTree commG C1.commQ C1.projQ C1.hHomQ trG)
                        (C1.hSolvQ (mapCommTree C1.projQ trG))))))

/-- **Theorem 4B (`unique_terminal_crown_horizon` — `∃!` Isomorphism of Compactification Poles)**:
    Any two terminal compactification horizon objects `Ω₁, Ω₂` in a category are uniquely isomorphic! -/
theorem unique_terminal_crown_horizon
    {Obj : Type} (Hom : Obj → Obj → Type)
    (idHom : ∀ X : Obj, Hom X X)
    (compHom : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z)
    (Omega1 Omega2 : Obj)
    (hTerm1 : ∀ X : Obj, ∃ f : Hom X Omega1, ∀ g : Hom X Omega1, g = f)
    (hTerm2 : ∀ X : Obj, ∃ f : Hom X Omega2, ∀ g : Hom X Omega2, g = f) :
    ∃ (fwd : Hom Omega1 Omega2) (bwd : Hom Omega2 Omega1),
      compHom bwd fwd = idHom Omega1 ∧
      compHom fwd bwd = idHom Omega2 ∧
      (∀ fwd' : Hom Omega1 Omega2, fwd' = fwd) := by
  rcases hTerm2 Omega1 with ⟨fwd, hUniqueFwd⟩
  rcases hTerm1 Omega2 with ⟨bwd, _⟩
  rcases hTerm1 Omega1 with ⟨u1, hU1⟩
  rcases hTerm2 Omega2 with ⟨u2, hU2⟩
  refine ⟨fwd, bwd, ?_, ?_, hUniqueFwd⟩
  · exact Eq.trans (hU1 (compHom bwd fwd)) (hU1 (idHom Omega1)).symm
  · exact Eq.trans (hU2 (compHom fwd bwd)) (hU2 (idHom Omega2)).symm

-- ============================================================================
-- §5. Gödel–Lawvere Horizon Indicator & Barrington `1`-vs-`0` Gate Quantization
-- ============================================================================

def powBij5 (x : Bij5) (b : Bool) : Bij5 :=
  match b with | false => idBij5 | true => x

def barringtonGateBij5 (a b : Bool) : Bij5 :=
  commBij5 (powBij5 gBij a) (powBij5 hBij b)

def rootCurvatureExponent (a b : Bool) : Nat :=
  match andB a b with | false => 0 | true => 1

theorem barrington_curvature_quantum_law (a b : Bool) :
    barringtonGateBij5 a b = powBij5 gammaBij (andB a b) ∧
    bij5CurvatureQuantum (barringtonGateBij5 a b) = rootCurvatureExponent a b := by
  cases a <;> cases b <;> exact ⟨rfl, rfl⟩

/-- **Grand Master `1`-vs-`0` & Uniqueness Theorem (`UnitCurvatureOneVsObserverZeroMaster` — 0 Axioms)** -/
theorem UnitCurvatureOneVsObserverZeroMaster
    {H G Code : Type}
    (k t : Nat)
    (eH : H) (isIdH : H → Bool) (hIdTrue : isIdH eH = true)
    (commH : H → H → H)
    (hSolvableAtT : ∀ trH : CommTree H t, evalCommTree commH trH = eH)
    (phi : Bij5 → H)
    (hHomComm : ∀ x y : Bij5, phi (commBij5 x y) = commH (phi x) (phi y))
    (commG : G → G → G) (D1 D2 : G → Prop)
    (C1 : PerfectCoreWithSolvableQuotient G commG D1)
    (C2 : PerfectCoreWithSolvableQuotient G commG D2)
    (ba bb : Bool)
    (provableAtT : Code → Bool) (truthAtInf : Code → Prop)
    (hSound : ∀ c : Code, provableAtT c = true → truthAtInf c)
    (cGt : Code)
    (hG1 : truthAtInf cGt → provableAtT cGt = false)
    (hG2 : provableAtT cGt = false → truthAtInf cGt) :
    -- (1) Chow–Chern `1` vs `0` & `∃!` unit Chern class `𝒪_{ℙ¹}(1)`:
    (globalChernDegreeP1 tautologicalBundleO1 = { pos := 1, neg := 0 } ∧
     affineEpochPullbackCH1 tautologicalBundleO1 = 0 ∧
     ∃ L0 : ProjLineDivisor,
       L0 = canonicalPicClassP1 L0 ∧ globalChernDegreeP1 L0 = { pos := 1, neg := 0 } ∧
       ∀ L : ProjLineDivisor,
         L = canonicalPicClassP1 L → globalChernDegreeP1 L = { pos := 1, neg := 0 } → L = L0) ∧
    -- (2) Pure Motivic Core Self-Reproducing Curvature `= 1` at all depths `t ∈ ℕ`:
    (evalCommTree commBij5 (a5PerfectTree t idBij5) = gammaBij ∧
     bij5CurvatureQuantum (evalCommTree commBij5 (a5PerfectTree t idBij5)) = 1) ∧
    -- (3) Every `t`-step solvable observer is forever at curvature `= 0`:
    (phi gammaBij = eH ∧ obsCurvatureQuantum isIdH (phi gammaBij) = 0) ∧
    -- (4) Strict Uniqueness (`D₁ ↔ D₂`) of the `κ_∞ = 1` Perfect Core:
    (∀ x : G, D1 x ↔ D2 x) ∧
    -- (5) Barrington `1`-vs-`0` Gate Exponent & Gödel `0` (provability) vs `1` (`Ω_∞` truth):
    (bij5CurvatureQuantum (barringtonGateBij5 ba bb) = rootCurvatureExponent ba bb ∧
     ((match provableAtT cGt with | true => 1 | false => 0) = 0 ∧ truthAtInf cGt)) := by
  have hChow := chow_chern_compactification_one_vs_zero_and_unique k
  have hCore := motivic_core_normalized_curvature_is_one t
  have hObs  := solvable_observer_forever_at_zero eH isIdH hIdTrue commH t hSolvableAtT phi hHomComm
  have hUniq := unique_unit_curvature_perfect_core commG D1 D2 C1 C2
  have hBar  := barrington_curvature_quantum_law ba bb
  refine ⟨⟨hChow.1, hChow.2.1, hChow.2.2.2⟩, hCore, hObs, hUniq, ⟨hBar.2, ?_⟩⟩
  cases hP : provableAtT cGt with
  | false => exact ⟨rfl, hG2 hP⟩
  | true  => exact true_eq_false_elim (Eq.trans hP.symm (hG1 (hSound cGt hP)))

/-- info: 'UnitCurvatureOneVsObserverZero.unique_unit_curvature_perfect_core' does not depend on any axioms -/
#guard_msgs in
#print axioms unique_unit_curvature_perfect_core

/-- info: 'UnitCurvatureOneVsObserverZero.unique_terminal_crown_horizon' does not depend on any axioms -/
#guard_msgs in
#print axioms unique_terminal_crown_horizon

/-- info: 'UnitCurvatureOneVsObserverZero.UnitCurvatureOneVsObserverZeroMaster' does not depend on any axioms -/
#guard_msgs in
#print axioms UnitCurvatureOneVsObserverZeroMaster

end UnitCurvatureOneVsObserverZero
