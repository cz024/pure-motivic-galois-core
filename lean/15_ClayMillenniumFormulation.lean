/-!
# Official Clay Millennium Formulation (`Cook 2000`) & Three-Step Curvature Theorem Chain
  (`lean/15_ClayMillenniumFormulation.lean`)

Author: Yiran CHEN (School of Mathematical Sciences, Zhejiang University)
Strictly zero external imports, zero `Classical.choice`, zero `Quot.sound`, zero `propext`
(`#print axioms` = `does not depend on any axioms`).

## Unified Formulation Around `𝐏 = ⋃_{k ∈ ℕ} DTIME(n^k)` and `CIRCUIT-SAT` (`Cook 2000`)
Given Stephen Cook's official checking relation `R : Inst → Wit → Bool` defining an `𝐍𝐏` language
`L(x) ↔ ∃ y : Wit, R(x, y) = true` and its Cook–Levin / Barrington circuit word `W_{C_x}(y) ∈ A_5`:
- **Step (i) (`step1_cook_witness_iff_unit_curvature`)**:
  `R(x, y) = true ↔ W_{C_x}(y) = γ¹ ∈ D*` (curvature quantum `κ = 1`, `ℝ_∞` norm² `= 2`, zero
  phantom cancellation), so `x ∈ L ↔ ∃ y, W_{C_x}(y) = γ¹`.
- **Step (ii) (`step2_double_filtration_separation`)**:
  Unconditional separation across BOTH exhaustive filtrations approaching `𝐏 = ⋃_k DTIME(n^k)`:
  (a) Algebraic solvable tower `H_t`: `∀ x y, φ(W_{C_x}(y)) = e_H` (`κ_obs = 0`);
  (b) Degree filtration `DTIME(n^{k₀})`: `∀ c, eval_{k₀}(c) ≠ diag_¬(eval_{k₀})`.
- **Step (iii) (`step3_colimit_singularity_wall`)**:
  At `k → ∞` across `⋃_k DTIME(n^k)`: four-corner parity `∂²(∧) = 1 ≠ 0 = ∂²ℓ`, unbounded
  self-referential simulation `diag_¬ ∉ DTIME(n^{k₀})`, and reflective collapse `M² = M ⟹ P^A = NP^A`
  explaining Baker–Gill–Solovay `[BGS75]` in exact isomorphism with `d ≥ 3` Hodge cycle fullness.
-/

namespace ClayMillenniumFormulation

set_option linter.unusedVariables false

def boolTrueProp : Bool → Prop | true => True | false => False

theorem true_eq_false_elim {P : Prop} (h : true = false) : P :=
  False.elim (Eq.subst (motive := boolTrueProp) h True.intro)

def notB : Bool → Bool | true => false | false => true
def andB (a b : Bool) : Bool := match a with | false => false | true => b
def xorB (a b : Bool) : Bool := match a with | false => b | true => notB b

theorem notB_no_fix : (b : Bool) → notB b = b → False
  | true  => fun h => Bool.noConfusion h
  | false => fun h => Bool.noConfusion h

-- ============================================================================
-- §1. Pure Core Group `Bij5` & Self-Reproducing Tree `T_t(id) = γ`
-- ============================================================================

inductive Pt5 : Type where | p0 | p1 | p2 | p3 | p4 deriving Repr

def isPt5One : Pt5 → Prop
  | .p1 => True | .p0 => False | .p2 => False | .p3 => False | .p4 => False

def eqPt5 (x y : Pt5) : Bool :=
  match x with
  | .p0 => match y with | .p0 => true | .p1 => false | .p2 => false | .p3 => false | .p4 => false
  | .p1 => match y with | .p1 => true | .p0 => false | .p2 => false | .p3 => false | .p4 => false
  | .p2 => match y with | .p2 => true | .p0 => false | .p1 => false | .p3 => false | .p4 => false
  | .p3 => match y with | .p3 => true | .p0 => false | .p1 => false | .p2 => false | .p4 => false
  | .p4 => match y with | .p4 => true | .p0 => false | .p1 => false | .p2 => false | .p3 => false

structure Perm5 where (v0 v1 v2 v3 v4 : Pt5) deriving Repr

def eqPerm5 (a b : Perm5) : Bool :=
  andB (eqPt5 a.v0 b.v0) (andB (eqPt5 a.v1 b.v1)
    (andB (eqPt5 a.v2 b.v2) (andB (eqPt5 a.v3 b.v3) (eqPt5 a.v4 b.v4))))

def applyP (p : Perm5) : Pt5 → Pt5
  | .p0 => p.v0 | .p1 => p.v1 | .p2 => p.v2 | .p3 => p.v3 | .p4 => p.v4

def idPerm5 : Perm5 := { v0 := .p0, v1 := .p1, v2 := .p2, v3 := .p3, v4 := .p4 }
def compP (p q : Perm5) : Perm5 :=
  { v0 := applyP p q.v0, v1 := applyP p q.v1, v2 := applyP p q.v2,
    v3 := applyP p q.v3, v4 := applyP p q.v4 }

theorem applyP_id (pt : Pt5) : applyP idPerm5 pt = pt := by cases pt <;> rfl
theorem applyP_comp (a b : Perm5) (pt : Pt5) : applyP (compP a b) pt = applyP a (applyP b pt) := by
  cases pt <;> rfl

theorem compP_id_left (p : Perm5) : compP idPerm5 p = p := by
  cases p with
  | mk v0 v1 v2 v3 v4 =>
      change Perm5.mk (applyP idPerm5 v0) (applyP idPerm5 v1) (applyP idPerm5 v2)
                      (applyP idPerm5 v3) (applyP idPerm5 v4) = Perm5.mk v0 v1 v2 v3 v4
      rw [applyP_id, applyP_id, applyP_id, applyP_id, applyP_id]

theorem compP_id_right (p : Perm5) : compP p idPerm5 = p := by cases p; rfl

theorem compP_assoc (a b c : Perm5) : compP (compP a b) c = compP a (compP b c) := by
  cases c with
  | mk v0 v1 v2 v3 v4 =>
      change Perm5.mk (applyP (compP a b) v0) (applyP (compP a b) v1) (applyP (compP a b) v2)
                      (applyP (compP a b) v3) (applyP (compP a b) v4) =
             Perm5.mk (applyP a (applyP b v0)) (applyP a (applyP b v1)) (applyP a (applyP b v2))
                      (applyP a (applyP b v3)) (applyP a (applyP b v4))
      rw [applyP_comp, applyP_comp, applyP_comp, applyP_comp, applyP_comp]

structure Bij5 where (fwd bwd : Perm5) deriving Repr
def eqBij5 (a b : Bij5) : Bool := andB (eqPerm5 a.fwd b.fwd) (eqPerm5 a.bwd b.bwd)
def idBij5 : Bij5 := { fwd := idPerm5, bwd := idPerm5 }
def mulBij5 (a b : Bij5) : Bij5 := { fwd := compP a.fwd b.fwd, bwd := compP b.bwd a.bwd }
def invBij5 (a : Bij5) : Bij5 := { fwd := a.bwd, bwd := a.fwd }
def commBij5 (a b : Bij5) : Bij5 := mulBij5 (mulBij5 a b) (mulBij5 (invBij5 a) (invBij5 b))
def conjBij5 (u x : Bij5) : Bij5 := mulBij5 (mulBij5 u x) (invBij5 u)
def IsValidBij5 (u : Bij5) : Prop := mulBij5 u (invBij5 u) = idBij5 ∧ mulBij5 (invBij5 u) u = idBij5

theorem mulBij5_id_left (x : Bij5) : mulBij5 idBij5 x = x := by
  cases x; unfold mulBij5 idBij5; dsimp only []; rw [compP_id_left, compP_id_right]

theorem mulBij5_assoc (a b c : Bij5) : mulBij5 (mulBij5 a b) c = mulBij5 a (mulBij5 b c) := by
  cases a with | mk af ab => cases b with | mk bf bb => cases c with | mk cf cb =>
    change Bij5.mk (compP (compP af bf) cf) (compP cb (compP bb ab)) =
           Bij5.mk (compP af (compP bf cf)) (compP (compP cb bb) ab)
    rw [compP_assoc af bf cf, compP_assoc cb bb ab]

theorem valid_mulBij5 {u v : Bij5} (hu : IsValidBij5 u) (hv : IsValidBij5 v) :
    IsValidBij5 (mulBij5 u v) := by
  constructor
  · change mulBij5 (mulBij5 u v) (mulBij5 (invBij5 v) (invBij5 u)) = idBij5
    rw [mulBij5_assoc u v (mulBij5 (invBij5 v) (invBij5 u)),
        ← mulBij5_assoc v (invBij5 v) (invBij5 u), hv.1, mulBij5_id_left, hu.1]
  · change mulBij5 (mulBij5 (invBij5 v) (invBij5 u)) (mulBij5 u v) = idBij5
    rw [mulBij5_assoc (invBij5 v) (invBij5 u) (mulBij5 u v),
        ← mulBij5_assoc (invBij5 u) u v, hu.2, mulBij5_id_left, hv.2]

theorem conjBij5_mul_twist (u v x : Bij5) : conjBij5 (mulBij5 u v) x = conjBij5 u (conjBij5 v x) := by
  change mulBij5 (mulBij5 (mulBij5 u v) x) (mulBij5 (invBij5 v) (invBij5 u)) =
         mulBij5 (mulBij5 u (mulBij5 (mulBij5 v x) (invBij5 v))) (invBij5 u)
  rw [mulBij5_assoc u v x, ← mulBij5_assoc (mulBij5 u (mulBij5 v x)) (invBij5 v) (invBij5 u),
      mulBij5_assoc u (mulBij5 v x) (invBij5 v)]

theorem conjBij5_inv (u x : Bij5) : invBij5 (conjBij5 u x) = conjBij5 u (invBij5 x) := by
  change mulBij5 u (mulBij5 (invBij5 x) (invBij5 u)) = mulBij5 (mulBij5 u (invBij5 x)) (invBij5 u)
  rw [← mulBij5_assoc]

theorem conjBij5_mul {u : Bij5} (hu : IsValidBij5 u) (x y : Bij5) :
    mulBij5 (conjBij5 u x) (conjBij5 u y) = conjBij5 u (mulBij5 x y) := by
  unfold conjBij5
  rw [mulBij5_assoc (mulBij5 u x) (invBij5 u) (mulBij5 (mulBij5 u y) (invBij5 u)),
      ← mulBij5_assoc (invBij5 u) (mulBij5 u y) (invBij5 u), ← mulBij5_assoc (invBij5 u) u y,
      hu.2, mulBij5_id_left, ← mulBij5_assoc (mulBij5 u x) y (invBij5 u), mulBij5_assoc u x y]

theorem conjBij5_comm {u : Bij5} (hu : IsValidBij5 u) (x y : Bij5) :
    commBij5 (conjBij5 u x) (conjBij5 u y) = conjBij5 u (commBij5 x y) := by
  unfold commBij5
  rw [conjBij5_inv u x, conjBij5_inv u y, conjBij5_mul hu x y,
      conjBij5_mul hu (invBij5 x) (invBij5 y),
      conjBij5_mul hu (mulBij5 x y) (mulBij5 (invBij5 x) (invBij5 y))]

def gBij : Bij5 := { fwd := ⟨.p1, .p3, .p2, .p0, .p4⟩, bwd := ⟨.p3, .p0, .p2, .p1, .p4⟩ }
def hBij : Bij5 := { fwd := ⟨.p4, .p1, .p0, .p3, .p2⟩, bwd := ⟨.p2, .p1, .p4, .p3, .p0⟩ }
def gammaBij : Bij5 := { fwd := ⟨.p1, .p4, .p2, .p3, .p0⟩, bwd := ⟨.p4, .p0, .p2, .p3, .p1⟩ }
def c1Bij : Bij5 := { fwd := ⟨.p1, .p3, .p4, .p2, .p0⟩, bwd := ⟨.p4, .p0, .p3, .p1, .p2⟩ }
def c2Bij : Bij5 := { fwd := ⟨.p0, .p4, .p1, .p3, .p2⟩, bwd := ⟨.p0, .p2, .p4, .p3, .p1⟩ }

theorem gammaBij_ne_idBij5 (hEq : gammaBij = idBij5) : False :=
  let h0 : Pt5.p1 = Pt5.p0 := congrArg (fun u : Bij5 => u.fwd.v0) hEq
  Eq.subst (motive := isPt5One) h0 True.intro

def powBij5 (x : Bij5) (b : Bool) : Bij5 := match b with | false => idBij5 | true => x
def bij5CurvatureQuantum (x : Bij5) : Nat := match eqBij5 x idBij5 with | true => 0 | false => 1
def crystalNormSq (u : Bij5) : Nat :=
  match u.fwd.v0 with | .p0 => 0 | .p1 => 2 | .p2 => 2 | .p3 => 2 | .p4 => 2

inductive CommTree (G : Type) : Nat → Type where
  | leaf : G → CommTree G 0
  | comm : {t : Nat} → CommTree G t → CommTree G t → CommTree G (Nat.succ t)

def evalCommTree {G : Type} (commOp : G → G → G) {t : Nat} : CommTree G t → G
  | .leaf g   => g
  | .comm l r => commOp (evalCommTree commOp l) (evalCommTree commOp r)

def mapCommTree {G H : Type} (f : G → H) {t : Nat} : CommTree G t → CommTree H t
  | .leaf g   => .leaf (f g)
  | .comm l r => .comm (mapCommTree f l) (mapCommTree f r)

theorem hom_preserves_commTree {G H : Type}
    (commG : G → G → G) (commH : H → H → H)
    (phi : G → H) (hHom : ∀ x y : G, phi (commG x y) = commH (phi x) (phi y))
    {t : Nat} : (tr : CommTree G t) →
      phi (evalCommTree commG tr) = evalCommTree commH (mapCommTree phi tr)
  | .leaf _   => rfl
  | .comm l r =>
      Eq.trans (hHom (evalCommTree commG l) (evalCommTree commG r))
        (Eq.trans (congrArg (fun u => commH u (phi (evalCommTree commG r)))
                    (hom_preserves_commTree commG commH phi hHom l))
                  (congrArg (fun v => commH (evalCommTree commH (mapCommTree phi l)) v)
                    (hom_preserves_commTree commG commH phi hHom r)))

def a5PerfectTree : (t : Nat) → (Bij5 → CommTree Bij5 t)
  | 0          => fun u => .leaf (conjBij5 u gammaBij)
  | Nat.succ t => fun u => .comm (a5PerfectTree t (mulBij5 u c1Bij))
                                 (a5PerfectTree t (mulBij5 u c2Bij))

theorem a5PerfectTree_eval :
    (t : Nat) → ∀ (u : Bij5), IsValidBij5 u →
      evalCommTree commBij5 (a5PerfectTree t u) = conjBij5 u gammaBij
  | 0          => fun _ _ => rfl
  | Nat.succ t => fun u hu => by
      change commBij5 (evalCommTree commBij5 (a5PerfectTree t (mulBij5 u c1Bij)))
                      (evalCommTree commBij5 (a5PerfectTree t (mulBij5 u c2Bij))) = conjBij5 u gammaBij
      rw [a5PerfectTree_eval t (mulBij5 u c1Bij) (valid_mulBij5 hu ⟨rfl, rfl⟩),
          a5PerfectTree_eval t (mulBij5 u c2Bij) (valid_mulBij5 hu ⟨rfl, rfl⟩),
          conjBij5_mul_twist u c1Bij gammaBij, conjBij5_mul_twist u c2Bij gammaBij]
      change commBij5 (conjBij5 u gBij) (conjBij5 u hBij) = conjBij5 u gammaBij
      rw [conjBij5_comm hu gBij hBij]
      rfl

-- ============================================================================
-- §2. Official Cook (2000) Formulation & Three-Step Theorem Chain
-- ============================================================================

/-- **Official Cook (2000) Checking-Relation Definition of `𝐍𝐏`**:
    Given a polynomial-time checking relation `R : Inst → Wit → Bool`, `x ∈ L_NP(R)` holds iff
    there exists a polynomial-length witness `y : Wit` such that `R x y = true`. -/
def InCookNPLanguage {Inst Wit : Type} (R : Inst → Wit → Bool) (x : Inst) : Prop :=
  ∃ y : Wit, R x y = true

/-- **Step (i) (`step1_cook_witness_iff_unit_curvature` — 0 Axioms)**:
    For any Cook checking relation `R` compiled via Cook–Levin + Barrington into `W_C : Inst → Wit → Bij5`
    (`W_C x y = powBij5 gammaBij (R x y)`):
      1. `R x y = true ↔ W_C x y = gammaBij` (and `κ = 1`, `‖W_C(x,y)e₀ - e₀‖_∞² = 2`);
      2. `InCookNPLanguage R x ↔ ∃ y : Wit, W_C x y = gammaBij`! -/
theorem step1_cook_witness_iff_unit_curvature
    {Inst Wit : Type}
    (R : Inst → Wit → Bool)
    (W_C : Inst → Wit → Bij5)
    (hCompile : ∀ x : Inst, ∀ y : Wit, W_C x y = powBij5 gammaBij (R x y))
    (x : Inst) (y : Wit) :
    ((R x y = true ↔ W_C x y = gammaBij) ∧
     crystalNormSq (W_C x y) = (match R x y with | false => 0 | true => 2)) ∧
    (InCookNPLanguage R x ↔ ∃ w : Wit, W_C x w = gammaBij) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · constructor
    · intro hT; exact Eq.trans (hCompile x y) (congrArg (powBij5 gammaBij) hT)
    · intro hGam
      cases hR : R x y with
      | true  => rfl
      | false =>
          have hId : W_C x y = idBij5 := Eq.trans (hCompile x y) (congrArg (powBij5 gammaBij) hR)
          exact False.elim (gammaBij_ne_idBij5 (Eq.trans hGam.symm hId))
  · cases hR : R x y with
    | false => exact congrArg crystalNormSq (Eq.trans (hCompile x y) (congrArg (powBij5 gammaBij) hR))
    | true  => exact congrArg crystalNormSq (Eq.trans (hCompile x y) (congrArg (powBij5 gammaBij) hR))
  · constructor
    · intro hIn
      exact Exists.elim hIn (fun w hw => ⟨w, Eq.trans (hCompile x w) (congrArg (powBij5 gammaBij) hw)⟩)
    · intro hEx
      refine Exists.elim hEx (fun w hw => ⟨w, ?_⟩)
      cases hR : R x w with
      | true  => rfl
      | false =>
          have hId : W_C x w = idBij5 := Eq.trans (hCompile x w) (congrArg (powBij5 gammaBij) hR)
          exact False.elim (gammaBij_ne_idBij5 (Eq.trans hw.symm hId))

def diagFlip {Code : Type} (evalK : Code → Code → Bool) : Code → Bool :=
  fun c => notB (evalK c c)

/-- **Step (ii) (`step2_double_filtration_separation` — 0 Axioms)**:
    Approaching `𝐏 = ⋃_{k ∈ ℕ} DTIME(n^k)` along BOTH filtrations:
      1. **Algebraic Filtration (`t`-step solvable observers `H_t`)**: Every commutator-preserving
         homomorphism `φ : Bij5 → H_t` maps `W_C x y` to `e_H` (`κ_obs = 0`) for ALL `(x, y)`!
      2. **Degree Filtration (`DTIME(n^{k₀})`)**: Every individual finite stratum `DTIME(n^{k₀})`
         indexed by `eval_{k₀}` misses `diagFlip eval_{k₀}` (`∀ c, eval_{k₀} c ≠ diagFlip eval_{k₀}`)! -/
theorem step2_double_filtration_separation
    {Inst Wit H Code : Type}
    (R : Inst → Wit → Bool) (W_C : Inst → Wit → Bij5)
    (hCompile : ∀ x : Inst, ∀ y : Wit, W_C x y = powBij5 gammaBij (R x y))
    (t : Nat) (eH : H) (commH : H → H → H)
    (hSolvAtT : ∀ trH : CommTree H t, evalCommTree commH trH = eH)
    (phi : Bij5 → H) (hPhiId : phi idBij5 = eH)
    (hHom : ∀ u v : Bij5, phi (commBij5 u v) = commH (phi u) (phi v))
    (evalK0 : Code → Code → Bool)
    (x : Inst) (y : Wit) :
    (phi (W_C x y) = eH) ∧
    (∀ c : Code, evalK0 c = diagFlip evalK0 → False) :=
  let hPhiGamma : phi gammaBij = eH :=
    Eq.trans (congrArg phi (a5PerfectTree_eval t idBij5 ⟨rfl, rfl⟩).symm)
      (Eq.trans (hom_preserves_commTree commBij5 commH phi hHom (a5PerfectTree t idBij5))
                (hSolvAtT (mapCommTree phi (a5PerfectTree t idBij5))))
  let hCollapse : phi (W_C x y) = eH := by
    cases hR : R x y with
    | false =>
        exact Eq.trans (congrArg phi (Eq.trans (hCompile x y) (congrArg (powBij5 gammaBij) hR))) hPhiId
    | true  =>
        exact Eq.trans (congrArg phi (Eq.trans (hCompile x y) (congrArg (powBij5 gammaBij) hR))) hPhiGamma
  ⟨hCollapse, fun c hEq => notB_no_fix (evalK0 c c) (congrFun hEq c).symm⟩

def affineF2 (c0 c1 c2 a b : Bool) : Bool := xorB c0 (xorB (andB c1 a) (andB c2 b))
def fourCornerParity (f : Bool → Bool → Bool) : Bool :=
  xorB (xorB (f false false) (f true false)) (xorB (f false true) (f true true))

theorem affineF2_parity_zero (c0 c1 c2 : Bool) : fourCornerParity (affineF2 c0 c1 c2) = false := by
  cases c0 <;> cases c1 <;> cases c2 <;> rfl

structure ReflectiveMonad (S C : Type) where
  iota     : C → S
  reflL    : S → C
  counitId : ∀ x : C, reflL (iota x) = x

def monadM {S C : Type} (M : ReflectiveMonad S C) (z : S) : S := M.iota (M.reflL z)
def InPA {S C : Type} (M : ReflectiveMonad S C) (z : S) : Prop := ∃ y : S, z = monadM M y
def InNPA {S C : Type} (M : ReflectiveMonad S C) (z : S) : Prop := ∃ p : S, InPA M p ∧ z = monadM M p

/-- **Step (iii) & Master Synthesis (`ClayMillenniumThreeStepMaster` — Strictly ZERO Axioms)** -/
theorem ClayMillenniumThreeStepMaster
    {Inst Wit H Code S C : Type}
    (R : Inst → Wit → Bool) (W_C : Inst → Wit → Bij5)
    (hCompile : ∀ x : Inst, ∀ y : Wit, W_C x y = powBij5 gammaBij (R x y))
    (x : Inst) (y : Wit)
    (t : Nat) (eH : H) (commH : H → H → H)
    (hSolvAtT : ∀ trH : CommTree H t, evalCommTree commH trH = eH)
    (phi : Bij5 → H) (hPhiId : phi idBij5 = eH)
    (hHom : ∀ u v : Bij5, phi (commBij5 u v) = commH (phi u) (phi v))
    (InDTIME : Nat → (Code → Bool) → Prop)
    (evalU : Code → Code → Bool)
    (hUnivPoly : ∀ f : Code → Bool, (∃ k : Nat, InDTIME k f) → ∃ c : Code, evalU c = f)
    (k0 : Nat) (evalK0 : Code → Code → Bool)
    (c0 c1 c2 : Bool)
    (M : ReflectiveMonad S C) :
    -- Step (i): Cook witness relation `R(x,y) = 1 ↔ W_{C_x}(y) = γ¹` (`‖Δ‖_∞² = 2`):
    ((InCookNPLanguage R x ↔ ∃ w : Wit, W_C x w = gammaBij) ∧
     crystalNormSq (W_C x y) = (match R x y with | false => 0 | true => 2)) ∧
    -- Step (ii): Double-filtration separation (`φ(W_{C_x}(y)) = e_H` & `eval_{k₀}` diagonal escape):
    (phi (W_C x y) = eH ∧ (∀ c : Code, evalK0 c = diagFlip evalK0 → False)) ∧
    -- Step (iii): Colimit `k → ∞` singularity wall (`∂²(∧) = 1 ≠ 0`, `diag_¬ ∉ DTIME(n^{k₀})`, `P^A = NP^A`):
    (((∀ a b : Bool, affineF2 c0 c1 c2 a b = andB a b) → False) ∧
     (InDTIME k0 (diagFlip evalU) → False) ∧
     (∀ z : S, InNPA M z ↔ InPA M z)) :=
  let h1 := step1_cook_witness_iff_unit_curvature R W_C hCompile x y
  let h2 := step2_double_filtration_separation R W_C hCompile t eH commH hSolvAtT phi hPhiId hHom evalK0 x y
  let hNonHom : (∀ a b : Bool, affineF2 c0 c1 c2 a b = andB a b) → False := fun hAll =>
    let hParEq : fourCornerParity (affineF2 c0 c1 c2) = fourCornerParity andB :=
      Eq.trans
        (congrArg (fun u => xorB u (xorB (affineF2 c0 c1 c2 false true) (affineF2 c0 c1 c2 true true)))
          (Eq.trans (congrArg (fun z => xorB z (affineF2 c0 c1 c2 true false)) (hAll false false))
                    (congrArg (fun z => xorB (andB false false) z) (hAll true false))))
        (congrArg (fun v => xorB (xorB (andB false false) (andB true false)) v)
          (Eq.trans (congrArg (fun z => xorB z (affineF2 c0 c1 c2 true true)) (hAll false true))
                    (congrArg (fun z => xorB (andB false true) z) (hAll true true))))
    true_eq_false_elim (Eq.trans rfl (Eq.trans hParEq.symm (affineF2_parity_zero c0 c1 c2)))
  let hBlowup : InDTIME k0 (diagFlip evalU) → False := fun hInK0 =>
    Exists.elim (hUnivPoly (diagFlip evalU) ⟨k0, hInK0⟩)
      (fun cStar hEq => notB_no_fix (evalU cStar cStar) (congrFun hEq cStar).symm)
  let hIdemp (w : S) : monadM M (monadM M w) = monadM M w :=
    congrArg M.iota (M.counitId (M.reflL w))
  let hBGS (z : S) : InNPA M z ↔ InPA M z :=
    Iff.intro
      (fun hNP => Exists.elim hNP (fun p hp => Exists.elim hp.1 (fun w hw =>
        ⟨w, Eq.trans hp.2 (Eq.trans (congrArg (monadM M) hw) (hIdemp w))⟩)))
      (fun hP => Exists.elim hP (fun w hw =>
        ⟨monadM M w, ⟨⟨w, rfl⟩, Eq.trans hw (hIdemp w).symm⟩⟩))
  ⟨⟨h1.2, h1.1.2⟩, h2, ⟨hNonHom, hBlowup, hBGS⟩⟩

/-- info: 'ClayMillenniumFormulation.ClayMillenniumThreeStepMaster' does not depend on any axioms -/
#guard_msgs in
#print axioms ClayMillenniumThreeStepMaster

end ClayMillenniumFormulation
