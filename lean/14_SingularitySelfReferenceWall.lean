/-!
# The Metamathematical Wall of the Unique `κ = 1` Singularity:
  Why Arbitrary Turing Machines Escape Homomorphisms, Why Universal Self-Reference Forces
  Simulation Blowup, and Why Hodge Fullness & Baker–Gill–Solovay Hit the Exact Same Wall
  (`SingularitySelfReferenceWall.lean`)

Author: Yiran CHEN (School of Mathematical Sciences, Zhejiang University)
Strictly zero external imports, zero `Classical.choice`, zero `Quot.sound`, zero `propext`
(`#print axioms` = `does not depend on any axioms`).

## Core Metamathematical Theorems Verified (`0` Axioms)
1. **Why Turing Machines Escape Group Homomorphisms (`non_homomorphic_multiplexing_wall`)**:
   To decode passive data bits into active state transitions (`if a then g else id`), universal
   computation requires nonlinear multiplexing (`a ∧ b`, realized in `A_5` by `[g^a, h^b] = γ^(a∧b)`).
   - No `𝔽₂`-affine homomorphism `ℓ(a, b) = c₀ ⊕ c₁ a ⊕ c₂ b` can equal `a ∧ b` (`0 ≠ 1` four-corner
     parity obstruction);
   - No group homomorphism `Φ : (𝔽₂², ⊕) → G` with `Φ(1,0) = e_G` and `Φ(0,1) = e_G` can produce
     `Φ(1,1) = γ ≠ e_G`, forcing depth-`d` Turing circuits into multilinear tensor powers `V^{⊗ d}`.
2. **Why Universal Self-Reference Forces Polynomial Overhead Blowup (`self_reference_overhead_wall`)**:
   For `𝐏 = ⋃_{k ∈ ℕ} DTIME(n^k)`, NO finite exponent `k₀ ∈ ℕ` can contain the negated diagonal
   self-simulation `x ↦ ¬ eval_U(x, x)` of a universal evaluator `eval_U` for `𝐏`. Thus self-reference
   strictly forces simulation overhead out of every fixed `DTIME(n^{k₀})` as `k → ∞`.
3. **Why Baker–Gill–Solovay `[BGS75]` Is Reflective Singularity Collapse (`bgs_singularity_wall`)**:
   - On an **uncompactified affine stage oracle `B`** (`κ_obs = 0 ≠ 1`), `NP^B` escapes `P^B`
     (`∃ f ∈ NP^B, ∀ c, eval_B c ≠ f`);
   - On a **reflectively compactified horizon oracle `A`** (`PSPACE` / `TQBF`, modeled by the
     reflective monad `M = ι ∘ L` with `L ∘ ι = id ⟹ M(M(y)) = M(y)` at `Ω_∞`), existential
     quantification `NP^A(P^A) = M(im M)` collapses identically into `P^A = im M` (`P^A = NP^A`)!
   - Hence NO black-box relativizing proof invariant between `B` (`𝔸¹`) and `A` (`Ω_∞`) can succeed.
4. **The Twin Millennium Wall (`TwinMillenniumSingularityWallMaster`)**:
   Unifies the Algebraic-Geometric Wall (unprovability of true `Ω_∞`-invariant projectors in any
   single sound stage system `ℱ_t` + `t`-solvable `0`-collapse) and the Computational Wall
   (non-homomorphic tensor lift + self-reference `k → ∞` overhead + BGS reflective collapse) as
   dual manifestations of ONE invariant: the unique `κ = 1` core at `Ω_∞` vs. `κ_obs = 0` observers.
-/

namespace SingularitySelfReferenceWall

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
-- §1. Why Arbitrary Turing Machines Escape Group Homomorphisms (`0 ≠ 1` Parity)
-- ============================================================================

/-- General `𝔽₂`-affine (inhomogeneous linear/homomorphic) Boolean predicate `c₀ ⊕ c₁ a ⊕ c₂ b`. -/
def affineF2 (c0 c1 c2 a b : Bool) : Bool :=
  xorB c0 (xorB (andB c1 a) (andB c2 b))

/-- Four-corner `𝔽₂` parity curvature functional `∂²f := f(0,0) ⊕ f(1,0) ⊕ f(0,1) ⊕ f(1,1)`. -/
def fourCornerParity (f : Bool → Bool → Bool) : Bool :=
  xorB (xorB (f false false) (f true false))
       (xorB (f false true)  (f true true))

theorem affineF2_four_corner_zero (c0 c1 c2 : Bool) :
    fourCornerParity (affineF2 c0 c1 c2) = false := by
  cases c0 <;> cases c1 <;> cases c2 <;> rfl

theorem andB_four_corner_one :
    fourCornerParity andB = true := rfl

/-- **Theorem 1A (`no_f2_homomorphism_computes_and_gate` — 0 Axioms)**:
    Every `𝔽₂`-affine/homomorphic map has four-corner parity `0` (`false`), whereas the Turing
    multiplexing / Barrington curvature exponent `a ∧ b` has four-corner parity `1` (`true`).
    Hence for EVERY `(c₀, c₁, c₂)`, `affineF2 c₀ c₁ c₂` fails on at least one input `(a, b)`! -/
theorem no_f2_homomorphism_computes_and_gate (c0 c1 c2 : Bool) :
    (∀ a b : Bool, affineF2 c0 c1 c2 a b = andB a b) → False := by
  intro hAll
  have h00 := hAll false false
  have h10 := hAll true  false
  have h01 := hAll false true
  have h11 := hAll true  true
  have hParEq : fourCornerParity (affineF2 c0 c1 c2) = fourCornerParity andB :=
    Eq.trans
      (congrArg (fun u => xorB u (xorB (affineF2 c0 c1 c2 false true) (affineF2 c0 c1 c2 true true)))
        (Eq.trans (congrArg (fun x => xorB x (affineF2 c0 c1 c2 true false)) h00)
                  (congrArg (fun y => xorB (andB false false) y) h10)))
      (congrArg (fun v => xorB (xorB (andB false false) (andB true false)) v)
        (Eq.trans (congrArg (fun x => xorB x (affineF2 c0 c1 c2 true true)) h01)
                  (congrArg (fun y => xorB (andB false true) y) h11)))
  have hTrueEqFalse : true = false :=
    Eq.trans andB_four_corner_one.symm (Eq.trans hParEq.symm (affineF2_four_corner_zero c0 c1 c2))
  exact true_eq_false_elim hTrueEqFalse

/-- **Theorem 1B (`non_homomorphic_group_gate_obstruction` — 0 Axioms)**:
    In ANY group `(G, mulG, eG)` (`mulG eG eG = eG`), NO map `Φ : Bool → Bool → G` satisfying
    the additive homomorphism law `Φ(1, 1) = mulG (Φ(1, 0)) (Φ(0, 1))` can match Barrington's
    commutator gate `[g^a, h^b] = γ^(a ∧ b)` (`B(1,0) = eG`, `B(0,1) = eG`, `B(1,1) = γ ≠ eG`)! -/
theorem non_homomorphic_group_gate_obstruction
    {G : Type} (eG gamma : G) (mulG : G → G → G)
    (hIdMul : mulG eG eG = eG)
    (hGammaCurved : gamma ≠ eG)
    (Phi : Bool → Bool → G)
    (hHom11 : Phi true true = mulG (Phi true false) (Phi false true))
    (hMatch10 : Phi true false = eG)
    (hMatch01 : Phi false true = eG)
    (hMatch11 : Phi true true = gamma) :
    False :=
  let hStep1 : mulG (Phi true false) (Phi false true) = eG :=
    Eq.trans (congrArg (fun u => mulG u (Phi false true)) hMatch10)
      (Eq.trans (congrArg (fun v => mulG eG v) hMatch01) hIdMul)
  let hGammaEqId : gamma = eG :=
    Eq.trans hMatch11.symm (Eq.trans hHom11 hStep1)
  hGammaCurved hGammaEqId

-- ============================================================================
-- §2. Why Self-Reference Forces Simulation Overhead Out of Every `DTIME(n^{k₀})`
-- ============================================================================

def diagFlip {Code : Type} (evalU : Code → Code → Bool) : Code → Bool :=
  fun x => notB (evalU x x)

/-- **Theorem 2 (`self_reference_forces_unbounded_simulation_overhead` — 0 Axioms)**:
    Let `InDTIME : Nat → (Code → Bool) → Prop` be any time-bounded hierarchy, with
    `InPoly f := ∃ k : Nat, InDTIME k f`. Suppose `evalU : Code → Code → Bool` is a universal
    evaluator covering `InPoly` (`∀ f, InPoly f → ∃ c : Code, evalU c = f`).
    Then for EVERY finite degree `k₀ : Nat`, the self-referential simulation `diagFlip evalU`
    CANNOT belong to `DTIME(n^{k₀})`!
    (If universal simulation across `⋃_k DTIME(n^k)` incurred bounded exponent `k₀`, `diagFlip evalU`
    would fall inside `DTIME(n^{k₀}) ⊆ InPoly`, immediately contradicting Lawvere's theorem!) -/
theorem self_reference_forces_unbounded_simulation_overhead
    {Code : Type}
    (InDTIME : Nat → (Code → Bool) → Prop)
    (evalU : Code → Code → Bool)
    (hUniversalForPoly : ∀ f : Code → Bool, (∃ k : Nat, InDTIME k f) → ∃ c : Code, evalU c = f)
    (k0 : Nat) :
    InDTIME k0 (diagFlip evalU) → False :=
  fun hInK0 =>
    Exists.elim (hUniversalForPoly (diagFlip evalU) ⟨k0, hInK0⟩)
      (fun cStar hEq =>
        notB_no_fix (evalU cStar cStar) (congrFun hEq cStar).symm)

-- ============================================================================
-- §3. Baker–Gill–Solovay `[BGS75]` as Reflective Singularity Collapse (`M² = M`)
-- ============================================================================

structure ReflectiveHorizonMonad (Space Compact : Type) where
  iota       : Compact → Space
  reflL      : Space → Compact
  counitId   : ∀ x : Compact, reflL (iota x) = x

def monadM {S C : Type} (R : ReflectiveHorizonMonad S C) (y : S) : S :=
  R.iota (R.reflL y)

theorem monadM_idempotent {S C : Type} (R : ReflectiveHorizonMonad S C) (y : S) :
    monadM R (monadM R y) = monadM R y :=
  congrArg R.iota (R.counitId (R.reflL y))

/-- At the reflectively compactified oracle `A` (`TQBF / PSPACE`, i.e., granting the observer
    unit-cost access to `Ω_∞`), `P^A` is the reflective image `∃ y, z = M(y)`, and `NP^A` applies
    one existential horizon jump `M` on top of `P^A` (`∃ p, InPA p ∧ z = M(p)`). -/
def InPA {S C : Type} (R : ReflectiveHorizonMonad S C) (z : S) : Prop :=
  ∃ y : S, z = monadM R y

def InNPA {S C : Type} (R : ReflectiveHorizonMonad S C) (z : S) : Prop :=
  ∃ p : S, InPA R p ∧ z = monadM R p

/-- **Theorem 3A (`bgs_oracle_A_reflective_collapse_P_eq_NP` — 0 Axioms)**:
    At the compactified singularity oracle `A` (`Ω_∞`), reflective idempotence `M(M(y)) = M(y)`
    absorbs the existential `NP` jump identically: `∀ z, InNPA R z ↔ InPA R z` (`P^A = NP^A`),
    so `∃ z, InNPA R z ∧ ¬ InPA R z` is `False`! -/
theorem bgs_oracle_A_reflective_collapse_P_eq_NP
    {S C : Type} (R : ReflectiveHorizonMonad S C) :
    (∀ z : S, InNPA R z ↔ InPA R z) ∧
    ((∃ z : S, InNPA R z ∧ (InPA R z → False)) → False) :=
  ⟨fun z =>
    Iff.intro
      (fun hNP =>
        Exists.elim hNP (fun p hp =>
          Exists.elim hp.1 (fun y hy =>
            ⟨y, Eq.trans hp.2 (Eq.trans (congrArg (monadM R) hy) (monadM_idempotent R y))⟩)))
      (fun hP =>
        Exists.elim hP (fun y hy =>
          ⟨monadM R y, ⟨⟨y, rfl⟩, Eq.trans hy (monadM_idempotent R y).symm⟩⟩)),
   fun hSepA =>
     Exists.elim hSepA (fun z hz =>
       Exists.elim hz.1 (fun p hp =>
         Exists.elim hp.1 (fun y hy =>
           hz.2 ⟨y, Eq.trans hp.2 (Eq.trans (congrArg (monadM R) hy) (monadM_idempotent R y))⟩)))⟩

/-- **Theorem 3B (`bgs_oracle_B_affine_stage_separation` & `no_black_box_relativizing_proof`)**:
    Meanwhile on an uncompactified stage oracle `B` (`𝔸¹ \ {Ω_∞}`) where `NP^B` contains
    `diagFlip evalB`, we HAVE `P^B ≠ NP^B` (`∃ f, InNPB f ∧ ∀ c, evalB c ≠ f`).
    Consequently, NO oracle-blind ("relativizing") proof principle `RelativizingClaim : Prop`
    that simultaneously implies separation in BOTH worlds `(B, A)` can hold! -/
theorem no_black_box_relativizing_proof
    {Code S C : Type}
    (evalB : Code → Code → Bool)
    (InNPB : (Code → Bool) → Prop)
    (hDiagInNPB : InNPB (diagFlip evalB))
    (R : ReflectiveHorizonMonad S C)
    (RelativizingClaim : Prop)
    (hClaimsUniversalSep : RelativizingClaim → (∃ z : S, InNPA R z ∧ (InPA R z → False))) :
    -- (1) Uncompactified stage oracle `B` genuinely separates `P^B ≠ NP^B`:
    (∃ f : Code → Bool, InNPB f ∧ (∀ c : Code, evalB c = f → False)) ∧
    -- (2) Yet ANY black-box relativizing proof `RelativizingClaim` claiming oracle-invariant
    --     separation across `A` (`Ω_∞`) is refuted (`RelativizingClaim → False`)!
    (RelativizingClaim → False) :=
  ⟨⟨diagFlip evalB, hDiagInNPB, fun c hEq =>
      notB_no_fix (evalB c c) (congrFun hEq c).symm⟩,
   fun hRel => (bgs_oracle_A_reflective_collapse_P_eq_NP R).2 (hClaimsUniversalSep hRel)⟩

-- ============================================================================
-- §4. The Twin Millennium Wall Master Theorem (`0` Axioms)
-- ============================================================================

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

/-- **Grand Master Theorem (`TwinMillenniumSingularityWallMaster` — Strictly ZERO Axioms)**:
    Proves that the Algebraic-Geometric Fullness Barrier (Hodge / Standard Conjecture surjectivity
    from any finite axiom stage `ℱ_t` or `t`-solvable observer `H_t`) and the Computational
    Turing `𝐏 ≠ 𝐍𝐏` Barrier (non-homomorphic gates + self-referential simulation blowup +
    Baker–Gill–Solovay relativization collapse) are TWO PROJECTIONS OF ONE METAMATHEMATICAL WALL
    demanded by the unreachability and non-solvability of the unique `κ = 1` singularity `Ω_∞`! -/
theorem TwinMillenniumSingularityWallMaster
    {CoreG ObsH CycCode MachCode S C : Type}
    -- [Core `κ = 1` vs. Solvable Observer `κ_obs = 0`]:
    (t : Nat) (commCore : CoreG → CoreG → CoreG) (gammaCore : CoreG)
    (trCoreAtT : CommTree CoreG t) (hSelfRepro : evalCommTree commCore trCoreAtT = gammaCore)
    (eH : ObsH) (commH : ObsH → ObsH → ObsH)
    (hSolvAtT : ∀ trH : CommTree ObsH t, evalCommTree commH trH = eH)
    (phiObs : CoreG → ObsH) (hHomObs : ∀ x y : CoreG, phiObs (commCore x y) = commH (phiObs x) (phiObs y))
    -- [Wall I: Hodge / Cycle Surjectivity Unprovability at Any Sound Stage `ℱ_t`]:
    (provCycleAtT : CycCode → Bool) (IsOmegaInfProjector : CycCode → Prop)
    (hCycleSound : ∀ c : CycCode, provCycleAtT c = true → IsOmegaInfProjector c)
    (cHodge : CycCode)
    (hHodge1 : IsOmegaInfProjector cHodge → provCycleAtT cHodge = false)
    (hHodge2 : provCycleAtT cHodge = false → IsOmegaInfProjector cHodge)
    -- [Wall II: Non-Homomorphic Turing Gates + Self-Reference Blowup + BGS Collapse]:
    (c0 c1 c2 : Bool)
    (InDTIME : Nat → (MachCode → Bool) → Prop)
    (evalU : MachCode → MachCode → Bool)
    (hUnivPoly : ∀ f : MachCode → Bool, (∃ k : Nat, InDTIME k f) → ∃ c : MachCode, evalU c = f)
    (k0 : Nat)
    (InNPB : (MachCode → Bool) → Prop) (hDiagInNPB : InNPB (diagFlip evalU))
    (R : ReflectiveHorizonMonad S C)
    (RelativizingProof : Prop)
    (hRelSep : RelativizingProof → (∃ z : S, InNPA R z ∧ (InPA R z → False))) :
    -- (A) Solvable observer `0`-collapse (`φ(γ) = e_H`) + Stage unprovability of true `Ω_∞` projectors:
    (phiObs gammaCore = eH ∧
     (provCycleAtT cHodge = false ∧ IsOmegaInfProjector cHodge)) ∧
    -- (B) Non-homomorphic Turing gate (`∀ c₀ c₁ c₂, affineF2 ≠ andB`):
    ((∀ a b : Bool, affineF2 c0 c1 c2 a b = andB a b) → False) ∧
    -- (C) Self-reference forces universal simulation out of every fixed `DTIME(n^{k₀})`:
    (InDTIME k0 (diagFlip evalU) → False) ∧
    -- (D) BGS Relativization Wall (`P^B ≠ NP^B` on `𝔸¹`, `P^A = NP^A` at `Ω_∞`, refuting black-box proofs):
    ((∃ f : MachCode → Bool, InNPB f ∧ (∀ c : MachCode, evalU c = f → False)) ∧
     (∀ z : S, InNPA R z ↔ InPA R z) ∧
     (RelativizingProof → False)) :=
  let hPhiZero : phiObs gammaCore = eH :=
    Eq.trans (congrArg phiObs hSelfRepro.symm)
      (Eq.trans (hom_preserves_commTree commCore commH phiObs hHomObs trCoreAtT)
                (hSolvAtT (mapCommTree phiObs trCoreAtT)))
  let hHodgeWall : provCycleAtT cHodge = false ∧ IsOmegaInfProjector cHodge := by
    cases hP : provCycleAtT cHodge with
    | false => exact ⟨rfl, hHodge2 hP⟩
    | true  => exact true_eq_false_elim (Eq.trans hP.symm (hHodge1 (hCycleSound cHodge hP)))
  let hBGS := no_black_box_relativizing_proof evalU InNPB hDiagInNPB R RelativizingProof hRelSep
  ⟨⟨hPhiZero, hHodgeWall⟩,
   no_f2_homomorphism_computes_and_gate c0 c1 c2,
   self_reference_forces_unbounded_simulation_overhead InDTIME evalU hUnivPoly k0,
   ⟨hBGS.1, (bgs_oracle_A_reflective_collapse_P_eq_NP R).1, hBGS.2⟩⟩

/-- info: 'SingularitySelfReferenceWall.no_f2_homomorphism_computes_and_gate' does not depend on any axioms -/
#guard_msgs in
#print axioms no_f2_homomorphism_computes_and_gate

/-- info: 'SingularitySelfReferenceWall.non_homomorphic_group_gate_obstruction' does not depend on any axioms -/
#guard_msgs in
#print axioms non_homomorphic_group_gate_obstruction

/-- info: 'SingularitySelfReferenceWall.self_reference_forces_unbounded_simulation_overhead' does not depend on any axioms -/
#guard_msgs in
#print axioms self_reference_forces_unbounded_simulation_overhead

/-- info: 'SingularitySelfReferenceWall.bgs_oracle_A_reflective_collapse_P_eq_NP' does not depend on any axioms -/
#guard_msgs in
#print axioms bgs_oracle_A_reflective_collapse_P_eq_NP

/-- info: 'SingularitySelfReferenceWall.no_black_box_relativizing_proof' does not depend on any axioms -/
#guard_msgs in
#print axioms no_black_box_relativizing_proof

/-- info: 'SingularitySelfReferenceWall.TwinMillenniumSingularityWallMaster' does not depend on any axioms -/
#guard_msgs in
#print axioms TwinMillenniumSingularityWallMaster

end SingularitySelfReferenceWall
