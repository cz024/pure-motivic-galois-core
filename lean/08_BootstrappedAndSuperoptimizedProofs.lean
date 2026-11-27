set_option linter.unusedVariables false
set_option linter.defProp false

def H_0 := fun (x0 : Prop) => fun (x1 : Prop) => fun (x2 : Prop) => fun (x3 : x0 → x1) => fun (x4 : x1 → x2) => fun (x5 : x0) => x4 (x3 x5)

/-- info: 'H_0' does not depend on any axioms -/
#guard_msgs in
#print axioms H_0

def H_1 := fun (x0 : Prop) => fun (x1 : Prop) => fun (x2 : Prop) => fun (x3 : x0 → x1 → x2) => fun (x4 : x0 → x1) => fun (x5 : x0) => x3 x5 (x4 x5)

/-- info: 'H_1' does not depend on any axioms -/
#guard_msgs in
#print axioms H_1

def H_2 := fun (x0 : Type) => fun (x1 : x0 → Prop) => fun (x2 : x0 → Prop) => fun (x3 : ∀ (x3 : x0), (x1 x3) → x2 x3) => fun (x4 : ∀ (x4 : x0), x1 x4) => fun (x5 : x0) => x3 x5 (x4 x5)

/-- info: 'H_2' does not depend on any axioms -/
#guard_msgs in
#print axioms H_2

def H_20 := fun (x0 : Prop) => fun (x1 : Prop) => fun (x2 : And x0 x1) => @And.intro x1 x0 (@And.right x0 x1 x2) (@And.left x0 x1 x2)

/-- info: 'H_20' does not depend on any axioms -/
#guard_msgs in
#print axioms H_20

def H_21 := fun (x0 : Prop) => fun (x1 : Prop) => fun (x2 : Or x0 x1) => @Or.elim x0 x1 (Or x1 x0) x2 (fun (x3 : x0) => @Or.inr x1 x0 x3) (fun (x3 : x1) => @Or.inl x1 x0 x3)

/-- info: 'H_21' does not depend on any axioms -/
#guard_msgs in
#print axioms H_21

def H_22 := fun (x0 : Prop) => fun (x1 : Prop) => fun (x2 : x0 → x1) => fun (x3 : Not x1) => fun (x4 : x0) => x3 (x2 x4)

/-- info: 'H_22' does not depend on any axioms -/
#guard_msgs in
#print axioms H_22

def H_23 := fun (x0 : Prop) => fun (x1 : ∀ (x1 : Prop), (x0 → x1) → x1) => x1 x0 (fun (x2 : x0) => x2)

/-- info: 'H_23' does not depend on any axioms -/
#guard_msgs in
#print axioms H_23

def H_24 := fun (x0 : Prop) => fun (x1 : Prop) => fun (x2 : x0) => fun (x3 : x0 → x1) => x3 x2

/-- info: 'H_24' does not depend on any axioms -/
#guard_msgs in
#print axioms H_24

theorem self_meridian_transitivity : ∀ (A : Prop), ∀ (B : Prop), ∀ (C : Prop), (A → B) → (B → C) → A → C := H_0

/-- info: 'self_meridian_transitivity' does not depend on any axioms -/
#guard_msgs in
#print axioms self_meridian_transitivity

theorem self_s_combinator_lift : ∀ (A : Prop), ∀ (B : Prop), ∀ (C : Prop), (A → B → C) → (A → B) → A → C := H_1

/-- info: 'self_s_combinator_lift' does not depend on any axioms -/
#guard_msgs in
#print axioms self_s_combinator_lift

theorem self_yoneda_north_pole_reflection : ∀ (A : Prop), (∀ (R : Prop), (A → R) → R) → A := H_23

/-- info: 'self_yoneda_north_pole_reflection' does not depend on any axioms -/
#guard_msgs in
#print axioms self_yoneda_north_pole_reflection

theorem self_dependent_pi_distribution : ∀ (U : Type), ∀ (P : U → Prop), ∀ (Q : U → Prop), (∀ (x : U), (P x) → Q x) → (∀ (x : U), P x) → ∀ (x : U), Q x := H_2

/-- info: 'self_dependent_pi_distribution' does not depend on any axioms -/
#guard_msgs in
#print axioms self_dependent_pi_distribution

theorem self_conjunction_symmetry : ∀ (P : Prop), ∀ (Q : Prop), (And P Q) → And Q P := H_20

/-- info: 'self_conjunction_symmetry' does not depend on any axioms -/
#guard_msgs in
#print axioms self_conjunction_symmetry

theorem self_disjunction_symmetry : ∀ (P : Prop), ∀ (Q : Prop), (Or P Q) → Or Q P := H_21

/-- info: 'self_disjunction_symmetry' does not depend on any axioms -/
#guard_msgs in
#print axioms self_disjunction_symmetry

theorem self_contrapositive_duality : ∀ (P : Prop), ∀ (Q : Prop), (P → Q) → (Not Q) → Not P := H_22

/-- info: 'self_contrapositive_duality' does not depend on any axioms -/
#guard_msgs in
#print axioms self_contrapositive_duality

theorem self_modus_ponens_witness : ∀ (X : Prop), ∀ (Y : Prop), X → (X → Y) → Y := H_24

/-- info: 'self_modus_ponens_witness' does not depend on any axioms -/
#guard_msgs in
#print axioms self_modus_ponens_witness


set_option linter.unusedVariables false

/-- Condensed `S4 + S3` Meridian Transitivity Handle `H_0` crystallized across all 5 global descent proofs! -/
def H_trans_global : ∀ (A : Prop), ∀ (B : Prop), ∀ (C : Prop), (A → B) → (B → C) → A → C :=
  fun (A : Prop) => fun (B : Prop) => fun (C : Prop) => fun (f : A → B) => fun (g : B → C) => fun (x : A) => g (f x)

/-- info: 'H_trans_global' does not depend on any axioms -/
#guard_msgs in
#print axioms H_trans_global

theorem proof_layer_sheaf_gluing_descent : ∀ (U0 : Prop), ∀ (U1 : Prop), ∀ (H0 : Prop), (U0 → H0) → (U1 → U0) → ((∀ (A : Prop), ∀ (B : Prop), ∀ (C : Prop), (A → B) → (B → C) → A → C) → U1) → H0 := fun (U0 : Prop) => fun (U1 : Prop) => fun (H0 : Prop) => fun (r0 : U0 → H0) => fun (r1 : U1 → U0) => fun (sec : (∀ (A : Prop), ∀ (B : Prop), ∀ (C : Prop), (A → B) → (B → C) → A → C) → U1) => r0 (r1 (sec H_trans_global))

/-- info: 'proof_layer_sheaf_gluing_descent' does not depend on any axioms -/
#guard_msgs in
#print axioms proof_layer_sheaf_gluing_descent

theorem proof_layer_les_connecting_exact : ∀ (H0Q : Prop), ∀ (ObsH1 : Prop), ∀ (GlobalH0 : Prop), (H0Q → ObsH1) → (ObsH1 → GlobalH0) → ((∀ (A : Prop), ∀ (B : Prop), ∀ (C : Prop), (A → B) → (B → C) → A → C) → H0Q) → GlobalH0 := fun (H0Q : Prop) => fun (ObsH1 : Prop) => fun (GlobalH0 : Prop) => fun (d0 : H0Q → ObsH1) => fun (lift : ObsH1 → GlobalH0) => fun (sq : (∀ (A : Prop), ∀ (B : Prop), ∀ (C : Prop), (A → B) → (B → C) → A → C) → H0Q) => lift (d0 (sq H_trans_global))

/-- info: 'proof_layer_les_connecting_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms proof_layer_les_connecting_exact

theorem proof_layer_frobenius_fixed_section : ∀ (Bun : Prop), ∀ (PhiInv : Prop), (Bun → PhiInv) → ((∀ (A : Prop), ∀ (B : Prop), ∀ (C : Prop), (A → B) → (B → C) → A → C) → Bun) → PhiInv := fun (Bun : Prop) => fun (PhiInv : Prop) => fun (h : Bun → PhiInv) => fun (eb : (∀ (A : Prop), ∀ (B : Prop), ∀ (C : Prop), (A → B) → (B → C) → A → C) → Bun) => h (eb H_trans_global)

/-- info: 'proof_layer_frobenius_fixed_section' does not depend on any axioms -/
#guard_msgs in
#print axioms proof_layer_frobenius_fixed_section

theorem proof_layer_galois_quotient_guidance : ∀ (GalAct : Prop), ∀ (LocalFF : Prop), ∀ (GlobalH0 : Prop), (LocalFF → GlobalH0) → (GalAct → LocalFF) → ((∀ (A : Prop), ∀ (B : Prop), ∀ (C : Prop), (A → B) → (B → C) → A → C) → GalAct) → GlobalH0 := fun (GalAct : Prop) => fun (LocalFF : Prop) => fun (GlobalH0 : Prop) => fun (glue : LocalFF → GlobalH0) => fun (guide : GalAct → LocalFF) => fun (orb : (∀ (A : Prop), ∀ (B : Prop), ∀ (C : Prop), (A → B) → (B → C) → A → C) → GalAct) => glue (guide (orb H_trans_global))

/-- info: 'proof_layer_galois_quotient_guidance' does not depend on any axioms -/
#guard_msgs in
#print axioms proof_layer_galois_quotient_guidance

theorem proof_layer_compact_adelic_reciprocity : ∀ (PlaceP : Prop), ∀ (PlaceInf : Prop), (PlaceP → PlaceInf) → ((∀ (A : Prop), ∀ (B : Prop), ∀ (C : Prop), (A → B) → (B → C) → A → C) → PlaceP) → PlaceInf := fun (PlaceP : Prop) => fun (PlaceInf : Prop) => fun (recip : PlaceP → PlaceInf) => fun (finObs : (∀ (A : Prop), ∀ (B : Prop), ∀ (C : Prop), (A → B) → (B → C) → A → C) → PlaceP) => recip (finObs H_trans_global)

/-- info: 'proof_layer_compact_adelic_reciprocity' does not depend on any axioms -/
#guard_msgs in
#print axioms proof_layer_compact_adelic_reciprocity

