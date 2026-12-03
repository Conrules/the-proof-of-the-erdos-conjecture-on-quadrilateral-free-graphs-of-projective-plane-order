import ErdosC4
import Lean

/-!
# Audit of Theorem 1.1

The two statements below spell out the manuscript's quantifiers and numerical
formula independently of `ErdosC4.Contract`.
-/

namespace ErdosC4Audit

open SimpleGraph

private def lockedUpper : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    extremalNumber (q ^ 2 + q + 1) (cycleGraph 4) ≤ q * (q + 1) ^ 2 / 2

private def lockedEquality : Prop :=
  ∀ q : ℕ, IsPrimePow q →
    extremalNumber (q ^ 2 + q + 1) (cycleGraph 4) = q * (q + 1) ^ 2 / 2

example : ErdosC4.ErdosUpper = lockedUpper := rfl
example : ErdosC4.ErdosEquality = lockedEquality := rfl

#check (ErdosC4.erdosUpper : lockedUpper)
#check (ErdosC4.erdosEquality : lockedEquality)
#check (ErdosC4.erdos_projective_plane_order : lockedUpper ∧ lockedEquality)

#print axioms ErdosC4.ErdosUpper
#print axioms ErdosC4.ErdosEquality
#print axioms ErdosC4.erdosUpper
#print axioms ErdosC4.erdosEquality
#print axioms ErdosC4.erdos_projective_plane_order

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``ErdosC4.ErdosUpper, ``ErdosC4.ErdosEquality, ``ErdosC4.erdosUpper,
      ``ErdosC4.erdosEquality, ``ErdosC4.erdos_projective_plane_order] do
    for axiomName in ← collectAxioms decl do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom {axiomName} in {decl}"

-- The four orders listed after Theorem 1.1.
example : extremalNumber 57 (cycleGraph 4) = 224 :=
  ErdosC4.erdosEquality 7 (by decide : Nat.Prime 7).isPrimePow

example : extremalNumber 91 (cycleGraph 4) = 450 :=
  ErdosC4.erdosEquality 9 ((isPrimePow_nat_iff 9).mpr ⟨3, 2, by decide, by decide, by decide⟩)

example : extremalNumber 133 (cycleGraph 4) = 792 :=
  ErdosC4.erdosEquality 11 (by decide : Nat.Prime 11).isPrimePow

example : extremalNumber 183 (cycleGraph 4) = 1274 :=
  ErdosC4.erdosEquality 13 (by decide : Nat.Prime 13).isPrimePow

end ErdosC4Audit
