import ErdosC4.IntegerRows
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Integer incidence completion

Lemma 5.2 of the revised paper, on a vertex type split into its full-degree
and positive-deficit parts. The supplied integer left inverse replaces the
rank arguments in the paper.
-/

namespace ErdosC4

open scoped BigOperators Matrix

variable {H S : Type*} [Fintype H] [Fintype S] [DecidableEq H] [DecidableEq S]

omit [DecidableEq H] [DecidableEq S] in
private theorem mul_as_blocks (A B : Matrix (H ⊕ S) (H ⊕ S) ℤ) :
    A * B =
      Matrix.fromBlocks
        (A.toBlocks₁₁ * B.toBlocks₁₁ + A.toBlocks₁₂ * B.toBlocks₂₁)
        (A.toBlocks₁₁ * B.toBlocks₁₂ + A.toBlocks₁₂ * B.toBlocks₂₂)
        (A.toBlocks₂₁ * B.toBlocks₁₁ + A.toBlocks₂₂ * B.toBlocks₂₁)
        (A.toBlocks₂₁ * B.toBlocks₁₂ + A.toBlocks₂₂ * B.toBlocks₂₂) := by
  calc
    _ = Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ *
        Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ := by
      rw [Matrix.fromBlocks_toBlocks, Matrix.fromBlocks_toBlocks]
    _ = _ := Matrix.fromBlocks_multiply ..

/-- An integer left inverse for the full-degree-to-deficit block turns the
missing-codegree matrix and its block commutator into a projective incidence
completion. The diagonal is still zero on the full-degree indices. -/
theorem exists_projective_matrix_completion (q : ℕ)
    (A B : Matrix (H ⊕ S) (H ⊕ S) ℤ) (r : S → ℤ) (L : Matrix S H ℤ)
    (hA : A.IsSymm) (hDiag : ∀ v, A v v = 0)
    (hB : B = Matrix.of (fun _ _ => (1 : ℤ)) + (q : ℤ) • 1 -
      Matrix.diagonal (Sum.elim (0 : H → ℤ) r) - A * A)
    (hHH : B.toBlocks₁₁ = 0)
    (hLU : L * A.toBlocks₁₂ = 1)
    (hCom : A.toBlocks₁₂ * B.toBlocks₁₂ᵀ = B.toBlocks₁₂ * A.toBlocks₁₂ᵀ)
    (hW : B.toBlocks₁₂ *ᵥ (fun _ => 1) = A.toBlocks₁₂ *ᵥ r)
    (hRows : A *ᵥ (fun _ => 1) = (fun _ => (q : ℤ) + 1) - Sum.elim (0 : H → ℤ) r) :
    ∃ M : Matrix (H ⊕ S) (H ⊕ S) ℤ,
      M.IsSymm ∧
      M * M = (q : ℤ) • 1 + Matrix.of (fun _ _ => (1 : ℤ)) ∧
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      M *ᵥ (fun _ => 1) = (fun _ => (q : ℤ) + 1) ∧
      M.trace ≤ (Fintype.card S : ℤ) ∧
      M.toBlocks₁₁ = A.toBlocks₁₁ ∧
      M.toBlocks₁₂ = A.toBlocks₁₂ ∧
      M.toBlocks₂₁ = A.toBlocks₂₁ := by
  let U := A.toBlocks₁₂
  let W := B.toBlocks₁₂
  let D := L * W
  let P : Matrix (H ⊕ S) (H ⊕ S) ℤ := Matrix.fromBlocks 0 0 0 D
  let M := A + P
  let J : Matrix (H ⊕ S) (H ⊕ S) ℤ := Matrix.of (fun _ _ => 1)
  let C : Matrix (H ⊕ S) (H ⊕ S) ℤ := (q : ℤ) • 1 + J
  obtain ⟨hD, hUD⟩ := int_completion_block U W L hLU hCom
  change D.IsSymm at hD
  change U * D = W at hUD
  have hDr : D *ᵥ (fun _ => 1) = r := by
    change (L * W) *ᵥ (fun _ => 1) = r
    change W *ᵥ (fun _ => 1) = U *ᵥ r at hW
    rw [← Matrix.mulVec_mulVec, hW, Matrix.mulVec_mulVec, hLU, Matrix.one_mulVec]
  have hP : P.IsSymm := by
    change (Matrix.fromBlocks (0 : Matrix H H ℤ) 0 0 D).IsSymm
    simpa [Matrix.IsSymm, Matrix.fromBlocks_transpose] using hD
  have hM : M.IsSymm := hA.add hP
  have hPvec : P *ᵥ (fun _ => 1) = Sum.elim (0 : H → ℤ) r := by
    change Matrix.fromBlocks (0 : Matrix H H ℤ) 0 0 D *ᵥ (fun _ => 1) = _
    rw [Matrix.fromBlocks_mulVec]
    simp [Function.comp_def, hDr]
  have hMrows : M *ᵥ (fun _ => 1) = (fun _ => (q : ℤ) + 1) := by
    change (A + P) *ᵥ (fun _ => 1) = _
    rw [Matrix.add_mulVec, hRows, hPvec, sub_add_cancel]
  have hrow (i : H ⊕ S) : ∑ j, M i j = (q : ℤ) + 1 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hMrows i
  have hMblocks :
      M = Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ (A.toBlocks₂₂ + D) := by
    calc
      M = Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ + P := by
        rw [Matrix.fromBlocks_toBlocks]
      _ = _ := by
        change _ + Matrix.fromBlocks (0 : Matrix H H ℤ) 0 0 D = _
        rw [Matrix.fromBlocks_add, add_zero, add_zero, add_zero]
  have hM11 : (M * M).toBlocks₁₁ = (A * A).toBlocks₁₁ := by
    rw [hMblocks, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
      mul_as_blocks A A, Matrix.toBlocks_fromBlocks₁₁]
  have hM12 : (M * M).toBlocks₁₂ = (A * A).toBlocks₁₂ + W := by
    rw [hMblocks, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂,
      mul_as_blocks A A, Matrix.toBlocks_fromBlocks₁₂, Matrix.mul_add, ← add_assoc, hUD]
  have hE11base : (A * A).toBlocks₁₁ = C.toBlocks₁₁ := by
    ext i j
    have hb := congrArg (fun N : Matrix (H ⊕ S) (H ⊕ S) ℤ => N (.inl i) (.inl j)) hB
    have hz := congrFun₂ hHH i j
    change B (.inl i) (.inl j) = 0 at hz
    change (A * A) (.inl i) (.inl j) = C (.inl i) (.inl j)
    rw [hz] at hb
    simp only [C, J, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply] at hb ⊢
    have hd : Matrix.diagonal (Sum.elim (0 : H → ℤ) r) (.inl i) (.inl j) = 0 := by
      by_cases hij : i = j
      · subst j
        simp
      · simp [Matrix.diagonal, hij]
    rw [hd] at hb
    omega
  have hE12base : (A * A).toBlocks₁₂ + W = C.toBlocks₁₂ := by
    ext i j
    have hb := congrArg (fun N : Matrix (H ⊕ S) (H ⊕ S) ℤ => N (.inl i) (.inr j)) hB
    change (A * A) (.inl i) (.inr j) + B (.inl i) (.inr j) = C (.inl i) (.inr j)
    simp only [C, J, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply] at hb ⊢
    rw [Matrix.diagonal_apply_ne _ (by simp)] at hb
    omega
  let E := M * M - C
  have hE11 : E.toBlocks₁₁ = 0 := by
    ext i j
    change (M * M) (.inl i) (.inl j) - C (.inl i) (.inl j) = 0
    have h := congrFun₂ (hM11.trans hE11base) i j
    exact sub_eq_zero.mpr h
  have hE12 : E.toBlocks₁₂ = 0 := by
    ext i j
    change (M * M) (.inl i) (.inr j) - C (.inl i) (.inr j) = 0
    have h := congrFun₂ (hM12.trans hE12base) i j
    exact sub_eq_zero.mpr h
  have hEs : E.IsSymm := by
    have hMt : Mᵀ = M := hM
    have hJt : Jᵀ = J := rfl
    change (M * M - C)ᵀ = M * M - C
    rw [Matrix.transpose_sub, Matrix.transpose_mul, hMt]
    simp only [C, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hJt]
  have hE21 : E.toBlocks₂₁ = 0 := by
    ext i j
    change E (.inr i) (.inl j) = 0
    rw [hEs.apply]
    exact congrFun₂ hE12 j i
  have hEblocks : E = Matrix.fromBlocks 0 0 0 E.toBlocks₂₂ := by
    calc
      E = Matrix.fromBlocks E.toBlocks₁₁ E.toBlocks₁₂ E.toBlocks₂₁ E.toBlocks₂₂ :=
        (Matrix.fromBlocks_toBlocks E).symm
      _ = _ := by rw [hE11, hE12, hE21]
  have hMJ : M * J = J * M := by
    ext i j
    simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one, one_mul]
    rw [hrow i]
    calc
      _ = ∑ s, M j s := (hrow j).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        exact hM.apply _ _
  have hMC : M * C = C * M := by
    change M * ((q : ℤ) • (1 : Matrix (H ⊕ S) (H ⊕ S) ℤ) + J) =
      ((q : ℤ) • (1 : Matrix (H ⊕ S) (H ⊕ S) ℤ) + J) * M
    rw [Matrix.mul_add, Matrix.add_mul ((q : ℤ) • (1 : Matrix (H ⊕ S) (H ⊕ S) ℤ)) J M,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hMJ]
  have hME : M * E = E * M := by
    change M * (M * M - C) = (M * M - C) * M
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hMC]
  have hEprod : U * E.toBlocks₂₂ = 0 := by
    have hME' : M * Matrix.fromBlocks 0 0 0 E.toBlocks₂₂ =
        Matrix.fromBlocks 0 0 0 E.toBlocks₂₂ * M :=
      congrArg (fun X => M * X) hEblocks |>.symm.trans
        (hME.trans (congrArg (fun X => X * M) hEblocks))
    rw [hMblocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hME'
    have h := congrArg Matrix.toBlocks₁₂ hME'
    simpa [U] using h
  have hESS : E.toBlocks₂₂ = 0 := by
    calc
      E.toBlocks₂₂ = (L * U) * E.toBlocks₂₂ := by rw [hLU, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, hEprod, Matrix.mul_zero]
  have hEzero : E = 0 := by
    rw [hEblocks, hESS, Matrix.fromBlocks_zero]
  have hMSq : M * M = C := sub_eq_zero.mp hEzero
  have hdiag (i : H ⊕ S) : ∑ j, M i j * M i j = (q : ℤ) + 1 := by
    have hi := congrFun₂ hMSq i i
    rw [Matrix.mul_apply] at hi
    change (∑ j, M i j * M j i) =
      (((q : ℤ) • (1 : Matrix (H ⊕ S) (H ⊕ S) ℤ) + J :
        Matrix (H ⊕ S) (H ⊕ S) ℤ) i i) at hi
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, zsmul_eq_mul, mul_one] at hi
    calc
      _ = ∑ j, M i j * M j i := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hM.apply j i]
      _ = _ := hi
  have h01 (i j : H ⊕ S) : M i j = 0 ∨ M i j = 1 := by
    have hsum : (∑ t, M i t * (M i t - 1)) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hdiag i, hrow i, sub_self]
    have hnonneg (t : H ⊕ S) : 0 ≤ M i t * (M i t - 1) := by
      by_cases h : M i t ≤ 0
      · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have hle := Finset.single_le_sum (fun t _ => hnonneg t) (Finset.mem_univ j)
    rw [hsum] at hle
    rcases mul_eq_zero.mp (le_antisymm hle (hnonneg j)) with hj | hj
    · exact Or.inl hj
    · exact Or.inr (sub_eq_zero.mp hj)
  have hMdiagH (i : H) : M (.inl i) (.inl i) = 0 := by
    change (A + P) (.inl i) (.inl i) = 0
    rw [Matrix.add_apply]
    change A (.inl i) (.inl i) +
      (Matrix.fromBlocks (0 : Matrix H H ℤ) 0 0 D) (.inl i) (.inl i) = 0
    rw [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, add_zero, hDiag]
  have htrace : M.trace ≤ (Fintype.card S : ℤ) := by
    calc
      M.trace = ∑ j : S, M (.inr j) (.inr j) := by
        simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, hMdiagH]
      _ ≤ ∑ _ : S, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro j _
        rcases h01 (.inr j) (.inr j) with h | h <;> omega
      _ = _ := by simp
  refine ⟨M, hM, hMSq, h01, hMrows, htrace, ?_, ?_, ?_⟩ <;> simp [hMblocks]

end ErdosC4
