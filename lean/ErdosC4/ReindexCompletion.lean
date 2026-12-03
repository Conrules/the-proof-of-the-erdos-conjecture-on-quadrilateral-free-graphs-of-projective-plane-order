import ErdosC4.Completion

/-!
# Reindexing for the incidence completion

The reindexing separates the zero-deficit vertices from the positive-deficit
vertices. The hypotheses in the original vertex coordinates are converted
to the block hypotheses of Lemma 5.2.
-/

namespace ErdosC4

open scoped BigOperators Matrix

variable {H S V : Type*} [Fintype H] [Fintype S] [Fintype V]
  [DecidableEq H] [DecidableEq S] [DecidableEq V]

/-- Apply the incidence completion to matrices indexed by an arbitrary finite
vertex type with a specified partition into the two degree classes. -/
theorem exists_projective_matrix_completion_reindex (q : ℕ) (e : H ⊕ S ≃ V)
    (A B : Matrix V V ℤ) (r : V → ℤ) (L : Matrix S H ℤ)
    (hA : A.IsSymm) (hDiag : ∀ i, A i i = 0) (hBsym : B.IsSymm)
    (hB : B = Matrix.of (fun _ _ => (1 : ℤ)) + (q : ℤ) • 1 - Matrix.diagonal r - A * A)
    (hrH : ∀ h : H, r (e (.inl h)) = 0)
    (hHH : ∀ i j : H, B (e (.inl i)) (e (.inl j)) = 0)
    (hLU : L * A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) = 1)
    (hCom : ∀ i j : H, (A * B - B * A) (e (.inl i)) (e (.inl j)) = 0)
    (hBRows : ∀ i : H, ∑ y, B (e (.inl i)) y = ∑ y, A (e (.inl i)) y * r y)
    (hARows : ∀ i, ∑ j, A i j = (q : ℤ) + 1 - r i) :
    ∃ M : Matrix (H ⊕ S) (H ⊕ S) ℤ,
      M.IsSymm ∧
      M * M = (q : ℤ) • 1 + Matrix.of (fun _ _ => (1 : ℤ)) ∧
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      M *ᵥ (fun _ => 1) = (fun _ => (q : ℤ) + 1) ∧
      M.trace ≤ (Fintype.card S : ℤ) := by
  let P := A.submatrix e e
  let Q := B.submatrix e e
  let rS : S → ℤ := fun s => r (e (.inr s))
  have hPSym : P.IsSymm := hA.submatrix e
  have hQSym : Q.IsSymm := hBsym.submatrix e
  have hPDiag (i : H ⊕ S) : P i i = 0 := hDiag (e i)
  have hr : r ∘ e = Sum.elim (0 : H → ℤ) rS := by
    funext x
    cases x with
    | inl h => exact hrH h
    | inr s => rfl
  have hQ : Q = Matrix.of (fun _ _ => (1 : ℤ)) + (q : ℤ) • 1 -
      Matrix.diagonal (Sum.elim (0 : H → ℤ) rS) - P * P := by
    change B.submatrix e e = _
    rw [hB]
    change (Matrix.of (fun _ _ => 1) : Matrix V V ℤ).submatrix e e +
      (q : ℤ) • ((1 : Matrix V V ℤ).submatrix e e) -
      (Matrix.diagonal r).submatrix e e - (A * A).submatrix e e = _
    rw [Matrix.submatrix_one_equiv, Matrix.submatrix_diagonal_equiv, hr,
      ← Matrix.submatrix_mul_equiv A A e e e]
    rfl
  have hQHH : Q.toBlocks₁₁ = 0 := Matrix.ext fun i j => hHH i j
  have hLP : L * P.toBlocks₁₂ = 1 := hLU
  have hPQ : P.toBlocks₁₂ * Q.toBlocks₁₂ᵀ = Q.toBlocks₁₂ * P.toBlocks₁₂ᵀ := by
    ext i j
    have heq : (P * Q) (.inl i) (.inl j) = (Q * P) (.inl i) (.inl j) := by
      change (A.submatrix e e * B.submatrix e e) (.inl i) (.inl j) =
        (B.submatrix e e * A.submatrix e e) (.inl i) (.inl j)
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      exact sub_eq_zero.mp (hCom i j)
    have hz₁ : ∑ h : H, P (.inl i) (.inl h) * Q (.inl h) (.inl j) = 0 := by
      have hz (h : H) : Q (.inl h) (.inl j) = 0 := hHH h j
      simp [hz]
    have hz₂ : ∑ h : H, Q (.inl i) (.inl h) * P (.inl h) (.inl j) = 0 := by
      have hz (h : H) : Q (.inl i) (.inl h) = 0 := hHH i h
      simp [hz]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, hz₁, hz₂, zero_add] at heq
    simp_rw [hQSym.apply (Sum.inl j) (Sum.inr _), hPSym.apply (Sum.inl j) (Sum.inr _)] at heq
    exact heq
  have hQRows : Q.toBlocks₁₂ *ᵥ (fun _ => 1) = P.toBlocks₁₂ *ᵥ rS := by
    funext i
    change (∑ s : S, B (e (.inl i)) (e (.inr s)) * 1) =
      ∑ s : S, A (e (.inl i)) (e (.inr s)) * r (e (.inr s))
    have h := hBRows i
    rw [← e.sum_comp (fun y => B (e (.inl i)) y),
      ← e.sum_comp (fun y => A (e (.inl i)) y * r y)] at h
    simpa [Fintype.sum_sum_type, hHH, hrH] using h
  have hPRows : P *ᵥ (fun _ => 1) = (fun _ => (q : ℤ) + 1) -
      Sum.elim (0 : H → ℤ) rS := by
    funext i
    have h := hARows (e i)
    rw [← e.sum_comp (fun y => A (e i) y)] at h
    change (∑ j : H ⊕ S, A (e i) (e j) * 1) =
      (q : ℤ) + 1 - Sum.elim (0 : H → ℤ) rS i
    rw [← hr]
    simpa using h
  obtain ⟨M, hSym, hSq, hZeroOne, hRows, hTrace, _⟩ :=
    exists_projective_matrix_completion q P Q rS L hPSym hPDiag hQ hQHH hLP hPQ hQRows hPRows
  exact ⟨M, hSym, hSq, hZeroOne, hRows, hTrace⟩

end ErdosC4
