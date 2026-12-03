import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Integer row generation and symmetric completion

The last part of Lemma 5.1 gives an integer left inverse for the rectangular
adjacency block. Lemma 5.2 uses that inverse to construct the correction block.
-/

namespace ErdosC4

open scoped BigOperators Matrix

variable {H S : Type*} [Fintype H] [Fintype S] [DecidableEq S]

/-- A singleton row on every nonempty set of columns yields an integer left
inverse. The entries in that row outside the chosen set may be any integers. -/
theorem exists_int_leftInverse_of_singleton_rows (U : Matrix H S ℤ)
    (hSingle : ∀ T : Finset S, T.Nonempty →
      ∃ h : H, ∃ s ∈ T, U h s = 1 ∧ ∀ t ∈ T, t ≠ s → U h t = 0) :
    ∃ L : Matrix S H ℤ, L * U = 1 := by
  classical
  let combine := Fintype.linearCombination ℤ fun h : H => U h
  let rows := LinearMap.range combine
  have hrow (h : H) : U h ∈ rows := by
    change U h ∈ LinearMap.range (Fintype.linearCombination ℤ (fun h : H => U h))
    rw [Fintype.range_linearCombination]
    exact Submodule.subset_span (Set.mem_range_self h)
  have hbasis (s : S) : Pi.single s (1 : ℤ) ∈ rows := by
    by_contra hbad
    let T : Finset S := Finset.univ.filter fun t => Pi.single t (1 : ℤ) ∉ rows
    have hT : T.Nonempty := ⟨s, by simpa [T] using hbad⟩
    obtain ⟨h, t, ht, hOne, hZero⟩ := hSingle T hT
    have htBad : Pi.single t (1 : ℤ) ∉ rows := by simpa [T] using ht
    let F := Finset.univ.filter fun x : S => x ∉ T
    let rest : S → ℤ := ∑ x ∈ F, U h x • Pi.single x (1 : ℤ)
    have hrest : rest ∈ rows := by
      apply rows.sum_mem
      intro x hx
      apply rows.smul_mem
      have hnot : x ∉ T := (Finset.mem_filter.mp hx).2
      simpa [T] using hnot
    have hsplit : U h = Pi.single t (1 : ℤ) + rest := by
      funext x
      have hrestAt : rest x = if x ∈ T then 0 else U h x := by
        simp [rest, Finset.sum_apply, Pi.single_apply, F, mul_ite]
      change U h x = (Pi.single t (1 : ℤ) : S → ℤ) x + rest x
      rw [hrestAt]
      by_cases hxt : x = t
      · subst x
        simp [ht, hOne]
      · by_cases hx : x ∈ T
        · simp [Pi.single_eq_of_ne hxt, hx, hZero x hx hxt]
        · simp [Pi.single_eq_of_ne hxt, hx]
    apply htBad
    simpa only [hsplit, add_sub_cancel_right] using rows.sub_mem (hrow h) hrest
  have hex (s : S) : ∃ l : H → ℤ, combine l = Pi.single s (1 : ℤ) := hbasis s
  choose coeff hcoeff using hex
  refine ⟨Matrix.of coeff, ?_⟩
  ext s t
  have hv := congrFun (hcoeff s) t
  simpa [combine, Matrix.mul_apply, Fintype.linearCombination_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.one_apply, Pi.single_apply, eq_comm] using hv

/-- The block commutator relation makes the correction formed with the integer
left inverse symmetric and gives the required product with the old block. -/
theorem int_completion_block (U W : Matrix H S ℤ) (L : Matrix S H ℤ)
    (hLU : L * U = 1) (h : U * Wᵀ = W * Uᵀ) :
    (L * W).IsSymm ∧ U * (L * W) = W := by
  have hUL : Uᵀ * Lᵀ = 1 := by rw [← Matrix.transpose_mul, hLU, Matrix.transpose_one]
  have hWL : U * (Wᵀ * Lᵀ) = W := by
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, hUL, Matrix.mul_one]
  have hD : Wᵀ * Lᵀ = L * W := by
    conv_rhs => rw [← hWL, ← Matrix.mul_assoc, hLU, Matrix.one_mul]
  constructor
  · simpa only [Matrix.IsSymm, Matrix.transpose_mul] using hD
  · rw [← hD, hWL]

end ErdosC4
