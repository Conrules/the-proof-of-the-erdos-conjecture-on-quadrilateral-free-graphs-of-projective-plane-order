import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! The adjacency and missing-common-neighbor identities of §3 of the revised manuscript. -/
open Finset Matrix
open scoped Matrix

namespace ErdosC4

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The integer matrix with every entry equal to one. -/
def onesMatrix (V : Type*) : Matrix V V ℤ := Matrix.of (fun _ _ => 1)

/-- The deficits relative to row sum k. -/
def degreeDeficit (k : ℤ) (x : V) : ℤ := k - G.degree x

/-- The indicator of pairs without a common neighbor, with zero diagonal. -/
def missingMatrix (q : ℤ) (r : V → ℤ) : Matrix V V ℤ :=
  onesMatrix V + q • (1 : Matrix V V ℤ) - diagonal r -
    G.adjMatrix ℤ * G.adjMatrix ℤ

omit [Fintype V] [DecidableEq V] in
@[simp] theorem onesMatrix_apply (i j : V) : onesMatrix V i j = 1 := rfl

omit [Fintype V] [DecidableEq V] in
theorem adj_symm_apply (i j : V) : G.adjMatrix ℤ i j = G.adjMatrix ℤ j i := by
  simp only [SimpleGraph.adjMatrix_apply, show G.Adj i j ↔ G.Adj j i from G.adj_comm i j]

omit [DecidableEq V] in
theorem adj_row_sum (i : V) : ∑ j, G.adjMatrix ℤ i j = (G.degree i : ℤ) := by
  classical
  simp only [SimpleGraph.adjMatrix_apply, ← Finset.sum_filter]
  simp [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]

theorem adj_sq_apply (i j : V) :
    (G.adjMatrix ℤ * G.adjMatrix ℤ) i j =
      ((G.neighborFinset i ∩ G.neighborFinset j).card : ℤ) := by
  classical
  rw [Matrix.mul_apply]
  simp only [SimpleGraph.adjMatrix_apply, show ∀ x : V, G.Adj x j ↔ G.Adj j x
    from fun x => G.adj_comm x j]
  have hout : ∀ x : V, (if G.Adj i x then (1 : ℤ) else 0) *
      (if G.Adj j x then 1 else 0) = (if G.Adj i x ∧ G.Adj j x then 1 else 0) := by
    intro x
    split_ifs <;> simp_all
  have hf : Finset.univ.filter (fun x => G.Adj i x ∧ G.Adj j x) =
      G.neighborFinset i ∩ G.neighborFinset j := by
    ext x
    simp
  simp only [hout, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hf]

theorem missing_diag (q : ℤ) (v : V) :
    missingMatrix G q (degreeDeficit G (q + 1)) v v = 0 := by
  simp only [missingMatrix, Matrix.sub_apply, Matrix.add_apply, onesMatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, adj_sq_apply,
    Finset.inter_self, SimpleGraph.card_neighborFinset_eq_degree, degreeDeficit, smul_eq_mul]
  simp
  ring

theorem missing_offDiag (q : ℤ) (r : V → ℤ) {i j : V} (hij : i ≠ j) :
    missingMatrix G q r i j =
      1 - ((G.neighborFinset i ∩ G.neighborFinset j).card : ℤ) := by
  simp only [missingMatrix, Matrix.sub_apply, Matrix.add_apply, onesMatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, if_neg hij, adj_sq_apply,
    smul_zero, add_zero, sub_zero]

theorem missing_symm (q : ℤ) (r : V → ℤ) (i j : V) :
    missingMatrix G q r i j = missingMatrix G q r j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · rw [missing_offDiag G q r hij, missing_offDiag G q r (Ne.symm hij), Finset.inter_comm]

theorem missing_binary (q : ℤ)
    (hcodeg : ∀ {x y z w : V}, x ≠ y → G.Adj x z → G.Adj y z →
      G.Adj x w → G.Adj y w → z = w) (i j : V) :
    missingMatrix G q (degreeDeficit G (q + 1)) i j = 0 ∨
      missingMatrix G q (degreeDeficit G (q + 1)) i j = 1 := by
  by_cases hij : i = j
  · subst j
    exact Or.inl (missing_diag G q i)
  · rw [missing_offDiag G q _ hij]
    have hcard : (G.neighborFinset i ∩ G.neighborFinset j).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro z hz w hw
      have hz' : G.Adj i z ∧ G.Adj j z := by simpa using hz
      have hw' : G.Adj i w ∧ G.Adj j w := by simpa using hw
      exact hcodeg hij hz'.1 hz'.2 hw'.1 hw'.2
    omega

theorem missing_no_common_neighbor (q : ℤ) (i j : V)
    (h : missingMatrix G q (degreeDeficit G (q + 1)) i j = 1) :
    ¬ ∃ p, G.Adj i p ∧ G.Adj j p := by
  by_cases hij : i = j
  · subst j
    rw [missing_diag G] at h
    omega
  · rw [missing_offDiag G q _ hij] at h
    rintro ⟨p, hp⟩
    have hmem : p ∈ G.neighborFinset i ∩ G.neighborFinset j := by simpa using hp
    have := Finset.card_pos.mpr ⟨p, hmem⟩
    omega

theorem missing_row_sum (q : ℤ) (hcard : (Fintype.card V : ℤ) + q = (q + 1)^2)
    (i : V) :
    ∑ j, missingMatrix G q (degreeDeficit G (q + 1)) i j =
      q * degreeDeficit G (q + 1) i +
        ∑ j, G.adjMatrix ℤ i j * degreeDeficit G (q + 1) j := by
  classical
  have hsquare : ∑ j, (G.adjMatrix ℤ * G.adjMatrix ℤ) i j =
      ∑ j, G.adjMatrix ℤ i j * (G.degree j : ℤ) := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, adj_row_sum G]
  have hid : ∑ j : V, (q • (1 : Matrix V V ℤ)) i j = q := by
    simp [Matrix.one_apply, Matrix.smul_apply, mul_ite]
  have hd : ∑ j : V, diagonal (degreeDeficit G (q + 1)) i j =
      degreeDeficit G (q + 1) i := by simp [Matrix.diagonal_apply]
  calc
    _ = (Fintype.card V : ℤ) + q - degreeDeficit G (q + 1) i -
        ∑ j, G.adjMatrix ℤ i j * (G.degree j : ℤ) := by
      simp only [missingMatrix, Matrix.sub_apply, Matrix.add_apply, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, onesMatrix_apply, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, hid, hd, hsquare]
    _ = _ := by
      simp only [degreeDeficit, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        adj_row_sum G]
      nlinarith only [hcard]

theorem missing_commutator (q : ℤ) (r : V → ℤ) (i j : V) :
    (G.adjMatrix ℤ * missingMatrix G q r) i j -
      (missingMatrix G q r * G.adjMatrix ℤ) i j =
      (G.degree i : ℤ) - G.degree j + G.adjMatrix ℤ i j * (r i - r j) := by
  classical
  let A := G.adjMatrix ℤ
  have hmat : A * missingMatrix G q r - missingMatrix G q r * A =
      A * onesMatrix V - onesMatrix V * A - (A * diagonal r - diagonal r * A) := by
    dsimp [missingMatrix, A]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, mul_assoc]
    abel
  have hleft : (A * onesMatrix V) i j = (G.degree i : ℤ) := by
    simp only [A, Matrix.mul_apply, onesMatrix_apply, mul_one]
    exact adj_row_sum G i
  have hright : (onesMatrix V * A) i j = (G.degree j : ℤ) := by
    simp only [A, Matrix.mul_apply, onesMatrix_apply, one_mul]
    conv_lhs => enter [2, x]; rw [adj_symm_apply G x j]
    exact adj_row_sum G j
  change (A * missingMatrix G q r - missingMatrix G q r * A) i j = _
  rw [hmat]
  simp only [Matrix.sub_apply, hleft, hright, Matrix.mul_diagonal, Matrix.diagonal_mul]
  dsimp [A]
  ring

theorem missing_deficit_commutator (q : ℤ) (i j : V) :
    let r := degreeDeficit G (q+1)
    (G.adjMatrix ℤ * missingMatrix G q r) i j -
      (missingMatrix G q r * G.adjMatrix ℤ) i j =
      (1 - G.adjMatrix ℤ i j) * (r j - r i) := by
  dsimp only
  rw [missing_commutator G]
  simp only [degreeDeficit]
  ring

end ErdosC4
