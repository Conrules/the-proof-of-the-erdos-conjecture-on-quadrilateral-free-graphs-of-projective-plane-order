import ErdosC4.Contract
import ErdosC4.IntegerRows
import ErdosC4.SingletonNeighbors
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Erdős projective-plane order bound, degree partition and integer left inverse

The subtypes match `H` and `S` of the revised manuscript. The graph statement
of Lemma 5.1 is applied to the image of each nonempty set of low-degree column
indices. This yields the singleton row needed for integer row generation.
-/

namespace ErdosC4

open Finset
open scoped BigOperators

variable {V : Type*}

/-- The full-degree vertices, whose deficit is zero. -/
abbrev High (r : V → ℤ) := {x : V // r x = 0}

/-- The vertices with strictly positive deficit. -/
abbrev Low (r : V → ℤ) := {x : V // 0 < r x}

/-- Nonnegative deficits partition the vertex set into the two index types. -/
def highLowEquiv (r : V → ℤ) (hr : ∀ x, 0 ≤ r x) : High r ⊕ Low r ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun x := if hx : r x = 0 then .inl ⟨x, hx⟩
    else .inr ⟨x, lt_of_le_of_ne (hr x) (Ne.symm hx)⟩
  left_inv x := by
    cases x with
    | inl x => simp [x.property]
    | inr x => simp [ne_of_gt x.property]
  right_inv x := by
    dsimp only
    split <;> rfl

@[simp] theorem highLowEquiv_apply_inl (r : V → ℤ) (hr : ∀ x, 0 ≤ r x) (x : High r) :
    highLowEquiv r hr (Sum.inl x) = x.val := rfl

@[simp] theorem highLowEquiv_apply_inr (r : V → ℤ) (hr : ∀ x, 0 ≤ r x) (x : Low r) :
    highLowEquiv r hr (Sum.inr x) = x.val := rfl

/-- Each positive-deficit vertex contributes at least one to the total deficit. -/
theorem card_low_le_deficit [Fintype V] (r : V → ℤ) (hr : ∀ x, 0 ≤ r x) :
    (Fintype.card (Low r) : ℤ) ≤ ∑ x, r x := by
  change (Fintype.card {x : V // 0 < r x} : ℤ) ≤ _
  rw [Fintype.card_subtype]
  calc
    _ = ∑ _ ∈ univ.filter (fun x => 0 < r x), (1 : ℤ) := by simp
    _ ≤ ∑ x ∈ univ.filter (fun x => 0 < r x), r x := by
      refine sum_le_sum fun x hx => ?_
      exact (mem_filter.mp hx).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hr x

variable [Fintype V] [DecidableEq V]

/-- The rows of the full-degree to positive-deficit adjacency block generate the integer
column lattice, as witnessed by a left inverse (Lemma 5.1). -/
theorem exists_adjacency_block_int_leftInverse (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V → ℤ) (k : ℤ) (hr : ∀ x, 0 ≤ r x)
    (hdegree : ∀ x, (G.degree x : ℤ) = k - r x) (hdeficit : ∑ x, r x ≤ k - 2)
    (hcodeg : CodegreeOne G) :
    ∃ L : Matrix (Low r) (High r) ℤ,
      L * (G.adjMatrix ℤ).submatrix (Subtype.val : High r → V) (Subtype.val : Low r → V) =
        1 := by
  apply exists_int_leftInverse_of_singleton_rows
  intro T hT
  let e : Low r ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hpos : ∀ p ∈ T.map e, 0 < r p := by
    intro p hp
    obtain ⟨u, _, rfl⟩ := mem_map.mp hp
    exact u.property
  obtain ⟨x, hx, hinter⟩ := exists_zero_deficit_singleton_neighbor G r k hr hdegree
    hdeficit hcodeg (T.map e) hT.map hpos
  obtain ⟨p, hp⟩ := card_eq_one.mp hinter
  have hpmem : p ∈ G.neighborFinset x ∩ T.map e := by rw [hp]; exact mem_singleton_self _
  obtain ⟨hpadj, hpmapped⟩ := mem_inter.mp hpmem
  obtain ⟨s, hs, rfl⟩ := mem_map.mp hpmapped
  refine ⟨⟨x, hx⟩, s, hs, ?_, ?_⟩
  · have hsadj : G.Adj x s.val := (G.mem_neighborFinset x s.val).mp hpadj
    simp [Matrix.submatrix_apply, hsadj]
  · intro t ht hne
    have htnot : ¬G.Adj x t.val := by
      intro htadj
      have hmem : t.val ∈ G.neighborFinset x ∩ T.map e :=
        mem_inter.mpr ⟨(G.mem_neighborFinset x t.val).mpr htadj, mem_map.mpr ⟨t, ht, rfl⟩⟩
      rw [hp] at hmem
      exact hne (Subtype.ext (mem_singleton.mp hmem))
    simp [Matrix.submatrix_apply, htnot]

end ErdosC4

#print axioms ErdosC4.highLowEquiv
#print axioms ErdosC4.card_low_le_deficit
#print axioms ErdosC4.exists_adjacency_block_int_leftInverse
