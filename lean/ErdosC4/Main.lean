import ErdosC4.AbsolutePoints
import ErdosC4.Construction
import ErdosC4.Deficit
import ErdosC4.FullDegree
import ErdosC4.Partition
import ErdosC4.ReindexCompletion

/-! The revised manuscript's Theorem 1.1 in the locked extremal-number formulation. -/

open Finset Matrix
open scoped Matrix

namespace ErdosC4

private theorem twice_edgeTarget (q : ℕ) : 2 * edgeTarget q = q * (q + 1)^2 := by
  obtain ⟨a, ha⟩ : Even (q * (q + 1)^2) := by
    simpa only [pow_two, ← mul_assoc] using (Nat.even_mul_succ_self q).mul_right (q + 1)
  unfold edgeTarget
  omega

/-- The uniform edge bound before passing to the extremal number. -/
theorem card_edges_le_of_codegreeOne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (hq : 2 ≤ q)
    (hc : Fintype.card V = planeOrder q) (hcodeg : CodegreeOne G) :
    G.edgeFinset.card ≤ edgeTarget q := by
  by_contra! htoo
  have hedge : q * (q+1)^2 < 2 * G.edgeFinset.card := by
    rw [← twice_edgeTarget]
    omega
  let k : ℤ := (q : ℤ) + 1
  let j : ℤ := (G.edgeFinset.card : ℤ) - edgeTarget q
  let r : V → ℤ := degreeDeficit G k
  let A : Matrix V V ℤ := G.adjMatrix ℤ
  let B : Matrix V V ℤ := missingMatrix G q r
  have hdegree (x : V) : (G.degree x : ℤ) = k - r x := by simp [r, degreeDeficit]
  have hr (x : V) : 0 ≤ r x := by
    have h := degree_le_of_excess_edges G q hq hc hcodeg hedge x
    dsimp [k, r, degreeDeficit]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  have hj : 1 ≤ j := by
    dsimp [j]
    omega
  have hn : (Fintype.card V : ℤ) = (q : ℤ)^2 + q + 1 := by
    unfold planeOrder at hc
    exact_mod_cast hc
  have hcard : (Fintype.card V : ℤ) + q = ((q : ℤ)+1)^2 := by rw [hn]; ring
  have hsum : ∑ x, r x = (Fintype.card V : ℤ) * k - 2 * (G.edgeFinset.card : ℤ) := by
    simp only [r, degreeDeficit, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
    push_cast
    rfl
  have hdoubled : 2 * (edgeTarget q : ℤ) = (q : ℤ) * (q + 1)^2 := by
    exact_mod_cast twice_edgeTarget q
  have htotal : ∑ x, r x = k - 2*j := by
    rw [hsum, hn]
    dsimp [k, j]
    nlinarith only [hdoubled]
  have hdeficit : ∑ x, r x ≤ k - 2 := by rw [htotal]; omega
  have hdiag (x : V) : B x x = 0 := missing_diag G q x
  have hbinary (x y : V) : B x y = 0 ∨ B x y = 1 := missing_binary G q hcodeg x y
  have hbsymm (x y : V) : B x y = B y x := missing_symm G q r x y
  have hbmissing {x y : V} (h : B x y = 1) : ¬ ∃ p, G.Adj x p ∧ G.Adj y p :=
    missing_no_common_neighbor G q x y h
  have hrow (x : V) : ∑ y, B x y = (q : ℤ) * r x + ∑ y, A x y * r y :=
    missing_row_sum G q hcard x
  have hcomm (x y : V) :
      (A * B) x y - (B * A) x y = (1 - A x y) * (r y - r x) :=
    missing_deficit_commutator G q x y
  have hfull := fullDegree_block_zero G B r (q : ℤ) k j hr hdegree htotal hj
    hdiag hbinary hbsymm hbmissing hcodeg hrow hcomm
  let e := highLowEquiv r hr
  have hrH (x : High r) : r (e (.inl x)) = 0 := x.property
  obtain ⟨L, hL⟩ := exists_adjacency_block_int_leftInverse G r k hr hdegree hdeficit hcodeg
  have hA : A.IsSymm := G.isSymm_adjMatrix
  have hAd (x : V) : A x x = 0 := by simp [A, SimpleGraph.adjMatrix_apply]
  have hBsym : B.IsSymm := by
    ext x y
    exact hbsymm y x
  have hB : B = Matrix.of (fun _ _ => 1) + (q : ℤ) • 1 - Matrix.diagonal r - A*A := rfl
  have hHH (x y : High r) : B (e (.inl x)) (e (.inl y)) = 0 :=
    hfull _ _ (hrH x) (hrH y)
  have hLU : L * A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) = 1 := hL
  have hCom (x y : High r) : (A * B - B * A) (e (.inl x)) (e (.inl y)) = 0 := by
    rw [Matrix.sub_apply, hcomm, hrH x, hrH y, sub_self, mul_zero]
  have hBRows (x : High r) : ∑ y, B (e (.inl x)) y = ∑ y, A (e (.inl x)) y * r y := by
    rw [hrow, hrH x, mul_zero, zero_add]
  have hARows (x : V) : ∑ y, A x y = (q : ℤ) + 1 - r x := by
    exact (adj_row_sum G x).trans (hdegree x)
  obtain ⟨M, hMsymm, hMsq, h01, hMrows, htrace⟩ :=
    exists_projective_matrix_completion_reindex q e A B r L hA hAd hBsym hB hrH
      hHH hLU hCom hBRows hARows
  have hMcard : Fintype.card (High r ⊕ Low r) = q^2 + q + 1 := (Fintype.card_congr e).trans hc
  have hMrow (x : High r ⊕ Low r) : ∑ y, M x y = (q : ℤ) + 1 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hMrows x
  have habs := trace_ge_order_add_one q hq hMcard M hMsymm h01 hMrow hMsq
  have hlow := card_low_le_deficit r hr
  dsimp [k] at hdeficit
  omega

/-- Upper half of Theorem 1.1, valid at every integer order q ≥ 2. -/
theorem erdosUpper : ErdosUpper := by
  intro q hq
  have h := (SimpleGraph.extremalNumber_le_iff (V := Fin (planeOrder q))
    (SimpleGraph.cycleGraph 4) (edgeTarget q)).mpr
  rw [Fintype.card_fin] at h
  apply h
  intro G _ hfree
  exact card_edges_le_of_codegreeOne G q hq (Fintype.card_fin _)
    ((codegreeOne_iff_free_cycleGraph_four G).mpr hfree)

/-- Equality half of Theorem 1.1, for every prime power. -/
theorem erdosEquality : ErdosEquality := by
  classical
  intro q hq
  have hq2 : 2 ≤ q := by
    have := hq.ne_zero
    have := hq.ne_one
    omega
  refine le_antisymm (erdosUpper q hq2) ?_
  obtain ⟨G, hc, he⟩ := exists_graph_on_fin_of_primePow q hq
  have hCard : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  rw [hCard, ← twice_edgeTarget] at he
  have hFree := (codegreeOne_iff_free_cycleGraph_four G).mp hc
  have hh := SimpleGraph.card_edgeFinset_le_extremalNumber hFree
  rw [Fintype.card_fin] at hh
  change _ ≤ SimpleGraph.extremalNumber (planeOrder q) (SimpleGraph.cycleGraph 4) at hh
  omega

/-- The two assertions of the revised paper, Theorem 1.1. -/
theorem erdos_projective_plane_order : ErdosUpper ∧ ErdosEquality :=
  ⟨erdosUpper, erdosEquality⟩

end ErdosC4
