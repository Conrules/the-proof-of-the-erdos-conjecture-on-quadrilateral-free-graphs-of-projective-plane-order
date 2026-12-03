import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős projective-plane order bound, Lemma 3.1

The pair count in the revised manuscript uses unordered pairs. We use ordered pairs of distinct
vertices, so the Lean count is twice the manuscript count. The edge threshold is also doubled,
and `G.edgeFinset` counts unordered edges of the simple graph.
-/

open Finset
open scoped BigOperators

namespace ErdosC4

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma degree_le_sdiff_card_add_one
    (hcodeg : ∀ {x y z w : V}, x ≠ y → G.Adj x z → G.Adj y z →
      G.Adj x w → G.Adj y w → z = w)
    {x y : V} (hxy : x ≠ y) :
    G.degree y ≤ (G.neighborFinset y \ G.neighborFinset x).card + 1 := by
  have hinter : (G.neighborFinset y ∩ G.neighborFinset x).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro z hz w hw
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz hw
    exact hcodeg hxy hz.2 hz.1 hw.2 hw.1
  have hpartition := Finset.card_sdiff_add_card_inter (G.neighborFinset y) (G.neighborFinset x)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hpartition
  omega

/-- Ordered pairs in the restricted neighborhoods have at most one center. -/
lemma sum_restricted_neighbor_pairs_le
    (hcodeg : ∀ {x y z w : V}, x ≠ y → G.Adj x z → G.Adj y z →
      G.Adj x w → G.Adj y w → z = w)
    (s F : Finset V) (b : V → Finset V)
    (hb : ∀ y, b y ⊆ G.neighborFinset y) (hF : ∀ y, b y ⊆ F) :
    (∑ y ∈ s, (b y).offDiag.card) ≤ F.offDiag.card := by
  have hdisj : (s : Set V).PairwiseDisjoint fun y => (b y).offDiag := by
    intro y _ w _ hyw
    change Disjoint (b y).offDiag (b w).offDiag
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨hpy₁, hpy₂, hpne⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨hpw₁, hpw₂, _⟩ := Finset.mem_offDiag.mp hp'
    apply hyw
    exact hcodeg hpne (G.mem_neighborFinset y p.1 |>.mp (hb y hpy₁)).symm
      (G.mem_neighborFinset y p.2 |>.mp (hb y hpy₂)).symm
      (G.mem_neighborFinset w p.1 |>.mp (hb w hpw₁)).symm
      (G.mem_neighborFinset w p.2 |>.mp (hb w hpw₂)).symm
  rw [← Finset.card_biUnion hdisj]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hp
  exact Finset.offDiag_mono (hF y) hy

lemma int_offDiag_card {α : Type*} (s : Finset α) :
    (s.offDiag.card : ℤ) = (s.card : ℤ) * ((s.card : ℤ) - 1) := by
  rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
  push_cast
  ring

private lemma ordered_pair_tangent (b q : ℤ) :
    2 * (q - 1) * b - q * (q - 1) ≤ b * (b - 1) := by
  have h : 0 ≤ (b - q) * (b - q + 1) := by
    rcases le_or_gt q b with h | h
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  nlinarith only [h]

private lemma sum_ordered_pair_tangent {α : Type*} (s : Finset α) (b : α → Finset α) (q : ℤ) :
    2 * (q - 1) * (∑ y ∈ s, ((b y).card : ℤ)) - (s.card : ℤ) * (q * (q - 1))
      ≤ ∑ y ∈ s, ((b y).offDiag.card : ℤ) := by
  have h : (∑ y ∈ s, (2 * (q - 1) * ((b y).card : ℤ) - q * (q - 1)))
      ≤ ∑ y ∈ s, ((b y).offDiag.card : ℤ) := by
    apply Finset.sum_le_sum
    intro y _
    rw [int_offDiag_card]
    exact ordered_pair_tangent _ _
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  exact h

private lemma pair_bound_contradiction (q c : ℤ) (hq : 2 ≤ q) (hc : 2 ≤ c) (hc' : c ≤ q ^ 2)
    (h : 2 * (q - 1) * (q * (q ^ 2 + q) - q - c + 2) - (q ^ 2 + q) * (q * (q - 1))
      ≤ (q ^ 2 + 1 - c) * (q ^ 2 - c)) : False := by
  have hfactor : 0 ≤ 2 * q ^ 2 - 2 * q + 1 - c := by
    nlinarith only [hc', sq_nonneg (q - 1)]
  have hproduct := mul_nonneg (sub_nonneg.mpr hc) hfactor
  nlinarith only [h, hproduct, hq]

/-- Lemma 3.1 of the revised Erdős manuscript. The excess-edge hypothesis is twice the edge
threshold, and the common-neighbor hypothesis is the four-point formulation of C₄-freeness. -/
theorem degree_le_of_excess_edges (q : ℕ) (hq : 2 ≤ q)
    (hcard : Fintype.card V = q ^ 2 + q + 1)
    (hcodeg : ∀ {x y z w : V}, x ≠ y → G.Adj x z → G.Adj y z →
      G.Adj x w → G.Adj y w → z = w)
    (hedges : q * (q + 1) ^ 2 < 2 * G.edgeFinset.card) (x : V) :
    G.degree x ≤ q + 1 := by
  by_contra hdegree
  let s := (Finset.univ : Finset V).erase x
  let F := (Finset.univ : Finset V) \ G.neighborFinset x
  let b (y : V) := G.neighborFinset y \ G.neighborFinset x
  let Q : ℤ := q
  let c : ℤ := (G.degree x : ℤ) - Q
  have hQ : 2 ≤ Q := by
    dsimp [Q]
    exact_mod_cast hq
  have hcx : 2 ≤ c := by
    dsimp [c, Q]
    omega
  have hn : (Fintype.card V : ℤ) = Q ^ 2 + Q + 1 := by
    dsimp [Q]
    exact_mod_cast hcard
  have hdeglt : (G.degree x : ℤ) < (Fintype.card V : ℤ) := by
    exact_mod_cast G.degree_lt_card_verts x
  have hcmax : c ≤ Q ^ 2 := by
    dsimp [c]
    omega
  have hs : (s.card : ℤ) = Q ^ 2 + Q := by
    have h := Finset.card_erase_add_one (Finset.mem_univ x)
    have hz : (s.card : ℤ) + 1 = (Fintype.card V : ℤ) := by exact_mod_cast h
    omega
  have hF : (F.card : ℤ) = Q ^ 2 + 1 - c := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (G.neighborFinset x))
    have hz : (F.card : ℤ) + (G.degree x : ℤ) = (Fintype.card V : ℤ) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact_mod_cast h
    dsimp [c]
    omega
  have hparity : Even (q * (q + 1) ^ 2) := by
    rw [pow_two, ← Nat.mul_assoc]
    exact (Nat.even_mul_succ_self q).mul_right (q + 1)
  have hedgeplus : q * (q + 1) ^ 2 + 2 ≤ 2 * G.edgeFinset.card := by
    obtain ⟨k, hk⟩ := hparity
    omega
  have hedgeZ : Q * (Q + 1) ^ 2 + 2 ≤ 2 * (G.edgeFinset.card : ℤ) := by
    dsimp [Q]
    exact_mod_cast hedgeplus
  have hsumDegree : (∑ y ∈ s, (G.degree y : ℤ)) + (G.degree x : ℤ) =
      2 * (G.edgeFinset.card : ℤ) := by
    have h := (Finset.sum_erase_add Finset.univ (fun y => G.degree y) (Finset.mem_univ x)).trans
      G.sum_degrees_eq_twice_card_edges
    exact_mod_cast h
  have hsumOutside : (∑ y ∈ s, (G.degree y : ℤ)) ≤
      (∑ y ∈ s, ((b y).card : ℤ)) + (s.card : ℤ) := by
    calc
      _ ≤ ∑ y ∈ s, (((b y).card : ℤ) + 1) := by
        apply Finset.sum_le_sum
        intro y hy
        have hyx := (Finset.mem_erase.mp hy).1
        exact_mod_cast degree_le_sdiff_card_add_one G hcodeg hyx.symm
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsumLower : Q * (Q ^ 2 + Q) - Q - c + 2 ≤ ∑ y ∈ s, ((b y).card : ℤ) := by
    rw [hs] at hsumOutside
    dsimp only [c]
    nlinarith only [hsumDegree, hsumOutside, hedgeZ]
  have hpairs : (∑ y ∈ s, (b y).offDiag.card) ≤ F.offDiag.card := by
    apply sum_restricted_neighbor_pairs_le G hcodeg s F b
    · exact fun _ _ hy => (Finset.mem_sdiff.mp hy).1
    · exact fun _ _ hy => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hy).2⟩
  have hpairsZ : (∑ y ∈ s, ((b y).offDiag.card : ℤ)) ≤
      (F.card : ℤ) * ((F.card : ℤ) - 1) := by
    rw [← int_offDiag_card]
    exact_mod_cast hpairs
  have hbound := (sum_ordered_pair_tangent s b Q).trans hpairsZ
  rw [hs, hF] at hbound
  have hshape : Q ^ 2 + 1 - c - 1 = Q ^ 2 - c := by ring
  rw [hshape] at hbound
  apply pair_bound_contradiction Q c hQ hcx hcmax
  calc
    _ ≤ 2 * (Q - 1) * (∑ y ∈ s, ((b y).card : ℤ)) - (Q ^ 2 + Q) * (Q * (Q - 1)) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hsumLower (by omega)) _
    _ ≤ _ := hbound

end ErdosC4
