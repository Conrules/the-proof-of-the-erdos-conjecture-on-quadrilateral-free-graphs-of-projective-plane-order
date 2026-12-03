import ErdosC4.MaxDegree
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Erdős projective-plane order bound, Lemma 5.1

This is the graph-counting part of the lemma. The bound on ordered pairs of
neighbors is shared with Lemma 3.1. The integer left inverse can then be
constructed from the singleton-neighbor conclusion.
-/

open Finset
open scoped BigOperators

namespace ErdosC4

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every nonempty positive-deficit set receives exactly one neighbor from a
zero-deficit vertex (revised manuscript, Lemma 5.1). -/
theorem exists_zero_deficit_singleton_neighbor
    (r : V → ℤ) (k : ℤ)
    (hr : ∀ x, 0 ≤ r x) (hdegree : ∀ x, (G.degree x : ℤ) = k - r x)
    (hdeficit : ∑ x, r x ≤ k - 2)
    (hcodeg : ∀ {x y z w : V}, x ≠ y → G.Adj x z → G.Adj y z →
      G.Adj x w → G.Adj y w → z = w)
    (T : Finset V) (hT : T.Nonempty) (hpos : ∀ t ∈ T, 0 < r t) :
    ∃ x, r x = 0 ∧ (G.neighborFinset x ∩ T).card = 1 := by
  by_contra hn
  let S := univ.filter fun x => 0 < r x
  let s : ℤ := S.card
  let t : ℤ := T.card
  let R : ℤ := ∑ x, r x
  let c (x : V) : ℤ := (G.neighborFinset x ∩ T).card
  change R ≤ k - 2 at hdeficit
  have ht : 1 ≤ t := by
    dsimp only [t]
    exact_mod_cast one_le_card.mpr hT
  have hTsub : T ⊆ S := fun x hx => mem_filter.mpr ⟨mem_univ x, hpos x hx⟩
  have hts : t ≤ s := by
    dsimp only [t, s]
    exact_mod_cast card_le_card hTsub
  have hsumS : ∑ x ∈ S, r x ≤ R :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hr x
  have hcount_le_sum (F : Finset V) (hF : F ⊆ S) : (F.card : ℤ) ≤ ∑ x ∈ F, r x := by
    calc
      _ = ∑ _ ∈ F, (1 : ℤ) := by simp
      _ ≤ _ := sum_le_sum fun x hx => by have := (mem_filter.mp (hF hx)).2; omega
  have hsR : s ≤ R := (hcount_le_sum S Subset.rfl).trans hsumS
  have hsumT : (∑ x ∈ T, r x) + (s - t) ≤ R := by
    have hcard : ((S \ T).card : ℤ) + t = s := by
      dsimp only [t, s]
      exact_mod_cast card_sdiff_add_card_eq_card hTsub
    have hdiff := hcount_le_sum (S \ T) sdiff_subset
    have hsum : (∑ x ∈ S \ T, r x) + (∑ x ∈ T, r x) = ∑ x ∈ S, r x := sum_sdiff hTsub
    omega
  -- A pair of distinct vertices of `T` has at most one common neighbor.
  have hpairs : ∑ x, c x * (c x - 1) ≤ t * (t - 1) := by
    have hn := sum_restricted_neighbor_pairs_le G hcodeg univ T
      (fun x => G.neighborFinset x ∩ T)
      (fun _ _ hp => (mem_inter.mp hp).1) (fun _ _ hp => (mem_inter.mp hp).2)
    have hz : (∑ x, ((G.neighborFinset x ∩ T).offDiag.card : ℤ)) ≤
        (T.offDiag.card : ℤ) := by exact_mod_cast hn
    simpa only [int_offDiag_card] using hz
  -- Count incidences with `T` by each of their two endpoints.
  have hincidence : ∑ p ∈ T, (G.degree p : ℤ) = ∑ x, c x := by
    have habove (p : V) : ((univ : Finset V).bipartiteAbove G.Adj p).card = G.degree p := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext y
      simp [bipartiteAbove, SimpleGraph.mem_neighborFinset]
    have hbelow (x : V) : T.bipartiteBelow G.Adj x = G.neighborFinset x ∩ T := by
      ext y
      simp only [mem_bipartiteBelow, mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩
    have hcount := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      (s := T) (t := univ)
    simp_rw [habove, hbelow] at hcount
    dsimp only [c]
    exact_mod_cast hcount
  have hincidence' : t * k - (∑ p ∈ T, r p) = ∑ x, c x := by
    simp_rw [hdegree] at hincidence
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hincidence
    exact hincidence
  have hvertex (x : V) : c x ≤ c x * (c x - 1) + (if 0 < r x then 1 else 0) := by
    by_cases hp : 0 < r x
    · simp only [if_pos hp]
      nlinarith only [sq_nonneg (c x - 1)]
    · have hzero : r x = 0 := by have := hr x; omega
      have hne : c x ≠ 1 := by
        intro heq
        dsimp only [c] at heq
        exact hn ⟨x, hzero, by exact_mod_cast heq⟩
      have hnonneg : 0 ≤ c x := by simp [c]
      have hmul : 0 ≤ c x * (c x - 2) := by
        rcases eq_or_ne (c x) 0 with heq | hne'
        · simp [heq]
        · exact mul_nonneg hnonneg (by omega)
      simp only [if_neg hp]
      nlinarith only [hmul]
  have hincidenceUpper : (∑ x, c x) ≤ t * (t - 1) + s := by
    calc
      _ ≤ ∑ x, (c x * (c x - 1) + (if 0 < r x then 1 else 0)) :=
        sum_le_sum fun x _ => hvertex x
      _ = (∑ x, c x * (c x - 1)) + s := by
        rw [sum_add_distrib, ← sum_filter]
        simp [S, s]
      _ ≤ _ := add_le_add hpairs (le_refl s)
  have hbound : t * (k - t) ≤ R := by
    nlinarith only [hincidence', hincidenceUpper, hsumT]
  have hfactor : 0 ≤ (t - 1) * (k - t - 1) := mul_nonneg (by omega) (by omega)
  nlinarith only [hbound, hfactor, hdeficit]

end ErdosC4

#print axioms ErdosC4.exists_zero_deficit_singleton_neighbor
