import Mathlib

/-!
# Erdős projective-plane order bound, Lemma 4.1

The entries of `B` encode pairs with no common neighbor. The proof uses the row
sum and commutator identities (3.2) and (3.3). In the count corresponding to
(4.2), disjoint neighborhoods are counted with their deficit weights. Each
nonempty neighborhood contributes at least one, and each one outside `Y`
contributes at least two.
-/

open Finset
open scoped BigOperators

namespace ErdosC4

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The block on the zero-deficit vertices vanishes (revised manuscript, Lemma 4.1). -/
theorem fullDegree_block_zero
    (B : Matrix V V ℤ) (r : V → ℤ) (q k j : ℤ)
    (hr : ∀ x, 0 ≤ r x)
    (hdegree : ∀ x, (G.degree x : ℤ) = k - r x)
    (hdeficit : ∑ x, r x = k - 2 * j) (hj : 1 ≤ j)
    (hBdiag : ∀ x, B x x = 0)
    (hBbinary : ∀ x y, B x y = 0 ∨ B x y = 1)
    (hBsymm : ∀ x y, B x y = B y x)
    (hBmissing : ∀ {x y}, B x y = 1 → ¬ ∃ p, G.Adj x p ∧ G.Adj y p)
    (hcodeg : ∀ {x y z w : V}, x ≠ y → G.Adj x z → G.Adj y z →
      G.Adj x w → G.Adj y w → z = w)
    (hrow : ∀ x, ∑ y, B x y = q * r x + ∑ y, G.adjMatrix ℤ x y * r y)
    (hcomm : ∀ x y, (G.adjMatrix ℤ * B) x y - (B * G.adjMatrix ℤ) x y =
      (1 - G.adjMatrix ℤ x y) * (r y - r x)) :
    ∀ x y, r x = 0 → r y = 0 → B x y = 0 := by
  let A := G.adjMatrix ℤ
  let S := univ.filter fun x => 0 < r x
  let N₀ := fun x => univ.filter fun y => r y = 0 ∧ G.Adj x y
  let Npos := fun x => univ.filter fun y => 0 < r y ∧ G.Adj x y
  let T := fun x => univ.filter fun y => B x y = 1
  let B₀ := fun x => (T x).filter fun y => r y = 0
  let Bpos := fun x => (T x).filter fun y => 0 < r y
  let U := fun x => (N₀ x).biUnion Npos
  let weight := fun x => ∑ y ∈ Npos x, r y
  let a : V → ℤ := fun x => (Npos x).card
  let s : ℤ := S.card
  let Y := fun x => (N₀ x).filter fun y => weight y = 1
  change ∀ x, ∑ y, B x y = q * r x + ∑ y, A x y * r y at hrow
  change ∀ x y, (A * B) x y - (B * A) x y = (1 - A x y) * (r y - r x) at hcomm
  have memS {x} : x ∈ S ↔ 0 < r x := by simp [S]
  have memN₀ {x y} : y ∈ N₀ x ↔ r y = 0 ∧ G.Adj x y := by simp [N₀]
  have memNpos {x y} : y ∈ Npos x ↔ 0 < r y ∧ G.Adj x y := by simp [Npos]
  have memT {x y} : y ∈ T x ↔ B x y = 1 := by simp [T]
  have memB₀ {x y} : y ∈ B₀ x ↔ r y = 0 ∧ B x y = 1 := by simp [B₀, T, and_comm]
  have memBpos {x y} : y ∈ Bpos x ↔ 0 < r y ∧ B x y = 1 := by simp [Bpos, T, and_comm]
  have memY {x y} : y ∈ Y x ↔ y ∈ N₀ x ∧ weight y = 1 := mem_filter
  have hNsub (x) : Npos x ⊆ S := fun _ hy => memS.mpr (memNpos.mp hy).1
  have hBnonneg (x y) : 0 ≤ B x y := by rcases hBbinary x y with h | h <;> omega
  have hAnonneg (x y) : 0 ≤ A x y := by by_cases h : G.Adj x y <;> simp [A, h]
  have hAone {x y} (h : G.Adj x y) : A x y = 1 := by simp [A, h]
  have hAzero {x y} (h : ¬ G.Adj x y) : A x y = 0 := by simp [A, h]
  have hweight (x) : weight x = ∑ y, A x y * r y := by
    dsimp only [weight, Npos]
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hadj : G.Adj x y
    · by_cases hpos : 0 < r y
      · simp [hAone hadj, hadj, hpos]
      · have hzero : r y = 0 := by have := hr y; omega
        simp [hzero]
    · simp [hAzero hadj, hadj]
  have hrow₀ {x} (hx : r x = 0) : ∑ y, B x y = weight x := by
    rw [hrow, hx, mul_zero, zero_add, hweight]
  have hAweight_ge_card (x) : a x ≤ weight x := by
    change ((Npos x).card : ℤ) ≤ ∑ y ∈ Npos x, r y
    calc
      _ = ∑ _ ∈ Npos x, (1 : ℤ) := by simp
      _ ≤ _ := sum_le_sum fun y hy => by have := (memNpos.mp hy).1; omega
  have hNcard {x} (hx : r x = 0) : ((N₀ x).card : ℤ) + a x = k := by
    have hdisj : Disjoint (N₀ x) (Npos x) := by
      rw [Finset.disjoint_left]
      intro y hy hz
      have := (memN₀.mp hy).1
      have := (memNpos.mp hz).1
      omega
    have hunion : N₀ x ∪ Npos x = G.neighborFinset x := by
      ext y
      simp only [mem_union, memN₀, memNpos, SimpleGraph.mem_neighborFinset]
      have h := hr y
      constructor
      · rintro (hy | hy) <;> exact hy.2
      · intro hadj
        by_cases hz : r y = 0
        · exact Or.inl ⟨hz, hadj⟩
        · exact Or.inr ⟨by omega, hadj⟩
    have hcard := card_union_of_disjoint hdisj
    rw [hunion, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    change ((N₀ x).card : ℤ) + ((Npos x).card : ℤ) = k
    have hdeg := hdegree x
    omega
  have hTcard (x) : ((T x).card : ℤ) = ∑ y, B x y := by
    calc
      _ = ∑ _ ∈ T x, (1 : ℤ) := by simp
      _ = _ := by
        dsimp only [T]
        rw [sum_filter]
        refine sum_congr rfl fun y _ => ?_
        rcases hBbinary x y with h | h <;> simp [h]
  have hBcard (x) : ((B₀ x).card : ℤ) + ((Bpos x).card : ℤ) = ∑ y, B x y := by
    have hdisj : Disjoint (B₀ x) (Bpos x) := by
      rw [Finset.disjoint_left]
      intro y hy hz
      have := (memB₀.mp hy).1
      have := (memBpos.mp hz).1
      omega
    have hunion : B₀ x ∪ Bpos x = T x := by
      ext y
      simp only [mem_union, memB₀, memBpos, memT]
      have h := hr y
      constructor
      · rintro (hy | hy) <;> exact hy.2
      · intro hBy
        by_cases hz : r y = 0
        · exact Or.inl ⟨hz, hBy⟩
        · exact Or.inr ⟨by omega, hBy⟩
    have hcard := card_union_of_disjoint hdisj
    rw [hunion] at hcard
    have hT := hTcard x
    omega
  have hSsum : ∑ v ∈ S, r v = k - 2 * j := by
    rw [← hdeficit]
    dsimp only [S]
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    have h := hr y
    split <;> omega
  have hSle : s ≤ k - 2 * j := by
    rw [← hSsum]
    calc
      s = ∑ _ ∈ S, (1 : ℤ) := by simp [s]
      _ ≤ _ := sum_le_sum fun y hy => by have := memS.mp hy; omega
  have hABge {x y w} (h : G.Adj y x) (hB : B x w = 1) : 1 ≤ (A * B) y w := by
    rw [Matrix.mul_apply]
    have hs : A y x * B x w ≤ ∑ v, A y v * B v w :=
      single_le_sum (fun v _ => mul_nonneg (hAnonneg y v) (hBnonneg v w)) (mem_univ x)
    simpa [hAone h, hB] using hs
  have hBAle (x p) : (B * A) x p ≤ ∑ v, B x v := by
    rw [Matrix.mul_apply]
    refine sum_le_sum fun y _ => ?_
    by_cases h : G.Adj y p
    · simp [hAone h]
    · simpa [hAzero h] using hBnonneg x y
  -- The positive-deficit neighborhoods of the full-degree neighbors are disjoint.
  have hdisjN {x} (hx : r x = 0) : (N₀ x : Set V).PairwiseDisjoint Npos := by
    intro y hy z hz hyz
    change Disjoint (Npos y) (Npos z)
    rw [Finset.disjoint_left]
    intro p hpy hpz
    have hxnep : x ≠ p := by
      intro e
      exact (ne_of_gt (memNpos.mp hpy).1) (e ▸ hx)
    exact hyz (hcodeg hxnep (memN₀.mp hy).2 (memNpos.mp hpy).2.symm
      (memN₀.mp hz).2 (memNpos.mp hpz).2.symm)
  have hUsub (x) : U x ⊆ S := by
    intro p hp
    obtain ⟨y, _, hpy⟩ := mem_biUnion.mp hp
    exact hNsub y hpy
  have hnonemptyN {x w y} (hw : w ∈ B₀ x) (hy : y ∈ N₀ x) : (Npos y).Nonempty := by
    by_contra hempty
    have hn : Npos y = ∅ := not_nonempty_iff_eq_empty.mp hempty
    obtain ⟨hrw, hBw⟩ := memB₀.mp hw
    obtain ⟨hry, hay⟩ := memN₀.mp hy
    have hsum := hrow₀ hry
    simp [weight, hn] at hsum
    have hAB := hABge hay.symm hBw
    have hc := hcomm y w
    rw [hrw, hry, sub_self, mul_zero] at hc
    have hb := hBAle y w
    omega
  -- Each full-degree row containing a one on the full-degree block contains two.
  have hbig {x} (hx : r x = 0) (hxB : (B₀ x).Nonempty) :
      k - s ≤ ((B₀ x).card : ℤ) := by
    obtain ⟨w, hw⟩ := hxB
    have huCard : (N₀ x).card ≤ (U x).card := by
      change (N₀ x).card ≤ ((N₀ x).biUnion Npos).card
      rw [card_biUnion (hdisjN hx)]
      calc
        _ = ∑ _ ∈ N₀ x, (1 : ℕ) := by simp
        _ ≤ _ := sum_le_sum fun y hy => one_le_card.mpr (hnonemptyN hw hy)
    have hdisj : Disjoint (U x) (Bpos x) := by
      rw [Finset.disjoint_left]
      intro p hp hpB
      obtain ⟨y, hy, hpy⟩ := mem_biUnion.mp hp
      exact hBmissing (memBpos.mp hpB).2
        ⟨y, (memN₀.mp hy).2, (memNpos.mp hpy).2.symm⟩
    have hunion : U x ∪ Bpos x ⊆ S :=
      union_subset (hUsub x) (fun _ hp => memS.mpr (memBpos.mp hp).1)
    have hc := card_le_card hunion
    rw [card_union_of_disjoint hdisj] at hc
    have hN := hNcard hx
    have hB := hBcard x
    rw [hrow₀ hx] at hB
    have ha := hAweight_ge_card x
    dsimp only [s]
    omega
  have htwo {x} (hx : r x = 0) (hxB : (B₀ x).Nonempty) :
      ∃ w ∈ B₀ x, ∃ z ∈ B₀ x, w ≠ z := by
    have hb := hbig hx hxB
    apply one_lt_card.mp
    omega
  -- (4.2): count each disjoint neighborhood by its total deficit.
  have hYlower {x w} (hx : r x = 0) (hw : w ∈ B₀ x) :
      2 * ((N₀ x).card : ℤ) - (Y x).card ≤ k - 2 * j := by
    have hcontrib : ∑ y ∈ N₀ x, (if weight y = 1 then (1 : ℤ) else 2) ≤
        ∑ y ∈ N₀ x, weight y := by
      refine sum_le_sum fun y hy => ?_
      have hcard := one_le_card.mpr (hnonemptyN hw hy)
      have hweight := hAweight_ge_card y
      change ((Npos y).card : ℤ) ≤ weight y at hweight
      split <;> omega
    have hcount : ∑ y ∈ N₀ x, (if weight y = 1 then (1 : ℤ) else 2) =
        2 * ((N₀ x).card : ℤ) - (Y x).card := by
      simp_rw [show ∀ z : ℤ, (if z = 1 then (1 : ℤ) else 2) =
        2 - (if z = 1 then (1 : ℤ) else 0) by intro z; split <;> omega]
      rw [sum_sub_distrib, ← sum_filter]
      simp [Y, mul_comm]
    have htotal : ∑ y ∈ N₀ x, weight y ≤ k - 2 * j := by
      rw [← hSsum]
      change (∑ y ∈ N₀ x, ∑ p ∈ Npos y, r p) ≤ _
      rw [← sum_biUnion (hdisjN hx)]
      exact sum_le_sum_of_subset_of_nonneg (hUsub x) (fun p _ _ => hr p)
    exact hcount ▸ hcontrib.trans htotal
  -- The only nonzero column in a row indexed by `Y x` is in `S`.
  have hYcolumn {x y} (hy : y ∈ Y x) :
      ∃ p ∈ S, B y p = 1 ∧ ∀ w ∈ B₀ x, G.Adj p w := by
    obtain ⟨hyN, hyweight⟩ := memY.mp hy
    have hyzero := (memN₀.mp hyN).1
    have hysum := hrow₀ hyzero
    rw [hyweight] at hysum
    have ht := hTcard y
    rw [hysum] at ht
    have htcard : (T y).card = 1 := by omega
    have htne : (T y).Nonempty := one_le_card.mp (by omega)
    obtain ⟨p, hp⟩ := htne
    have hBp := memT.mp hp
    have hpS : p ∈ S := by
      by_contra hn
      have hp0 : r p = 0 := by have := hr p; have := not_lt.mp (hn ∘ memS.mpr); omega
      have hb : (B₀ y).Nonempty := ⟨p, memB₀.mpr ⟨hp0, hBp⟩⟩
      have hby := hbig hyzero hb
      have hcard := card_le_card (s := B₀ y) (t := T y)
        (fun _ hp' => memT.mpr (memB₀.mp hp').2)
      omega
    refine ⟨p, hpS, hBp, fun w hw => ?_⟩
    obtain ⟨hwzero, hBw⟩ := memB₀.mp hw
    have hsingle : (B * A) y w = A p w := by
      rw [Matrix.mul_apply, sum_eq_single p]
      · simp [hBp]
      · intro b _ hbp
        have hn : B y b ≠ 1 := by
          intro h
          exact hbp (card_le_one_iff.mp (by omega : (T y).card ≤ 1) (memT.mpr h) hp)
        rcases hBbinary y b with hz | hone
        · simp [hz]
        · exact False.elim (hn hone)
      · simp
    have hge := hABge (memN₀.mp hyN).2.symm hBw
    have hc := hcomm y w
    rw [hyzero, hwzero, sub_self, mul_zero, hsingle] at hc
    by_contra hn
    rw [hAzero hn] at hc
    omega
  have hexcess {x p} (hp : p ∈ S) (hn : ¬ G.Adj x p) :
      weight x + r p ≤ a x + 1 + (k - 2 * j - s) := by
    have hnot : p ∉ Npos x := fun h => hn (memNpos.mp h).2
    have hsubset : insert p (Npos x) ⊆ S := insert_subset hp (hNsub x)
    have hsum := sum_le_sum_of_subset_of_nonneg (f := fun y => r y - 1) hsubset
      (fun y hy _ => by have := memS.mp hy; omega)
    rw [sum_insert hnot, sum_sub_distrib, sum_sub_distrib, hSsum] at hsum
    simp only [sum_const, nsmul_eq_mul, mul_one] at hsum
    dsimp only [weight, a, s]
    omega
  -- (4.3): the common column is outside the neighborhood of `x`.
  have hYupper {x} (hx : r x = 0) (hxB : (B₀ x).Nonempty) :
      ((Y x).card : ℤ) ≤ a x + 1 + (k - 2 * j - s) := by
    by_cases hY : (Y x).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hY
      obtain ⟨p, hpS, _, hp⟩ := hYcolumn hy₀
      obtain ⟨w, hw, z, hz, hwz⟩ := htwo hx hxB
      have hpnot : ¬ G.Adj x p := by
        intro hadj
        exact hBmissing (memB₀.mp hw).2 ⟨p, hadj, (hp w hw).symm⟩
      have huniform : ∀ y ∈ Y x, B y p = 1 := by
        intro y hy
        obtain ⟨p', _, hBp', hp'⟩ := hYcolumn hy
        have e := hcodeg hwz (hp' w hw).symm (hp' z hz).symm
          (hp w hw).symm (hp z hz).symm
        rwa [e] at hBp'
      have hcount : ((Y x).card : ℤ) ≤ (A * B) x p := by
        rw [Matrix.mul_apply]
        calc
          _ = ∑ y ∈ Y x, A x y * B y p := by
            calc
              _ = ∑ _ ∈ Y x, (1 : ℤ) := by simp
              _ = _ := sum_congr rfl fun y hy => by
                simp [hAone (memN₀.mp (memY.mp hy).1).2, huniform y hy]
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
            mul_nonneg (hAnonneg x y) (hBnonneg y p)
      have hc := hcomm x p
      rw [hx, hAzero hpnot, sub_zero, sub_zero, one_mul] at hc
      have hb := hBAle x p
      rw [hrow₀ hx] at hb
      have he := hexcess hpS hpnot
      omega
    · have h0 : Y x = ∅ := not_nonempty_iff_eq_empty.mp hY
      have hapos : 0 ≤ a x := by simp [a]
      simp [h0]
      omega
  have htriple {x w z} (hw : w ∈ B₀ x) (hz : z ∈ B₀ x) (hwz : w ≠ z) :
      a x + a w + a z ≤ s + 1 := by
    have hd {v} (hv : v ∈ B₀ x) : Disjoint (Npos x) (Npos v) := by
      rw [Finset.disjoint_left]
      intro p hpx hpv
      exact hBmissing (memB₀.mp hv).2 ⟨p, (memNpos.mp hpx).2, (memNpos.mp hpv).2⟩
    have hdunion : Disjoint (Npos x) (Npos w ∪ Npos z) := disjoint_union_right.mpr ⟨hd hw, hd hz⟩
    have hi : (Npos w ∩ Npos z).card ≤ 1 := by
      apply card_le_one_iff.mpr
      intro p u hp hu
      obtain ⟨hpw, hpz⟩ := mem_inter.mp hp
      obtain ⟨huw, huz⟩ := mem_inter.mp hu
      exact hcodeg hwz (memNpos.mp hpw).2 (memNpos.mp hpz).2
        (memNpos.mp huw).2 (memNpos.mp huz).2
    have hsum := card_union_add_card_inter (Npos w) (Npos z)
    have hsub := card_le_card (union_subset (hNsub x) (union_subset (hNsub w) (hNsub z)))
    rw [card_union_of_disjoint hdunion] at hsub
    dsimp only [a, s]
    omega
  -- Apply (4.4) to the two partners of `x` as well as to `x`.
  have hineq {x} (hx : r x = 0) (hxB : (B₀ x).Nonempty) :
      k + 2 * j - 1 - (k - 2 * j - s) ≤ 3 * a x := by
    obtain ⟨w, hw⟩ := hxB
    have hl := hYlower hx hw
    have hu := hYupper hx ⟨w, hw⟩
    have hc := hNcard hx
    omega
  intro x y hx hy
  rcases eq_or_ne x y with hxy | _
  · simpa [hxy] using hBdiag x
  rcases hBbinary x y with h | h
  · exact h
  · exfalso
    have hxB : (B₀ x).Nonempty := ⟨y, memB₀.mpr ⟨hy, h⟩⟩
    obtain ⟨w, hw, z, hz, hwz⟩ := htwo hx hxB
    obtain ⟨hw0, hBxw⟩ := memB₀.mp hw
    obtain ⟨hz0, hBxz⟩ := memB₀.mp hz
    have hwB : (B₀ w).Nonempty := ⟨x, memB₀.mpr ⟨hx, (hBsymm x w).symm.trans hBxw⟩⟩
    have hzB : (B₀ z).Nonempty := ⟨x, memB₀.mpr ⟨hx, (hBsymm x z).symm.trans hBxz⟩⟩
    have hi₁ := hineq hx hxB
    have hi₂ := hineq hw0 hwB
    have hi₃ := hineq hz0 hzB
    have hle := htriple hw hz hwz
    omega

end ErdosC4

#print axioms ErdosC4.fullDegree_block_zero
