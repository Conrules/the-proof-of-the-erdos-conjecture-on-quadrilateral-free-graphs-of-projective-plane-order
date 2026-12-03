import Mathlib.Algebra.IsPrimePow
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Matrix.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The polarity construction in Section 7

Each point is represented by its unique triple with first nonzero coordinate `1`. We use the
form `x₀y₂ + x₁y₁ + x₂y₀` in every characteristic. In odd characteristic, scaling the third
coordinate by `-2` brings this form to the manuscript's form up to a nonzero scalar. In
characteristic two, exchanging the first two coordinates gives the manuscript's form.
-/

open Finset
open scoped BigOperators

namespace ErdosC4.Polarity

/-- The normalized projective points `[1:a:b]`, `[0:1:b]` and `[0:0:1]`. -/
inductive Point (K : Type*) where
  | affine (a b : K)
  | atInfinity (b : K)
  | last
  deriving DecidableEq

namespace Point

variable {K : Type*}

def sumEquiv : Point K ≃ (K × K) ⊕ (K ⊕ Unit) where
  toFun
    | affine a b => Sum.inl (a, b)
    | atInfinity b => Sum.inr (Sum.inl b)
    | last => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (a, b) => affine a b
    | Sum.inr (Sum.inl b) => atInfinity b
    | Sum.inr (Sum.inr _) => last
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (⟨a, b⟩ | b | ⟨⟩) <;> rfl

instance [Fintype K] : Fintype (Point K) := Fintype.ofEquiv _ sumEquiv.symm

theorem card [Fintype K] : Fintype.card (Point K) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  rw [Fintype.card_congr sumEquiv]
  simp [pow_two, add_assoc]

def coords [Zero K] [One K] : Point K → K × K × K
  | affine a b => (1, a, b)
  | atInfinity b => (0, 1, b)
  | last => (0, 0, 1)

end Point

variable {K : Type*} [Field K]

open Point

def beta (x y : Point K) : K :=
  x.coords.1 * y.coords.2.2 + x.coords.2.1 * y.coords.2.1 + x.coords.2.2 * y.coords.1

def inc (x y : Point K) : Prop := beta x y = 0

instance [DecidableEq K] : DecidableRel (@inc K _) :=
  fun x y => inferInstanceAs (Decidable (beta x y = 0))

theorem inc_symm {x y : Point K} (h : inc x y) : inc y x := by
  unfold inc at h ⊢
  have heq : beta y x = beta x y := by unfold beta; ring
  rwa [heq]

@[simp] theorem inc_affine_affine (a b s t : K) :
    inc (.affine a b) (.affine s t) ↔ t + a * s + b = 0 := by
  simp [inc, beta, Point.coords]

@[simp] theorem inc_affine_atInfinity (a b t : K) :
    inc (.affine a b) (.atInfinity t) ↔ t + a = 0 := by
  simp [inc, beta, Point.coords]

@[simp] theorem not_inc_affine_last (a b : K) : ¬ inc (.affine a b) .last := by
  simp [inc, beta, Point.coords]

@[simp] theorem inc_atInfinity_affine (b s t : K) :
    inc (.atInfinity b) (.affine s t) ↔ s + b = 0 := by
  simp [inc, beta, Point.coords]

@[simp] theorem not_inc_atInfinity_atInfinity (b t : K) :
    ¬ inc (.atInfinity b) (.atInfinity t) := by
  simp [inc, beta, Point.coords]

@[simp] theorem inc_atInfinity_last (b : K) : inc (.atInfinity b) .last := by
  simp [inc, beta, Point.coords]

@[simp] theorem not_inc_last_affine (s t : K) : ¬ inc .last (.affine s t) := by
  simp [inc, beta, Point.coords]

@[simp] theorem inc_last_atInfinity (t : K) : inc .last (.atInfinity t) := by
  simp [inc, beta, Point.coords]

@[simp] theorem inc_last_last : inc (.last : Point K) .last := by
  simp [inc, beta, Point.coords]

private def rowPoint : Point K → K ⊕ Unit → Point K
  | .affine a b, .inl s => .affine s (-(a * s) - b)
  | .affine a _, .inr _ => .atInfinity (-a)
  | .atInfinity b, .inl t => .affine (-b) t
  | .atInfinity _, .inr _ => .last
  | .last, .inl t => .atInfinity t
  | .last, .inr _ => .last

private def rowEmbedding (x : Point K) : (K ⊕ Unit) ↪ Point K where
  toFun := rowPoint x
  inj' := by
    intro s t h
    cases x <;> cases s <;> cases t <;> simp_all [rowPoint]

private theorem inc_rowPoint (x : Point K) (t : K ⊕ Unit) : inc x (rowPoint x t) := by
  cases x <;> cases t <;> simp [rowPoint]
  ring

private theorem exists_rowPoint_of_inc {x y : Point K} (h : inc x y) : ∃ t, rowPoint x t = y := by
  cases x with
  | affine a b =>
    cases y with
    | affine s t =>
      refine ⟨Sum.inl s, ?_⟩
      simp only [rowPoint, Point.affine.injEq, true_and]
      rw [inc_affine_affine] at h
      linear_combination -h
    | atInfinity t =>
      refine ⟨Sum.inr (), ?_⟩
      simp only [rowPoint, Point.atInfinity.injEq]
      rw [inc_affine_atInfinity] at h
      linear_combination -h
    | last => simp at h
  | atInfinity b =>
    cases y with
    | affine s t =>
      refine ⟨Sum.inl t, ?_⟩
      simp only [rowPoint, Point.affine.injEq, and_true]
      rw [inc_atInfinity_affine] at h
      linear_combination -h
    | atInfinity t => simp at h
    | last => exact ⟨Sum.inr (), rfl⟩
  | last =>
    cases y with
    | affine s t => simp at h
    | atInfinity t => exact ⟨Sum.inl t, rfl⟩
    | last => exact ⟨Sum.inr (), rfl⟩

section Finite

variable [Fintype K]

/-- All points incident to the polar of `x`, including `x` if it is absolute. -/
def row (x : Point K) : Finset (Point K) := Finset.univ.map (rowEmbedding x)

@[simp] theorem mem_row {x y : Point K} : y ∈ row x ↔ inc x y := by
  constructor
  · intro h
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp h
    exact inc_rowPoint x t
  · intro h
    obtain ⟨t, rfl⟩ := exists_rowPoint_of_inc h
    exact Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩

@[simp] theorem card_row (x : Point K) : (row x).card = Fintype.card K + 1 := by
  simp [row]

end Finite

private theorem common_affine_affine (a b c d : K)
    (hxy : (Point.affine a b : Point K) ≠ .affine c d) :
    ∃! z, inc (.affine a b) z ∧ inc (.affine c d) z := by
  by_cases hac : a = c
  · subst c
    have hbd : b ≠ d := fun h => hxy (by rw [h])
    refine ⟨.atInfinity (-a), by simp, ?_⟩
    intro z hz
    cases z with
    | affine s t =>
      simp only [inc_affine_affine] at hz
      exact (hbd (by linear_combination hz.1 - hz.2)).elim
    | atInfinity t =>
      simp only [inc_affine_atInfinity] at hz
      simp only [Point.atInfinity.injEq]
      linear_combination hz.1
    | last => simp at hz
  · let s := (d - b) / (a - c)
    have hne : a - c ≠ 0 := sub_ne_zero.mpr hac
    have hs : (a - c) * s = d - b := by
      dsimp [s]
      rw [mul_comm, div_mul_cancel₀ _ hne]
    refine ⟨.affine s (-(a * s) - b), ⟨?_, ?_⟩, ?_⟩
    · rw [inc_affine_affine]
      ring
    · rw [inc_affine_affine]
      linear_combination -hs
    · intro z hz
      cases z with
      | affine u v =>
        simp only [inc_affine_affine] at hz
        have hu : (a - c) * u = d - b := by linear_combination hz.1 - hz.2
        have hus : u = s := mul_left_cancel₀ hne (hu.trans hs.symm)
        subst u
        simp only [Point.affine.injEq, true_and]
        linear_combination hz.1
      | atInfinity t =>
        simp only [inc_affine_atInfinity] at hz
        exact (hac (by linear_combination hz.1 - hz.2)).elim
      | last => simp at hz

private theorem common_affine_atInfinity (a b d : K) :
    ∃! z, inc (.affine a b) z ∧ inc (.atInfinity d) z := by
  refine ⟨.affine (-d) (-(a * (-d)) - b), ⟨?_, ?_⟩, ?_⟩
  · rw [inc_affine_affine]
    ring
  · simp
  · intro z hz
    cases z with
    | affine s t =>
      simp only [inc_affine_affine, inc_atInfinity_affine] at hz
      have hs : s = -d := by linear_combination hz.2
      subst s
      simp only [Point.affine.injEq, true_and]
      linear_combination hz.1
    | atInfinity t => simp at hz
    | last => simp at hz

private theorem common_affine_last (a b : K) :
    ∃! z, inc (.affine a b) z ∧ inc .last z := by
  refine ⟨.atInfinity (-a), by simp, ?_⟩
  intro z hz
  cases z with
  | affine s t => simp at hz
  | atInfinity t =>
    simp only [inc_affine_atInfinity] at hz
    simp only [Point.atInfinity.injEq]
    linear_combination hz.1
  | last => simp at hz

private theorem common_atInfinity_atInfinity (b d : K) (hbd : b ≠ d) :
    ∃! z, inc (.atInfinity b) z ∧ inc (.atInfinity d) z := by
  refine ⟨.last, by simp, ?_⟩
  intro z hz
  cases z with
  | affine s t =>
    simp only [inc_atInfinity_affine] at hz
    exact (hbd (by linear_combination hz.1 - hz.2)).elim
  | atInfinity t => simp at hz
  | last => rfl

private theorem common_atInfinity_last (b : K) :
    ∃! z, inc (.atInfinity b) z ∧ inc .last z := by
  refine ⟨.last, by simp, ?_⟩
  intro z hz
  cases z with
  | affine s t => simp at hz
  | atInfinity t => simp at hz
  | last => rfl

/-- Distinct polar lines intersect in exactly one projective point. -/
theorem existsUnique_common_inc {x y : Point K} (hxy : x ≠ y) :
    ∃! z, inc x z ∧ inc y z := by
  cases x with
  | affine a b =>
    cases y with
    | affine c d => exact common_affine_affine a b c d hxy
    | atInfinity d => exact common_affine_atInfinity a b d
    | last => exact common_affine_last a b
  | atInfinity b =>
    cases y with
    | affine c d => simpa only [and_comm] using common_affine_atInfinity c d b
    | atInfinity d =>
      exact common_atInfinity_atInfinity b d fun h => hxy (congrArg Point.atInfinity h)
    | last => exact common_atInfinity_last b
  | last =>
    cases y with
    | affine c d => simpa only [and_comm] using common_affine_last c d
    | atInfinity d => simpa only [and_comm] using common_atInfinity_last d
    | last => exact (hxy rfl).elim

/-- The simple graph obtained by omitting the self-incidences. -/
def graph (K : Type*) [Field K] : SimpleGraph (Point K) where
  Adj x y := x ≠ y ∧ inc x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, inc_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance [DecidableEq K] : DecidableRel (graph K).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ inc x y))

theorem graph_unique_common_neighbor {x y z w : Point K} (hxy : x ≠ y)
    (hxz : (graph K).Adj x z) (hyz : (graph K).Adj y z)
    (hxw : (graph K).Adj x w) (hyw : (graph K).Adj y w) : z = w := by
  obtain ⟨u, _, hu⟩ := existsUnique_common_inc hxy
  exact (hu z ⟨hxz.2, hyz.2⟩).trans (hu w ⟨hxw.2, hyw.2⟩).symm

section Absolute

variable [DecidableEq K]

private def absolutePoint : K ⊕ Unit → Point K
  | .inl t => if (2 : K) = 0 then .affine 0 t else .affine t (-(t * t) / 2)
  | .inr _ => .last

private def absoluteEmbedding : (K ⊕ Unit) ↪ Point K where
  toFun := absolutePoint
  inj' := by
    intro s t h
    cases s <;> cases t <;> by_cases htwo : (2 : K) = 0 <;> simp_all [absolutePoint]

private theorem inc_absolutePoint (s : K ⊕ Unit) : inc (absolutePoint s) (absolutePoint s) := by
  cases s with
  | inl t =>
    by_cases htwo : (2 : K) = 0
    · simp only [absolutePoint, if_pos htwo, inc_affine_affine, zero_mul, add_zero]
      linear_combination t * htwo
    · simp only [absolutePoint, if_neg htwo, inc_affine_affine]
      linear_combination (div_mul_cancel₀ (-(t * t)) htwo)
  | inr t => simp [absolutePoint]

private theorem exists_absolutePoint_of_inc {x : Point K} (h : inc x x) : ∃ s, absolutePoint s = x := by
  cases x with
  | affine a b =>
    rw [inc_affine_affine] at h
    by_cases htwo : (2 : K) = 0
    · have ha : a * a = 0 := by linear_combination h - b * htwo
      have haz : a = 0 := (mul_eq_zero.mp ha).elim id id
      exact ⟨.inl b, by simp [absolutePoint, htwo, haz]⟩
    · have hbe : b = -(a * a) / 2 := (eq_div_iff htwo).mpr (by linear_combination h)
      exact ⟨.inl a, by simp [absolutePoint, htwo, hbe]⟩
  | atInfinity b => simp at h
  | last => exact ⟨.inr (), rfl⟩

variable [Fintype K]

/-- The points that lie on their own polar line. -/
def absolutePoints (K : Type*) [Field K] [DecidableEq K] [Fintype K] : Finset (Point K) :=
  Finset.univ.filter (fun x => inc x x)

@[simp] theorem mem_absolutePoints {x : Point K} : x ∈ absolutePoints K ↔ inc x x := by
  simp [absolutePoints]

theorem card_absolutePoints : (absolutePoints K).card = Fintype.card K + 1 := by
  have heq : absolutePoints K = Finset.univ.map (absoluteEmbedding (K := K)) := by
    ext x
    rw [mem_absolutePoints, Finset.mem_map]
    constructor
    · intro hx
      obtain ⟨t, ht⟩ := exists_absolutePoint_of_inc hx
      exact ⟨t, Finset.mem_univ _, ht⟩
    · rintro ⟨t, _, rfl⟩
      exact inc_absolutePoint t
  simp [heq]

end Absolute

section Counts

variable [Fintype K] [DecidableEq K]

theorem card_row_inter {x y : Point K} (hxy : x ≠ y) : ((row x) ∩ (row y)).card = 1 := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_common_inc hxy
  have heq : row x ∩ row y = {u} := by
    ext z
    simp only [Finset.mem_inter, mem_row, Finset.mem_singleton]
    exact ⟨huniq z, fun hz => hz ▸ hu⟩
  simp [heq]

/-- The symmetric zero-one matrix with the absolute-point entries on its diagonal. -/
def incidenceMatrix (K : Type*) [Field K] [DecidableEq K] : Matrix (Point K) (Point K) ℕ :=
  fun x y => if inc x y then 1 else 0

omit [Fintype K] in
theorem incidenceMatrix_symm (x y : Point K) : incidenceMatrix K x y = incidenceMatrix K y x := by
  have h : inc x y ↔ inc y x := ⟨inc_symm, inc_symm⟩
  simp [incidenceMatrix, h]

theorem incidenceMatrix_row_gram (x y : Point K) :
    (∑ z, incidenceMatrix K x z * incidenceMatrix K y z) =
      if x = y then Fintype.card K + 1 else 1 := by
  have hterm (z : Point K) : incidenceMatrix K x z * incidenceMatrix K y z =
      if inc x z ∧ inc y z then 1 else 0 := by
    by_cases hx : inc x z <;> by_cases hy : inc y z <;> simp [incidenceMatrix, hx, hy]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hfilter : (Finset.univ.filter fun z => inc x z ∧ inc y z) = row x ∩ row y := by
    ext z
    simp
  rw [hfilter]
  by_cases hxy : x = y
  · subst y
    simp
  · simp [hxy, card_row_inter hxy]

private theorem neighborFinset_graph_eq (x : Point K) :
    (graph K).neighborFinset x = (row x).erase x := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, mem_row]
  change (x ≠ y ∧ inc x y) ↔ y ≠ x ∧ inc x y
  exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩

theorem degree_add_absolute_indicator (x : Point K) :
    (graph K).degree x + (if inc x x then 1 else 0) = Fintype.card K + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_graph_eq]
  by_cases hx : inc x x
  · rw [if_pos hx, Finset.card_erase_add_one (mem_row.mpr hx), card_row]
  · rw [if_neg hx, Finset.erase_eq_of_notMem (fun h => hx (mem_row.mp h)), card_row, add_zero]

theorem twice_card_edges :
    2 * (graph K).edgeFinset.card = Fintype.card K * (Fintype.card K + 1) ^ 2 := by
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Point K))) rfl
    (fun x _ => degree_add_absolute_indicator x)
  rw [Finset.sum_add_distrib, (graph K).sum_degrees_eq_twice_card_edges, Finset.sum_boole] at hsum
  change 2 * (graph K).edgeFinset.card + (absolutePoints K).card = _ at hsum
  rw [card_absolutePoints, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Point.card] at hsum
  nlinarith only [hsum]

end Counts

end ErdosC4.Polarity

namespace ErdosC4

/-- The equality graph in Theorem 1.1, transported to a fixed vertex type of the required size. -/
theorem exists_graph_on_fin_of_primePow (q : ℕ) (hq : IsPrimePow q) :
    ∃ G : SimpleGraph (Fin (q ^ 2 + q + 1)),
      (∀ {x y z w}, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x w → G.Adj y w → z = w) ∧
      2 * Nat.card G.edgeSet = q * (q + 1) ^ 2 := by
  classical
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p a
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = p ^ a := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p a ha.ne'
  let e : Fin ((p ^ a) ^ 2 + p ^ a + 1) ≃ Polarity.Point K :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Polarity.Point.card, hc])
  let G := (Polarity.graph K).comap e
  refine ⟨G, ?_, ?_⟩
  · intro x y z w hxy hxz hyz hxw hyw
    exact e.injective (Polarity.graph_unique_common_neighbor (fun heq => hxy (e.injective heq))
      hxz hyz hxw hyw)
  · let i : G ≃g Polarity.graph K := SimpleGraph.Iso.comap e (Polarity.graph K)
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, i.card_edgeFinset_eq,
      Polarity.twice_card_edges, hc]

end ErdosC4
