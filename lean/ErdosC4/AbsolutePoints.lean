import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.Tactic.NoncommRing

/-!
# The absolute-point bound

This is Lemma 6.1 of the revised paper. The incidence argument works directly with
finite sets of row indices. In place of the real spectral argument for existence,
we reduce the incidence matrix modulo a prime divisor of the order.
-/

namespace ErdosC4

open scoped BigOperators Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

private def ones (f : V → ℤ) : Finset V :=
  Finset.univ.filter fun i => f i = 1

omit [DecidableEq V] in
private theorem sum_eq_card_ones (f : V → ℤ) (hf : ∀ i, f i = 0 ∨ f i = 1) :
    (∑ i, f i) = ((ones f).card : ℤ) := by
  calc
    (∑ i, f i) = ∑ i : V, if f i = 1 then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hf i with hi | hi <;> simp [hi]
    _ = ((ones f).card : ℤ) := by
      rw [← Finset.sum_filter]
      simp [ones]

private def line (M : Matrix V V ℤ) (v : V) : Finset V := ones (M v)

private def absolute (M : Matrix V V ℤ) : Finset V := ones fun v => M v v

omit [DecidableEq V] in
private theorem mem_line {M : Matrix V V ℤ} {v w : V} :
    w ∈ line M v ↔ M v w = 1 := by
  simp [line, ones]

omit [DecidableEq V] in
private theorem mem_absolute {M : Matrix V V ℤ} {v : V} :
    v ∈ absolute M ↔ v ∈ line M v := by
  simp [absolute, line, ones]

omit [DecidableEq V] in
private theorem symm_mem_line {M : Matrix V V ℤ} (hs : M.IsSymm) {x y : V} :
    x ∈ line M y ↔ y ∈ line M x := by
  simp only [mem_line]
  rw [hs.apply]

omit [DecidableEq V] in
private theorem card_line (q : ℕ) (M : Matrix V V ℤ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hrows : ∀ i, ∑ j, M i j = (q : ℤ) + 1) (v : V) :
    (line M v).card = q + 1 := by
  have h := (sum_eq_card_ones (M v) (h01 v)).symm.trans (hrows v)
  change ((line M v).card : ℤ) = (q : ℤ) + 1 at h
  exact_mod_cast h

private theorem unique_line_intersection (q : ℕ) (M : Matrix V V ℤ)
    (hs : M.IsSymm) (h01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hSq : M * M = (q : ℤ) • (1 : Matrix V V ℤ) + Matrix.of (fun _ _ => (1 : ℤ)))
    {v w : V} (hvw : v ≠ w) :
    ∃! u, u ∈ line M v ∧ u ∈ line M w := by
  let f : V → ℤ := fun u => M v u * M w u
  have hf : ∀ u, f u = 0 ∨ f u = 1 := by
    intro u
    rcases h01 v u with hv | hv <;> rcases h01 w u with hw | hw <;> simp [f, hv, hw]
  have heq : ones f = line M v ∩ line M w := by
    ext u
    simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, f]
    rcases h01 v u with hv | hv <;> rcases h01 w u with hw | hw <;> simp [mem_line, hv, hw]
  have hprod : (∑ u, f u) = (1 : ℤ) := by
    calc
      (∑ u, f u) = (M * M) v w := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro u _
        simp only [f, hs.apply w u]
      _ = 1 := by
        rw [hSq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hvw]
        simp
  have h := (sum_eq_card_ones f hf).symm.trans hprod
  have hcard : (line M v ∩ line M w).card = 1 := by
    rw [heq] at h
    exact_mod_cast h
  simpa only [Finset.mem_inter] using Finset.card_eq_one_iff_existsUnique.mp hcard

private theorem trace_mod_prime (q : ℕ) (p : ℕ) [Fact p.Prime] (hpq : p ∣ q)
    (hcard : Fintype.card V = q ^ 2 + q + 1) (M : Matrix V V ℤ)
    (hs : M.IsSymm) (hrows : ∀ i, ∑ j, M i j = (q : ℤ) + 1)
    (hSq : M * M = (q : ℤ) • (1 : Matrix V V ℤ) + Matrix.of (fun _ _ => (1 : ℤ))) :
    (M.trace : ZMod p) = 1 := by
  let f : ℤ →+* ZMod p := Int.castRingHom _
  let N : Matrix V V (ZMod p) := f.mapMatrix M
  let J : Matrix V V (ZMod p) := Matrix.of (fun _ _ => 1)
  have hq : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).2 hpq
  have hn : (Fintype.card V : ZMod p) = 1 := by
    rw [hcard]
    push_cast
    simp [hq]
  have hN : N * N = J := by
    rw [← map_mul, hSq]
    ext i j
    change f (((q : ℤ) • (1 : Matrix V V ℤ) + Matrix.of (fun _ _ => 1) : Matrix V V ℤ) i j) = 1
    rw [Matrix.add_apply, Matrix.smul_apply, zsmul_eq_mul, map_add, map_mul]
    simp [f, hq]
  have hr (i : V) : ∑ j, N i j = 1 := by
    have hi := congrArg f (hrows i)
    simpa [N, f, RingHom.mapMatrix_apply, map_sum, hq] using hi
  have hc (j : V) : ∑ i, N i j = 1 := by
    simpa [N, RingHom.mapMatrix_apply, hs.apply] using hr j
  have hNJ : N * J = J := by
    ext i j
    rw [Matrix.mul_apply]
    simpa [J] using hr i
  have hJN : J * N = J := by
    ext i j
    rw [Matrix.mul_apply]
    simpa [J] using hc j
  have hJJ : J * J = J := by
    ext i j
    rw [Matrix.mul_apply]
    simpa [J] using hn
  have htraceJ : J.trace = 1 := by
    simpa [J, Matrix.trace, Matrix.diag] using hn
  have hnil : (N - J) ^ 2 = 0 := by
    calc
      (N - J) ^ 2 = N * N - N * J - J * N + J * J := by noncomm_ring
      _ = 0 := by rw [hN, hNJ, hJN, hJJ]; abel
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, hnil⟩).eq_zero
  rw [Matrix.trace_sub, sub_eq_zero, htraceJ] at ht
  simpa [N, f, RingHom.mapMatrix_apply, Matrix.trace, map_sum] using ht

private theorem exists_absolute (q : ℕ) (hq : 2 ≤ q)
    (hcard : Fintype.card V = q ^ 2 + q + 1) (M : Matrix V V ℤ)
    (hs : M.IsSymm) (h01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hrows : ∀ i, ∑ j, M i j = (q : ℤ) + 1)
    (hSq : M * M = (q : ℤ) • (1 : Matrix V V ℤ) + Matrix.of (fun _ _ => (1 : ℤ))) :
    (absolute M).Nonempty := by
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (n := q) (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  have htrace : M.trace ≠ 0 := by
    intro h
    have := trace_mod_prime q p hpq hcard M hs hrows hSq
    simp [h] at this
  apply Finset.nonempty_iff_ne_empty.mpr
  intro hempty
  apply htrace
  have htrace' : M.trace = ((absolute M).card : ℤ) :=
    sum_eq_card_ones (fun i => M i i) (fun i => h01 i i)
  simpa only [hempty, Finset.card_empty, Nat.cast_zero] using htrace'

omit [DecidableEq V] in
private theorem abs_unique_on_absolute_line {M : Matrix V V ℤ}
    (hs : M.IsSymm)
    (hinter : ∀ ⦃v w : V⦄, v ≠ w → ∃! u, u ∈ line M v ∧ u ∈ line M w)
    {v u : V} (hv : v ∈ absolute M) (hu : u ∈ absolute M) (huv : u ∈ line M v) :
    u = v := by
  by_contra hne
  obtain ⟨z, _, hz⟩ := hinter hne
  have h1 := hz u ⟨mem_absolute.mp hu, huv⟩
  have h2 := hz v ⟨(symm_mem_line hs).mp huv, mem_absolute.mp hv⟩
  exact hne (h1.trans h2.symm)

private theorem abs_card_mod_of_nonabsolute_line {M : Matrix V V ℤ}
    (hs : M.IsSymm)
    (hinter : ∀ ⦃v w : V⦄, v ≠ w → ∃! u, u ∈ line M v ∧ u ∈ line M w)
    {v : V} (hv : v ∉ absolute M) :
    (line M v).card ≡ (line M v ∩ absolute M).card [MOD 2] := by
  classical
  have hne (u : {u // u ∈ line M v}) : (u : V) ≠ v := by
    intro h
    apply hv
    apply mem_absolute.mpr
    have hm : (u : V) ∈ line M v := u.property
    simpa only [h] using hm
  let f : Function.End {u // u ∈ line M v} := fun u =>
    ⟨(hinter (hne u)).choose, (hinter (hne u)).choose_spec.1.2⟩
  have hspec (u : {u // u ∈ line M v}) : (f u : V) ∈ line M u :=
    (hinter (hne u)).choose_spec.1.1
  have huniq (u : {u // u ∈ line M v}) (w : V)
      (hw : w ∈ line M u) (hwv : w ∈ line M v) : w = (f u : V) :=
    (hinter (hne u)).choose_spec.2 w ⟨hw, hwv⟩
  have hf (u : {u // u ∈ line M v}) : f (f u) = u := by
    apply Subtype.ext
    exact (huniq (f u) u ((symm_mem_line hs).mp (hspec u)) u.property).symm
  have hfix (u : {u // u ∈ line M v}) : f u = u ↔ (u : V) ∈ absolute M := by
    constructor
    · intro h
      rw [mem_absolute]
      simpa [h] using hspec u
    · intro h
      apply Subtype.ext
      exact (huniq u u (mem_absolute.mp h) u.property).symm
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow : f ^ 2 ^ (1 : ℕ) = 1 := by
    change f ^ 2 = 1
    rw [pow_two]
    funext u
    exact hf u
  let e : f.fixedPoints ≃ {u // u ∈ line M v ∩ absolute M} :=
    { toFun := fun u =>
        ⟨u.val.val, Finset.mem_inter.mpr ⟨u.val.property, (hfix u.val).mp u.property⟩⟩
      invFun := fun u =>
        ⟨⟨u.val, (Finset.mem_inter.mp u.property).1⟩,
          (hfix _).mpr (Finset.mem_inter.mp u.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcards := Fintype.card_congr e
  have hmod := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 2) (n := 1) hpow
  rw [hcards] at hmod
  simpa only [Fintype.card_coe] using hmod

private theorem count_absolute_via_lines {M : Matrix V V ℤ}
    (hs : M.IsSymm)
    (hinter : ∀ ⦃v w : V⦄, v ≠ w → ∃! u, u ∈ line M v ∧ u ∈ line M w)
    (p : V) (hex : ∀ v ∈ line M p, ∃ a ∈ line M v, a ∈ absolute M ∧ (v ≠ p → a ≠ p)) :
    (line M p).card ≤ (absolute M).card := by
  classical
  let pick : V → V := fun v => if hv : v ∈ line M p then (hex v hv).choose else p
  have hp (v : V) (hv : v ∈ line M p) :
      pick v ∈ line M v ∧ pick v ∈ absolute M ∧ (v ≠ p → pick v ≠ p) := by
    simpa only [pick, dif_pos hv] using (hex v hv).choose_spec
  apply Finset.card_le_card_of_injOn pick
  · intro v hv
    exact (hp v hv).2.1
  · intro v hv w hw hEq
    by_contra hne
    obtain ⟨z, _, hz⟩ := hinter hne
    have hpz := hz p ⟨(symm_mem_line hs).mp hv, (symm_mem_line hs).mp hw⟩
    have haz := hz (pick v) ⟨(hp v hv).1, hEq ▸ (hp w hw).1⟩
    have hap : pick v = p := haz.trans hpz.symm
    by_cases hvp : v = p
    · exact (hp w hw).2.2 (fun hwp => hne (hvp.trans hwp.symm)) (hEq ▸ hap)
    · exact (hp v hv).2.2 hvp hap

/-- Lemma 6.1 of the revised paper. A symmetric zero–one incidence matrix of projective
plane order has at least q+1 absolute points, measured by its trace. -/
theorem trace_ge_order_add_one (q : ℕ) (hq : 2 ≤ q)
    (hcard : Fintype.card V = q ^ 2 + q + 1) (M : Matrix V V ℤ)
    (hSymm : M.IsSymm) (h01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hrows : ∀ i, ∑ j, M i j = (q : ℤ) + 1)
    (hSq : M * M = (q : ℤ) • (1 : Matrix V V ℤ) + Matrix.of (fun _ _ => (1 : ℤ))) :
    (q : ℤ) + 1 ≤ M.trace := by
  classical
  have hline := card_line q M h01 hrows
  have hinter : ∀ ⦃v w : V⦄, v ≠ w → ∃! u, u ∈ line M v ∧ u ∈ line M w :=
    fun ⦃_ _⦄ h => unique_line_intersection q M hSymm h01 hSq h
  have hparity {v : V} (hv : v ∉ absolute M) :=
    abs_card_mod_of_nonabsolute_line hSymm hinter hv
  obtain ⟨a, ha⟩ := exists_absolute q hq hcard M hSymm h01 hrows hSq
  have hb : q + 1 ≤ (absolute M).card := by
    by_cases he : Even q
    · have every_line_has_absolute (v : V) : (line M v ∩ absolute M).Nonempty := by
        by_cases hv : v ∈ absolute M
        · exact ⟨v, Finset.mem_inter.mpr ⟨mem_absolute.mp hv, hv⟩⟩
        · apply Finset.card_pos.mp
          have hm := hparity hv
          rw [hline v] at hm
          change (q + 1) % 2 = (line M v ∩ absolute M).card % 2 at hm
          obtain ⟨m, hm'⟩ := he
          omega
      have hmore : 1 < (line M a).card := by rw [hline]; omega
      obtain ⟨p, hp, hpa⟩ := Finset.exists_mem_ne hmore a
      have hn : p ∉ absolute M :=
        fun h => hpa (abs_unique_on_absolute_line hSymm hinter ha h hp)
      rw [← hline p]
      apply count_absolute_via_lines hSymm hinter p
      intro v _
      obtain ⟨b, hb⟩ := every_line_has_absolute v
      obtain ⟨hbl, hba⟩ := Finset.mem_inter.mp hb
      exact ⟨b, hbl, hba, fun _ h => hn (h ▸ hba)⟩
    · rw [← hline a]
      apply count_absolute_via_lines hSymm hinter a
      intro v hv
      have hav : a ∈ line M v := (symm_mem_line hSymm).mp hv
      by_cases hva : v = a
      · exact ⟨a, hav, ha, fun h => (h hva).elim⟩
      · have hvn : v ∉ absolute M :=
          fun h => hva (abs_unique_on_absolute_line hSymm hinter h ha hav).symm
        have hm := hparity hvn
        rw [hline v] at hm
        change (q + 1) % 2 = (line M v ∩ absolute M).card % 2 at hm
        have hpos : 0 < (line M v ∩ absolute M).card :=
          Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨hav, ha⟩⟩
        have hmore : 1 < (line M v ∩ absolute M).card := by
          rw [Nat.even_iff] at he
          omega
        obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne hmore a
        obtain ⟨hbl, habs⟩ := Finset.mem_inter.mp hb
        exact ⟨b, hbl, habs, fun _ => hba⟩
  have htrace : M.trace = ((absolute M).card : ℤ) :=
    sum_eq_card_ones (fun i => M i i) (fun i => h01 i i)
  rw [htrace]
  exact_mod_cast hb

end ErdosC4
