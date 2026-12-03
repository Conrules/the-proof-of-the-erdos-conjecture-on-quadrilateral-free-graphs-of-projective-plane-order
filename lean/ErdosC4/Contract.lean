import Mathlib.Algebra.IsPrimePow
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Erdős projective-plane order bound, statements and graph convention

`CodegreeOne` expresses (1.1) of the revised manuscript.
`ErdosUpper` and `ErdosEquality` are the two assertions of Theorem 1.1.
-/

namespace ErdosC4

open SimpleGraph

/-- Distinct vertices have at most one common neighbor. -/
def CodegreeOne {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ {x y z w : V}, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x w → G.Adj y w → z = w

/-- The four-cycle is forbidden as a subgraph, with chords allowed in a copy. -/
theorem codegreeOne_iff_free_cycleGraph_four {V : Type*} (G : SimpleGraph V) :
    CodegreeOne G ↔ (cycleGraph 4).Free G := by
  constructor
  · intro h ⟨φ⟩
    have h02 : φ (0 : Fin 4) ≠ φ 2 :=
      fun heq => (by decide : (0 : Fin 4) ≠ 2) (φ.injective heq)
    have heq : φ (1 : Fin 4) = φ 3 := h h02
      (φ.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1))
      (φ.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 1))
      (φ.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 3))
      (φ.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3))
    exact (by decide : (1 : Fin 4) ≠ 3) (φ.injective heq)
  · intro hfree x y z w hxy hxz hyz hxw hyw
    by_contra hzw
    let f : Fin 4 → V := ![x, z, y, w]
    have hf : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [f, hxy, hxy.symm, hzw, Ne.symm hzw, hxz.ne, hxz.ne.symm,
          hyz.ne, hyz.ne.symm, hxw.ne, hxw.ne.symm, hyw.ne, hyw.ne.symm] at hij ⊢
    have hadj : ∀ ⦃i j : Fin 4⦄, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact hxz
        | exact hxz.symm
        | exact hyz
        | exact hyz.symm
        | exact hxw
        | exact hxw.symm
        | exact hyw
        | exact hyw.symm
        | exact False.elim ((by decide : ¬ (cycleGraph 4).Adj _ _) hij)
    exact hfree ⟨⟨⟨f, fun h => hadj h⟩, hf⟩⟩

/-- The point count at projective-plane order `q`. -/
def planeOrder (q : ℕ) : ℕ := q ^ 2 + q + 1

/-- The claimed extremal edge count at projective-plane order `q`. -/
def edgeTarget (q : ℕ) : ℕ := q * (q + 1) ^ 2 / 2

/-- The upper-bound assertion of Theorem 1.1 of the revised manuscript. -/
def ErdosUpper : Prop :=
  ∀ q : ℕ, 2 ≤ q → extremalNumber (planeOrder q) (cycleGraph 4) ≤ edgeTarget q

/-- The prime-power equality assertion of Theorem 1.1, the exact conjecture. -/
def ErdosEquality : Prop :=
  ∀ q : ℕ, IsPrimePow q → extremalNumber (planeOrder q) (cycleGraph 4) = edgeTarget q

end ErdosC4

#print axioms ErdosC4.codegreeOne_iff_free_cycleGraph_four
