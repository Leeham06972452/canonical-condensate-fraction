import BoseEinstein.LocalCellCubes
import BoseEinstein.LocalPotentialOctant
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor

/-!
# Uniform overlap of enlarged grid cells
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical

noncomputable section

/-- The box centered on a cell's lower corner containing the ball of radius three side lengths. -/
def localGridEnlargedCube (o : Fin 3 → ℝ) (l : ℝ) : Set (Fin 3 → ℝ) :=
  univ.pi (fun j ↦ Icc (o j - 3 * l) (o j + 3 * l))

theorem measurableSet_localGridEnlargedCube (o : Fin 3 → ℝ) (l : ℝ) :
    MeasurableSet (localGridEnlargedCube o l) := MeasurableSet.univ_pi (fun _ ↦ measurableSet_Icc)

theorem isCompact_localGridEnlargedCube (o : Fin 3 → ℝ) (l : ℝ) :
    IsCompact (localGridEnlargedCube o l) :=
  isCompact_univ_pi (fun _ ↦ isCompact_Icc)

theorem mem_localGridEnlargedCube_of_norm (o x : Fin 3 → ℝ) {l : ℝ}
    (hx : positionDisplacementNorm (x - o) ≤ 3 * l) : x ∈ localGridEnlargedCube o l := by
  intro j _
  have h := abs_le.1 ((coordinate_abs_le_positionDisplacementNorm (x - o) j).trans hx)
  change - (3 * l) ≤ x j - o j ∧ x j - o j ≤ 3 * l at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- Any point lies in at most 343 enlarged cubes of a grid with positive side length. -/
theorem card_localGridEnlargedCubes (base x : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l)
    (K : Finset (Fin 3 → ℤ)) :
    (K.filter (fun k ↦ x ∈ localGridEnlargedCube (localGridOrigin base l k) l)).card ≤ 343 := by
  let t (j : Fin 3) := (x j - base j) / l
  let S (j : Fin 3) := Finset.Icc (Int.floor (t j) - 3) (Int.floor (t j) + 3)
  have hSub : K.filter (fun k ↦ x ∈ localGridEnlargedCube (localGridOrigin base l k) l) ⊆
      Fintype.piFinset S := by
    intro k hk
    have hx := (Finset.mem_filter.mp hk).2
    refine Fintype.mem_piFinset.2 (fun j ↦ ?_)
    have hInside : base j + l * (k j : ℝ) - 3 * l ≤ x j ∧
        x j ≤ base j + l * (k j : ℝ) + 3 * l := hx j (mem_univ j)
    have hLt : (k j : ℝ) - 3 ≤ t j := (le_div_iff₀ hl).2 (by nlinarith only [hInside.1])
    have hRt : t j ≤ (k j : ℝ) + 3 := (div_le_iff₀ hl).2 (by nlinarith only [hInside.2])
    have hFloor := Int.floor_le (t j)
    have hCeil := Int.lt_floor_add_one (t j)
    have hLo : ((Int.floor (t j) : ℤ) : ℝ) - 3 ≤ (k j : ℝ) := by linarith only [hFloor, hRt]
    have hHi : (k j : ℝ) < ((Int.floor (t j) : ℤ) : ℝ) + 4 := by linarith only [hCeil, hLt]
    have h₁ : Int.floor (t j) - 3 ≤ k j := by exact_mod_cast hLo
    have h₂ : k j < Int.floor (t j) + 4 := by exact_mod_cast hHi
    exact Finset.mem_Icc.2 ⟨h₁, by omega⟩
  have hCard (j : Fin 3) : (S j).card = 7 := by
    change (Finset.Icc (Int.floor (t j) - 3) (Int.floor (t j) + 3)).card = _
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ (Fintype.piFinset S).card := Finset.card_le_card hSub
    _ = 343 := by rw [Fintype.card_piFinset]; simp [hCard, Finset.prod_const, Fintype.card_fin]

/-- Summing every enlarged-cell integral costs at most the uniform overlap multiplicity. -/
theorem sum_localGridEnlargedCubes_integral_le (base : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l)
    (K : Finset (Fin 3 → ℤ)) (f : (Fin 3 → ℝ) → ℝ) (hf : Integrable f) (hf₀ : ∀ x, 0 ≤ f x) :
    (∑ k ∈ K, ∫ x in localGridEnlargedCube (localGridOrigin base l k) l, f x) ≤ 343 * ∫ x, f x := by
  let Q (k : Fin 3 → ℤ) := localGridEnlargedCube (localGridOrigin base l k) l
  change (∑ k ∈ K, ∫ x in Q k, f x) ≤ _
  have hQ (k : Fin 3 → ℤ) : MeasurableSet (Q k) := measurableSet_localGridEnlargedCube _ _
  simp_rw [← integral_indicator (hQ _)]
  rw [← integral_finsetSum K (fun k _ ↦ hf.indicator (hQ k)), ← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum K (fun k _ ↦ hf.indicator (hQ k))) (hf.const_mul _) ?_
  refine Eventually.of_forall (fun x ↦ ?_)
  have hCard : ((K.filter (fun k ↦ x ∈ Q k)).card : ℝ) ≤ 343 := by
    exact_mod_cast card_localGridEnlargedCubes base x hl K
  simp only [indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hCard (hf₀ x)

end
end BoseEinstein
