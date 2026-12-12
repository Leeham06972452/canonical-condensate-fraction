import BoseEinstein.HardSphereVacancyInsertion
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Counting sites excluded by the path tests and the cut positions
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The sites whose defects occur in the specified outcome. -/
def failedSites {X I : Type*} [Fintype I] (A : I → Set X) (x : X) : Finset I := by
  classical
  exact Finset.univ.filter (fun i ↦ x ∈ A i)

theorem mem_failedSites_iff {X I : Type*} [Fintype I] (A : I → Set X) (x : X) (i : I) :
    i ∈ failedSites A x ↔ x ∈ A i := by
  classical
  simp [failedSites]

theorem cast_card_failedSites {X I : Type*} [Fintype I] (A : I → Set X) (x : X) :
    ((failedSites A x).card : ℝ) = ∑ i, (A i).indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  calc
    _ = ∑ _ ∈ failedSites A x, (1 : ℝ) := by simp
    _ = _ := by
      rw [failedSites, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : x ∈ A i <;> simp [hi]

theorem measurable_card_failedSites {X I : Type*} [MeasurableSpace X] [Fintype I]
    (A : I → Set X) (hA : ∀ i, MeasurableSet (A i)) :
    Measurable (fun x ↦ ((failedSites A x).card : ℝ)) := by
  simp only [cast_card_failedSites]
  exact Finset.measurable_fun_sum _ (fun i _ ↦ measurable_const.indicator (hA i))

theorem sum_indicator_eq_failedSites_card {X I : Type*} [Fintype I]
    (A : I → Set X) (x : X) :
    (∑ i, (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) = ((failedSites A x).card : ℝ≥0∞) := by
  classical
  calc
    _ = ∑ i ∈ failedSites A x, (1 : ℝ≥0∞) := by
      rw [failedSites, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      by_cases hi : x ∈ A i <;> simp [hi]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

set_option maxHeartbeats 1150000 in
/-- A first-moment bound controls the number of failed site tests
without any assumption of independence between sites. -/
theorem measureReal_failedSites_ge_le {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsFiniteMeasure μ] (A : I → Set X) (hA : ∀ i, MeasurableSet (A i))
    {ε q : ℝ} (hε : 0 ≤ ε) (hq : 0 < q) (hBound : ∀ i, μ.real (A i) ≤ ε) :
    μ.real {x | q ≤ ((failedSites A x).card : ℝ)} ≤ (Fintype.card I : ℝ) * ε / q := by
  let G (i : I) := (A i).indicator (fun _ ↦ (1 : ℝ≥0∞))
  let F (x : X) := ∑ i, G i x
  have hG (i : I) : Measurable (G i) := measurable_const.indicator (hA i)
  have hF : Measurable F := Finset.measurable_fun_sum _ (fun i _ ↦ hG i)
  have hSet : {x : X | ENNReal.ofReal q ≤ F x} = {x | q ≤ ((failedSites A x).card : ℝ)} := by
    ext x
    change ENNReal.ofReal q ≤ F x ↔ _
    rw [show F x = ((failedSites A x).card : ℝ≥0∞) from sum_indicator_eq_failedSites_card A x,
      ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)]
    rfl
  have hMeasure (i : I) : μ (A i) ≤ ENNReal.ofReal ε := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hε]
    exact hBound i
  have hIntegral : (∫⁻ x, F x ∂μ) ≤ ENNReal.ofReal ((Fintype.card I : ℝ) * ε) := by
    change (∫⁻ x, ∑ i, G i x ∂μ) ≤ _
    rw [lintegral_finsetSum _ (fun i _ ↦ hG i)]
    calc
      _ = ∑ i, μ (A i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact lintegral_indicator_one (hA i)
      _ ≤ ∑ _ : I, ENNReal.ofReal ε := Finset.sum_le_sum (fun i _ ↦ hMeasure i)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have h := (mul_meas_ge_le_lintegral hF (ENNReal.ofReal q)).trans hIntegral
  rw [hSet] at h
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hε)] at hReal
  exact (le_div_iff₀ hq).mpr (by simpa only [Measure.real_def, mul_comm] using hReal)

/-- The sites too close to a particle at either of the two cuts. -/
def sitesNearCutPositions (b : Box) {I : Type*} [Fintype I] (z : I → Torus b.side)
    (a : ℝ) (X : Fin 2 → Configuration b) : Finset I := by
  classical
  exact Finset.univ.filter (fun i ↦ ∃ (u : Fin 2) (j : Fin b.particles), torusDistance b.side (z i) (X u j) < 4 * a)

set_option maxHeartbeats 1050000 in
/-- At most two sites per particle are excluded by the cut test
on a grid whose spacing is at least eight core radii. -/
theorem card_sitesNearCutPositions_le (b : Box) {I : Type*} [Fintype I] (z : I → Torus b.side)
    (a : ℝ) (X : Fin 2 → Configuration b)
    (hSep : ∀ i j, i ≠ j → 8 * a ≤ torusDistance b.side (z i) (z j)) :
    (sitesNearCutPositions b z a X).card ≤ 2 * b.particles := by
  classical
  let B := sitesNearCutPositions b z a X
  have hW (i : B) : ∃ u : Fin 2 × Fin b.particles, torusDistance b.side (z i) (X u.1 u.2) < 4 * a := by
    have h := i.property
    change i.val ∈ Finset.univ.filter (fun i ↦ ∃ (u : Fin 2) (j : Fin b.particles),
      torusDistance b.side (z i) (X u j) < 4 * a) at h
    obtain ⟨u, j, hu⟩ := (Finset.mem_filter.mp h).2
    exact ⟨(u, j), hu⟩
  choose f hf using hW
  have hInj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have hI := hf i
    have hJ := hf j
    rw [← hij] at hJ
    have hTri := torusDistance_triangle b.side (z i) (X (f i).1 (f i).2) (z j)
    rw [torusDistance_comm b.side (X (f i).1 (f i).2) (z j)] at hTri
    linarith [hSep i j hne]
  simpa only [B, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective f hInj

end
end BoseEinstein
