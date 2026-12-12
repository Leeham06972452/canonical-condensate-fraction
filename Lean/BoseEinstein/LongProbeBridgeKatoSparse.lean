import BoseEinstein.LongProbeBridgeKatoGaussian

/-!
# Local mass of a sparse field

The count of radius-`r` cubes in a cubical neighborhood controls its field
mass. Translates of the same cover have the same constants, allowing a
summable weighted majorant for an envelope with tails.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.GaussianPacking
open scoped ENNReal

noncomputable section

def katoCubeIndicator (R : ℝ) (c x : Point) : ℝ≥0∞ := (cube c R).indicator (fun _ ↦ 1) x

theorem measurable_katoCubeIndicator (R : ℝ) (c : Point) : Measurable (katoCubeIndicator R c) :=
  measurable_const.indicator measurableSet_Icc

def katoCubeCount {ι : Type*} (z : ι → Point) (R : ℝ) (x : Point) : ℝ≥0∞ :=
  ∑' i, katoCubeIndicator R (z i) x

theorem measurable_katoCubeCount {ι : Type*} [Countable ι] (z : ι → Point) (R : ℝ) :
    Measurable (katoCubeCount z R) := Measurable.tsum (fun i ↦ measurable_katoCubeIndicator R (z i))

private theorem katoCubeIndicator_add (R : ℝ) (x z h : Point) :
    katoCubeIndicator R (z + h) x = katoCubeIndicator R z (x - h) := by
  have hmem : x ∈ cube (z + h) R ↔ x - h ∈ cube z R := by
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> intro j <;>
      have h₁ := h₁ j <;> have h₂ := h₂ j <;> dsimp at * <;> linarith
  by_cases hh : x ∈ cube (z + h) R
  · rw [katoCubeIndicator, katoCubeIndicator, indicator_of_mem hh, indicator_of_mem (hmem.mp hh)]
  · rw [katoCubeIndicator, katoCubeIndicator, indicator_of_notMem hh, indicator_of_notMem (hmem.not.mp hh)]

theorem katoCubeCount_add {ι : Type*} (z : ι → Point) (R : ℝ) (h x : Point) :
    katoCubeCount (fun i ↦ z i + h) R x = katoCubeCount z R (x - h) := by
  simp only [katoCubeCount, katoCubeIndicator_add]

private theorem lintegral_katoCubeIndicator_le {r δ : ℝ} (hr : 0 ≤ r) (hrδ : r ≤ δ)
    (c z : Point) : ∫⁻ x in cube c δ, katoCubeIndicator r z x ≤
      ENNReal.ofReal ((2 * r) ^ 3) * katoCubeIndicator (2 * δ) z c := by
  by_cases hz : c ∈ cube z (2 * δ)
  · rw [show katoCubeIndicator (2 * δ) z c = 1 from indicator_of_mem hz _, mul_one]
    apply (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq
    change (∫⁻ x, (cube z r).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) = _
    rw [lintegral_indicator_const (s := cube z r) measurableSet_Icc,
      one_mul, OAI.HardSphere.GaussianPacking.cube_volume z hr]
  · rw [show katoCubeIndicator (2 * δ) z c = 0 from indicator_of_notMem hz _, mul_zero]
    apply le_of_eq
    rw [← lintegral_zero (μ := (volume : Measure Point).restrict (cube c δ))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (cube c δ))] with x hx
    apply indicator_of_notMem
    intro hy
    apply hz
    constructor <;> intro j <;> have hx₁ := hx.1 j <;> have hx₂ := hx.2 j <;>
      have hy₁ := hy.1 j <;> have hy₂ := hy.2 j <;> dsimp at * <;> linarith

theorem lintegral_katoCubeCount_le {ι : Type*} [Countable ι] (z : ι → Point)
    {r δ : ℝ} (hr : 0 ≤ r) (hrδ : r ≤ δ) (c : Point) :
    (∫⁻ x in cube c δ, katoCubeCount z r x) ≤
      ENNReal.ofReal ((2 * r) ^ 3) * katoCubeCount z (2 * δ) c := by
  simp only [katoCubeCount]
  rw [lintegral_tsum (fun i ↦ (measurable_katoCubeIndicator r (z i)).aemeasurable), ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun i ↦ lintegral_katoCubeIndicator_le hr hrδ c (z i))

/-- A sparse cloud and a summable combination of its translated cube
indicators imply the two field hypotheses in the bridge Kato bound. -/
theorem katoField_bounds_of_sparse_cubes {ι κ : Type*} [Countable ι] [Countable κ]
    (z : ι → Point) (shift : κ → Point) (weight : κ → ℝ≥0∞)
    {r K ν : ℝ} (hr : 0 < r) (hrK : r ≤ K) (C : ℝ≥0∞)
    (hz : ∀ (x : Point) (R : ℝ), r ≤ R → R ≤ 2 * K →
      katoCubeCount z R x ≤ C * ENNReal.ofReal ((R / r) ^ ν))
    {f : Point → ℝ≥0∞} (hf : ∀ x, f x ≤
      ∑' k, weight k * katoCubeCount (fun i ↦ z i + shift k) r x) :
    (∀ x, f x ≤ (∑' k, weight k) * C) ∧
    (∀ (c : Point) (δ : ℝ), r ≤ δ → δ ≤ K →
      ∫⁻ x in cube c δ, f x ≤ ((∑' k, weight k) * C * ENNReal.ofReal (2 ^ ν)) *
        ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ (3 - ν))) := by
  have hK : 0 ≤ K := hr.le.trans hrK
  constructor
  · intro x
    refine (hf x).trans ?_
    rw [← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro k
    rw [katoCubeCount_add]
    apply mul_le_mul_of_nonneg_left _ zero_le
    simpa [hr.ne'] using hz (x - shift k) r le_rfl (by linarith)
  · intro c δ hrδ hδK
    have hδ : 0 < δ := hr.trans_le hrδ
    let A := ENNReal.ofReal ((2 * r) ^ 3)
    let D := ENNReal.ofReal ((2 * δ / r) ^ ν)
    let Q (k : κ) := katoCubeCount (fun i ↦ z i + shift k) r
    have hQ (k : κ) : Measurable (Q k) := measurable_katoCubeCount _ _
    calc
      _ ≤ ∫⁻ x in cube c δ, ∑' k, weight k * Q k x := lintegral_mono hf
      _ = ∑' k, weight k * ∫⁻ x in cube c δ, Q k x := by
        rw [lintegral_tsum (fun k ↦ ((hQ k).const_mul (weight k)).aemeasurable)]
        exact tsum_congr (fun k ↦ lintegral_const_mul _ (hQ k))
      _ ≤ ∑' k, weight k * (A * (C * D)) := by
        apply ENNReal.tsum_le_tsum
        intro k
        apply mul_le_mul_of_nonneg_left _ zero_le
        refine (lintegral_katoCubeCount_le _ hr.le hrδ c).trans ?_
        rw [katoCubeCount_add]
        exact mul_le_mul_of_nonneg_left (hz (c - shift k) _ (by linarith) (by linarith)) zero_le
      _ = _ := by
        have hfactor : A * D = ENNReal.ofReal (2 ^ ν) *
            ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ (3 - ν)) := by
          dsimp [A, D]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have he : (2 * δ / r) ^ ν = 2 ^ ν * ((r / δ) ^ ν)⁻¹ := by
            rw [show 2 * δ / r = 2 * (r / δ)⁻¹ by field_simp,
              Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity)]
          rw [he, Real.rpow_sub (by positivity), Real.rpow_ofNat, div_pow]
          field_simp [Real.rpow_pos_of_pos (show 0 < r / δ by positivity) ν |>.ne']
        calc
          _ = ((∑' k, weight k) * C) * (A * D) := by rw [ENNReal.tsum_mul_right]; ac_rfl
          _ = _ := by rw [hfactor]; ac_rfl

end
end BoseEinstein
