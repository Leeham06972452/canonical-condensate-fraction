import BoseEinstein.OpenArmBridgeContactWeight

/-!
# Dilute scales for the frozen-bath bound

At a fixed macroscopic radius the mesh count is bounded by a constant
times `u^(-7/4)`. A padded contact radius of order `u^(4/5)`, together
with the variance floor of order `u^(1/4)`, gives the loss `u^(11/40)`.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking OAI.HardSphere.Wiener
open scoped ENNReal NNReal

noncomputable section

private theorem openArm_meshCost_dilute_scale {u A B : ℝ} (hu : 0 < u) :
    B * u ^ (-(7 / 4) : ℝ) *
        (2 * (A * u ^ (4 / 5 : ℝ)) * (Real.sqrt (2 * Real.pi * u ^ (1 / 4 : ℝ)))⁻¹) ^ 3 =
      (B * (2 * A * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * u ^ (11 / 40 : ℝ) := by
  have hSqrt : Real.sqrt (2 * Real.pi * u ^ (1 / 4 : ℝ)) =
      Real.sqrt (2 * Real.pi) * u ^ (1 / 8 : ℝ) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]
    norm_num
  have hRadius : 2 * (A * u ^ (4 / 5 : ℝ)) * (Real.sqrt (2 * Real.pi * u ^ (1 / 4 : ℝ)))⁻¹ =
      (2 * A * (Real.sqrt (2 * Real.pi))⁻¹) * u ^ (27 / 40 : ℝ) := by
    rw [hSqrt, mul_inv_rev, ← Real.rpow_neg hu.le]
    calc
      _ = (2 * A * (Real.sqrt (2 * Real.pi))⁻¹) * (u ^ (4 / 5 : ℝ) * u ^ (-(1 / 8) : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hu]; norm_num
  rw [hRadius, mul_pow]
  calc
    _ = (B * (2 * A * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) *
          (u ^ (-(7 / 4) : ℝ) * (u ^ (27 / 40 : ℝ)) ^ 3) := by ring
    _ = _ := by rw [← Real.rpow_mul_natCast hu.le, ← Real.rpow_add hu]; norm_num

/-- The Section 9.2 contact estimate for the mesh of lifted overlaps.
The count includes all regular visitors, all overlap intervals of each
visitor, and any lifts required in the mesh. -/
theorem OpenArmBathMesh.measure_samples_le_dilute {F J : Type*} [Fintype J]
    (m : OpenArmBathMesh F J) (t : ℝ) (a x : Point) (frozen : F → Time → Point)
    {u A B r : ℝ} (hu : 0 < u) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hR : r ≤ A * u ^ (4 / 5 : ℝ))
    (hCard : (Fintype.card J : ℝ) ≤ B * u ^ (-(7 / 4) : ℝ))
    (hVar : ∀ j, u ^ (1 / 4 : ℝ) ≤ (legVariance t (m.armTime j) : ℝ)) :
    OAI.HardSphere.Bridge.law (⋃ j, m.sample (fun β s ↦ leg t a x β s) frozen r j) ≤
      ENNReal.ofReal ((B * (2 * A * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * u ^ (11 / 40 : ℝ)) := by
  have hFloor : 0 < u ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hu _
  apply (m.measure_samples_le t a x frozen hFloor hVar hr).trans
  have hCoeff : 0 ≤ (Real.sqrt (2 * Real.pi * u ^ (1 / 4 : ℝ)))⁻¹ := by positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card J : ℝ)),
    ← openArm_meshCost_dilute_scale hu]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul hCard
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num)) hCoeff) 3)
    (by positivity) (by positivity)

/-- Multiply the retained fraction by the free endpoint kernel. The
separate quality-loss parameter can include confinement, regularity and
within-arm contact losses. -/
theorem OpenArmBathMesh.bridgeKernel_bounds_dilute {F J : Type*} [Fintype J]
    (m : OpenArmBathMesh F J) (t : ℝ) (a x : Point) (frozen : F → Time → Point)
    (good : Set OAI.HardSphere.Bridge.Noise) (hGood : MeasurableSet good)
    {u A B range r : ℝ} (hu : 0 < u) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hR : r ≤ A * u ^ (4 / 5 : ℝ))
    (hCard : (Fintype.card J : ℝ) ≤ B * u ^ (-(7 / 4) : ℝ))
    (hVar : ∀ j, u ^ (1 / 4 : ℝ) ≤ (legVariance t (m.armTime j) : ℝ))
    (hMesh : good ∩ m.contacts (fun β s ↦ leg t a x β s) frozen range ⊆
      ⋃ j, m.sample (fun β s ↦ leg t a x β s) frozen r j)
    (w : OAI.HardSphere.Bridge.Noise → ℝ≥0∞) (hw : ∀ β, w β ≤ 1)
    (hUnit : ∀ β ∈ good, β ∉ m.contacts (fun β s ↦ leg t a x β s) frozen range → w β = 1)
    (g qualityLoss : ℝ≥0∞) (hQuality : OAI.HardSphere.Bridge.law goodᶜ ≤ qualityLoss) :
    let μ := OAI.HardSphere.Bridge.law
    let k := g * (∫⁻ β, w β ∂μ)
    g * (1 - (qualityLoss + ENNReal.ofReal
      ((B * (2 * A * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * u ^ (11 / 40 : ℝ)))) ≤ k ∧ k ≤ g := by
  let μ := OAI.HardSphere.Bridge.law
  let S := ⋃ j, m.sample (fun β s ↦ leg t a x β s) frozen r j
  have hSafe : ∀ β ∈ good \ S, w β = 1 :=
    fun β hβ ↦ hUnit β hβ.1 (fun hContact ↦ hβ.2 (hMesh ⟨hβ.1, hContact⟩))
  have hW := openArm_weightAverage_bounds μ good S hGood
    (m.measurableSet_bridge_samples t a x frozen r) w hw hSafe
  have hLoss := m.measure_samples_le_dilute t a x frozen hu hB hr hR hCard hVar
  have hLower := (tsub_le_tsub_left (add_le_add hQuality hLoss) (1 : ℝ≥0∞)).trans hW.1
  have hg : 0 ≤ g := zero_le
  refine ⟨mul_le_mul_of_nonneg_left hLower hg, ?_⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hW.2 hg

end
end BoseEinstein
