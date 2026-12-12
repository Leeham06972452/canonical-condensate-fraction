import BoseEinstein.ScatteringTrialSpatialListIntensity

/-!
# Exact masses of the physical spatial loops and open chains
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal BigOperators
open private spatialOpenProduct spatialLoopProduct measurable_spatialOpenProduct measurable_spatialLoopProduct
  from BoseEinstein.ScatteringTrialSpatialListIntensity
open private measurable_snoc_const from BoseEinstein.OpenChainIntegral

noncomputable section

private theorem lintegral_pi_succ_first {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SigmaFinite μ] (n : ℕ) {F : (Fin (n + 1) → Ω) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ X, F X ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ)) =
      ∫⁻ x, ∫⁻ Y : Fin n → Ω, F (Fin.cons (α := fun _ ↦ Ω) x Y)
        ∂Measure.pi (fun _ : Fin n ↦ μ) ∂μ := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) 0
  have hE := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm E
  have hP : Measurable (fun p : Ω × (Fin n → Ω) ↦ F (E.symm p)) := hF.comp E.symm.measurable
  rw [hE.lintegral_map_equiv F E.symm, lintegral_prod _ hP.aemeasurable]
  simp only [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_zero, cast_eq]

private theorem lintegral_scaled_spatialOpenProduct {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SigmaFinite μ] {B : Ω × Ω → ℝ≥0∞} (hB : Measurable B)
    (hRow : ∀ x, ∫⁻ y, B (x, y) ∂μ = 1) (n : ℕ) (c r : ℝ≥0∞) :
    (∫⁻ X, c * spatialOpenProduct (fun p ↦ r * B p) n X ∂Measure.pi (fun _ ↦ μ)) =
      c * r ^ n * μ univ := by
  have hMeas : Measurable (fun X ↦ c * spatialOpenProduct (fun p ↦ r * B p) n X) :=
    measurable_const.mul (measurable_spatialOpenProduct (measurable_const.mul hB) n)
  rw [lintegral_pi_succ_first μ n hMeas]
  have h (x : Ω) :
      (∫⁻ Y : Fin n → Ω, c * spatialOpenProduct (fun p ↦ r * B p) n (Fin.cons (α := fun _ ↦ Ω) x Y)
        ∂Measure.pi (fun _ ↦ μ)) = c * r ^ n := by
    simp only [spatialOpenProduct, Fin.cons_zero, Fin.cons_succ]
    have he (Y : Fin n → Ω) : openChainWeight (fun p ↦ r * B p) x Y = r ^ n * openChainWeight B x Y := by
      simp only [openChainWeight, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hZ : Measurable (fun Y : Fin n → Ω ↦ openChainWeight B x Y) :=
      (measurable_openChainWeight hB n).comp (measurable_const.prodMk measurable_id)
    simp_rw [he, ← mul_assoc]
    rw [lintegral_const_mul _ hZ, lintegral_openChainWeight μ hB hRow, mul_one]
  simp_rw [h, lintegral_const]

private theorem spatialLoopProduct_cons_eq_openChain {Ω : Type*} (B : Ω × Ω → ℝ≥0∞) (n : ℕ)
    (x : Ω) (Y : Fin n → Ω) :
    spatialLoopProduct B n (Fin.cons (α := fun _ ↦ Ω) x Y) =
      openChainWeight B x (Fin.snoc (α := fun _ ↦ Ω) Y x) := by
  unfold spatialLoopProduct openChainWeight
  apply Finset.prod_congr rfl
  intro i _
  have hi : Fin.cons (α := fun _ ↦ Ω) x (Fin.snoc (α := fun _ ↦ Ω) Y x) i.castSucc =
      Fin.cons (α := fun _ ↦ Ω) x Y i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]
  have hj : Fin.snoc (α := fun _ ↦ Ω) Y x i =
      Fin.cons (α := fun _ ↦ Ω) x Y (finRotate (n + 1) i) := by rw [Fin.snoc_eq_cons_rotate]
  rw [hi, hj]

private theorem lintegral_scaled_spatialLoopProduct {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SigmaFinite μ] {B : ℝ → Ω × Ω → ℝ≥0∞} (hB : ∀ t, Measurable (B t))
    (hComp : ∀ s t : ℝ, 0 < s → 0 < t → ∀ x y : Ω,
      (∫⁻ a, B s (x, a) * B t (a, y) ∂μ) = B (s + t) (x, y))
    {t : ℝ} (ht : 0 < t) (n : ℕ) (c r : ℝ≥0∞) :
    (∫⁻ X, c * spatialLoopProduct (fun p ↦ r * B t p) n X ∂Measure.pi (fun _ ↦ μ)) =
      c * r ^ (n + 1) * ∫⁻ x, B ((n + 1 : ℕ) * t) (x, x) ∂μ := by
  have hMeas : Measurable (fun X ↦ c * spatialLoopProduct (fun p ↦ r * B t p) n X) :=
    measurable_const.mul (measurable_spatialLoopProduct (measurable_const.mul (hB t)) n)
  rw [lintegral_pi_succ_first μ n hMeas]
  have he (x : Ω) (Y : Fin n → Ω) :
      spatialLoopProduct (fun p ↦ r * B t p) n (Fin.cons (α := fun _ ↦ Ω) x Y) =
        r ^ (n + 1) * openChainWeight (B t) x (Fin.snoc (α := fun _ ↦ Ω) Y x) := by
    rw [← spatialLoopProduct_cons_eq_openChain]
    simp only [spatialLoopProduct, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h (x : Ω) :
      (∫⁻ Y : Fin n → Ω, c * spatialLoopProduct (fun p ↦ r * B t p) n (Fin.cons (α := fun _ ↦ Ω) x Y)
        ∂Measure.pi (fun _ ↦ μ)) = c * r ^ (n + 1) * B ((n + 1 : ℕ) * t) (x, x) := by
    simp_rw [he, ← mul_assoc]
    have hM : Measurable (fun Y : Fin n → Ω ↦ openChainWeight (B t) x (Fin.snoc (α := fun _ ↦ Ω) Y x)) :=
      (measurable_openChainWeight (hB t) (n + 1)).comp (measurable_const.prodMk (measurable_snoc_const n x))
    rw [lintegral_const_mul _ hM, lintegral_openChainWeight_snoc μ hB hComp ht]
  simp_rw [h]
  exact lintegral_const_mul _ ((hB _).comp (measurable_id.prodMk measurable_id))

private theorem heatDiagonal (L : SideLength) (t : ℝ) (x : Torus L) :
    freeTorusHeatKernel L t x x = freeTorusHeatKernel L t 0 0 := by
  simp only [freeTorusHeatKernel, sub_self, Pi.zero_apply]

/-- The physical open-chain intensity at length `n+1` carries the
geometric factor for its `n` ordered transitions. -/
theorem lintegral_scatteringSpatialOpenDensity (L : SideLength) {β : ℝ} (hβ : 0 < β)
    (m D : ℝ) (n : ℕ) :
    (∫⁻ X, scatteringSpatialOpenDensity L β m D n X ∂Measure.pi (fun _ ↦ volume)) =
      ENNReal.ofReal D * (1 - scatteringThermalStepMass β m) ^ 2 *
        scatteringThermalStepMass β m ^ n * (volume : Measure (Torus L)) univ :=
  lintegral_scaled_spatialOpenProduct (volume : Measure (Torus L))
    (measurable_freeTorusHeatKernel L (rescaledKineticCoefficient * β))
    (lintegral_freeTorusHeatKernel_right L (mul_pos rescaledKineticCoefficient_pos hβ)) n
    (ENNReal.ofReal D * (1 - scatteringThermalStepMass β m) ^ 2) (scatteringThermalStepMass β m)

/-- The physical closed-loop intensity is the massive diagonal heat
trace at its full duration divided by the length. -/
theorem lintegral_scatteringSpatialLoopDensity (L : SideLength) {β : ℝ} (hβ : 0 < β)
    (m : ℝ) (n : ℕ) :
    (∫⁻ X, scatteringSpatialLoopDensity L β m n X ∂Measure.pi (fun _ ↦ volume)) =
      (n + 1 : ℝ≥0∞)⁻¹ * scatteringThermalStepMass β m ^ (n + 1) *
        freeTorusHeatKernel L ((n + 1 : ℕ) * (rescaledKineticCoefficient * β)) 0 0 *
        (volume : Measure (Torus L)) univ := by
  have h := lintegral_scaled_spatialLoopProduct (volume : Measure (Torus L))
    (fun t ↦ measurable_freeTorusHeatKernel L t)
    (fun _ _ hs hu ↦ lintegral_freeTorusHeatKernel_convolution L hs hu)
    (mul_pos rescaledKineticCoefficient_pos hβ) n (n + 1 : ℝ≥0∞)⁻¹ (scatteringThermalStepMass β m)
  simp_rw [heatDiagonal, lintegral_const] at h
  exact h.trans (mul_assoc _ _ _).symm

end
end BoseEinstein

