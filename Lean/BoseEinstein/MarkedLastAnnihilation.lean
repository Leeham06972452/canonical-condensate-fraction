import BoseEinstein.MarkedBufferCoordinates

/-!
# A one-packet integral for the last marked label
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal

noncomputable section

/-- Integrate the last coordinate against one free heat packet. -/
def markedLastHeatIntegral (b : Box) (m : ℕ) (t : ℝ) (x : Torus b.side)
    (F : Configuration (b.withParticles (m + 1)) → ℂ) (Y : Configuration (b.withParticles m)) : ℂ :=
  (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) * ∫ z : Torus b.side,
    ((freeTorusHeatKernel b.side t x z).toReal : ℂ) * F (mergeSingletonBath b m (Fin.last m) (z, Y))

theorem measurable_markedLastHeatIntegral (b : Box) (m : ℕ) (t : ℝ) (x : Torus b.side)
    {F : Configuration (b.withParticles (m + 1)) → ℂ} (hF : Measurable F) :
    Measurable (markedLastHeatIntegral b m t x F) := by
  let μ := (volume : Measure (Torus b.side))
  let S := Configuration (b.withParticles m) × Torus b.side
  have hM : Measurable (fun p : S ↦ mergeSingletonBath b m (Fin.last m) (p.2, p.1)) :=
    (measurePreserving_mergeSingletonBath b m (Fin.last m)).measurable.comp measurable_swap
  have hK : Measurable (fun p : S ↦ ((freeTorusHeatKernel b.side t x p.2).toReal : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (((measurable_freeTorusHeatKernel b.side t).comp
      (measurable_const.prodMk measurable_snd)).ennreal_toReal)
  exact ((hK.mul (hF.comp hM)).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.const_mul _

set_option maxHeartbeats 650000 in
theorem measurable_freeTorusHeatKernel_right (L : SideLength) (t : ℝ) (x : Torus L) :
    Measurable (fun z : Torus L ↦ freeTorusHeatKernel L t x z) := by
  let K (p : Torus L × Torus L) := freeTorusHeatKernel L t p.1 p.2
  have hK : Measurable K := measurable_freeTorusHeatKernel L t
  have hP : Measurable (fun z : Torus L ↦ (x, z)) := measurable_const.prodMk measurable_id
  change Measurable (K ∘ (fun z : Torus L ↦ (x, z)))
  exact hK.comp hP

theorem integrable_freeTorusHeatKernel_toReal (L : SideLength) {t : ℝ} (ht : 0 < t) (x : Torus L) :
    Integrable (fun z ↦ (freeTorusHeatKernel L t x z).toReal) (volume : Measure (Torus L)) := by
  apply integrable_toReal_of_lintegral_ne_top (measurable_freeTorusHeatKernel_right L t x).aemeasurable
  rw [lintegral_freeTorusHeatKernel_right L ht x]
  exact ENNReal.one_ne_top

private theorem integral_freeTorusHeatKernel_toReal (L : SideLength) {t : ℝ} (ht : 0 < t) (x : Torus L) :
    (∫ z : Torus L, (freeTorusHeatKernel L t x z).toReal) = 1 := by
  have hFin : ∀ᵐ z ∂(volume : Measure (Torus L)), freeTorusHeatKernel L t x z < ∞ :=
    Eventually.of_forall (fun z ↦ (freeTorusHeatKernel_ne_top L ht x z).lt_top)
  rw [integral_toReal (measurable_freeTorusHeatKernel_right L t x).aemeasurable hFin,
    lintegral_freeTorusHeatKernel_right L ht x, ENNReal.toReal_one]

private theorem norm_integral_mul_of_unit_mass {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : X → ℝ} (hK : Integrable K μ) (hK₀ : ∀ x, 0 ≤ K x) (hK₁ : (∫ x, K x ∂μ) = 1)
    {F : X → ℂ} {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) :
    ‖∫ x, (K x : ℂ) * F x ∂μ‖ ≤ M := by
  calc
    _ ≤ ∫ x, K x * M ∂μ := by
      apply norm_integral_le_of_norm_le (hK.mul_const M)
      refine Eventually.of_forall (fun x ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK₀ x)]
      exact mul_le_mul_of_nonneg_left (hM x) (hK₀ x)
    _ = M := by rw [integral_mul_const, hK₁, one_mul]

theorem norm_markedLastHeatIntegral_le (b : Box) (m : ℕ) {t : ℝ} (ht : 0 < t) (x : Torus b.side)
    {F : Configuration (b.withParticles (m + 1)) → ℂ} {M : ℝ} (hM : ∀ X, ‖F X‖ ≤ M)
    (Y : Configuration (b.withParticles m)) :
    ‖markedLastHeatIntegral b m t x F Y‖ ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * M := by
  rw [markedLastHeatIntegral, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact norm_integral_mul_of_unit_mass (integrable_freeTorusHeatKernel_toReal b.side ht x)
    (fun _ ↦ ENNReal.toReal_nonneg) (integral_freeTorusHeatKernel_toReal b.side ht x) (fun z ↦ hM _)

set_option maxHeartbeats 900000 in
/-- The heat-packet annihilator uses the explicit last-coordinate
integral for every almost-everywhere representative of the full wave. -/
theorem hardSphereHeatAnnihilation_last_ae (b : Box) (m : ℕ) (a : ℝ) {t : ℝ}
    (ht : 0 < t) (hL : 1 ≤ b.side.val) (x : Torus b.side)
    (ψ : HardSphereL2 (b.withParticles (m + 1)) a)
    {F : Configuration (b.withParticles (m + 1)) → ℂ} (hF : ψ.val.val =ᵐ[volume] F) :
    (hardSphereBathAnnihilation b m (Fin.last m) a (freeHeatPacket b.side ht hL x)
      MeasurableSet.univ ψ).val.val =ᵐ[volume] markedLastHeatIntegral b m t x F := by
  let μ := (volume : Measure (Torus b.side))
  let ν := (volume : Measure (Configuration (b.withParticles m)))
  let P (p : Configuration (b.withParticles m) × Torus b.side) :=
    mergeSingletonBath b m (Fin.last m) (p.2, p.1)
  let g := freeHeatPacket b.side ht hL x
  have hP : MeasurePreserving P (ν.prod μ) volume :=
    (measurePreserving_mergeSingletonBath b m (Fin.last m)).comp
      (Measure.measurePreserving_swap (μ := ν) (ν := μ))
  have hFib := Measure.ae_ae_of_ae_prod (hP.quasiMeasurePreserving.ae hF)
  filter_upwards [hardSphereBathAnnihilation_ae b m (Fin.last m) g MeasurableSet.univ ψ, hFib]
    with Y hY hFY
  rw [hY, markedLastHeatIntegral, Measure.restrict_univ]
  congr 1
  apply integral_congr_ae
  filter_upwards [freeHeatPacket_ae b.side ht hL x, hFY] with z hz hFz
  change ψ.val.val (mergeSingletonBath b m (Fin.last m) (z, Y)) =
    F (mergeSingletonBath b m (Fin.last m) (z, Y)) at hFz
  rw [show g z = ((freeTorusHeatKernel b.side t x z).toReal : ℂ) from hz, Complex.conj_ofReal, hFz]

end
end BoseEinstein
