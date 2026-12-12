import BoseEinstein.Model
import BoseEinstein.ModeAssignment

/-!
# Fourier basis of the periodic configuration space

Rescaling all coordinates to the unit torus transfers its Fourier characters.
The normalization accounts for the physical volume in the position Hilbert space.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

noncomputable section

/-- The additive rescaling \(x \mapsto x/L\) of each torus coordinate. -/
def circleToUnit (L : SideLength) : AddCircle L.val ≃ₜ+ UnitAddCircle where
  toAddEquiv := AddCircle.equivAddCircle L.val 1 L.property.ne' one_ne_zero
  continuous_toFun := (AddCircle.homeomorphAddCircle L.val 1 L.property.ne' one_ne_zero).continuous
  continuous_invFun :=
    (AddCircle.homeomorphAddCircle L.val 1 L.property.ne' one_ne_zero).symm.continuous

def unitCoordinates (b : Box) : Configuration b ≃ₜ+ UnitAddTorus (Direction b) where
  toFun X p := circleToUnit b.side (X p.1 p.2)
  invFun z i j := (circleToUnit b.side).symm (z (i, j))
  left_inv X := by
    funext i j
    exact (circleToUnit b.side).symm_apply_apply (X i j)
  right_inv z := by
    funext p
    exact (circleToUnit b.side).apply_symm_apply (z p)
  map_add' X Y := by
    funext p
    exact (circleToUnit b.side).map_add (X p.1 p.2) (Y p.1 p.2)
  continuous_toFun := by
    refine continuous_pi fun p ↦ (circleToUnit b.side).continuous.comp ?_
    exact (continuous_apply p.2).comp (continuous_apply p.1)
  continuous_invFun := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦
      (circleToUnit b.side).symm.continuous.comp (continuous_apply (i, j))

private def unitHaar (b : Box) : Measure (UnitAddTorus (Direction b)) :=
  Measure.pi fun _ ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)

private instance (b : Box) : IsProbabilityMeasure (unitHaar b) := by
  unfold unitHaar
  infer_instance

private instance (b : Box) : (unitHaar b).IsAddHaarMeasure := by
  unfold unitHaar
  infer_instance

/-- Lebesgue measure of the \(N\)-particle configuration torus. -/
theorem configuration_volume_univ (b : Box) :
    (volume : Measure (Configuration b)) Set.univ = ENNReal.ofReal (b.volume ^ b.particles) := by
  have h₁ : (volume : Measure (AddCircle b.side.val)) Set.univ = ENNReal.ofReal b.side.val := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one]
  have h₃ : (volume : Measure (Torus b.side)) Set.univ = ENNReal.ofReal b.volume := by
    change (Measure.pi fun _ : Fin 3 ↦ (volume : Measure (AddCircle b.side.val))) Set.univ = _
    rw [Measure.pi_univ]
    simp only [h₁, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Box.volume]
    exact (ENNReal.ofReal_pow b.side.property.le _).symm
  change (Measure.pi fun _ : Fin b.particles ↦ (volume : Measure (Torus b.side))) Set.univ = _
  rw [Measure.pi_univ]
  simp only [h₃, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow b.volume_pos.le _).symm

theorem configurationVolume_isAddHaarMeasure (b : Box) :
    (volume : Measure (Configuration b)).IsAddHaarMeasure := by
  have circleHaar : (volume : Measure (AddCircle b.side.val)).IsAddHaarMeasure := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.IsAddHaarMeasure.smul AddCircle.haarAddCircle
      (ENNReal.ofReal_pos.2 b.side.property).ne' ENNReal.ofReal_ne_top
  let : ∀ _ : Fin 3, (volume : Measure (AddCircle b.side.val)).IsAddHaarMeasure := fun _ ↦ circleHaar
  have torusHaar : (volume : Measure (Torus b.side)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 ↦ (volume : Measure (AddCircle b.side.val)))
  let : ∀ _ : Fin b.particles, (volume : Measure (Torus b.side)).IsAddHaarMeasure := fun _ ↦ torusHaar
  exact Measure.pi.isAddHaarMeasure (fun _ : Fin b.particles ↦ (volume : Measure (Torus b.side)))

private theorem configuration_volume_map (b : Box) :
    (volume : Measure (Configuration b)).map (unitCoordinates b) =
      ENNReal.ofReal (b.volume ^ b.particles) • unitHaar b := by
  let _ := configurationVolume_isAddHaarMeasure b
  let μ := (volume : Measure (Configuration b)).map (unitCoordinates b)
  have : μ.IsAddHaarMeasure := (unitCoordinates b).isAddHaarMeasure_map volume
  have h := Measure.isAddInvariant_eq_smul_of_compactSpace μ (unitHaar b)
  have hs := congrArg (fun ν : Measure (UnitAddTorus (Direction b)) ↦ ν Set.univ) h
  change (volume : Measure (Configuration b)).map (unitCoordinates b) Set.univ = _ at hs
  have hm : Measurable (unitCoordinates b : Configuration b → _) := (unitCoordinates b).continuous.measurable
  rw [Measure.map_apply hm MeasurableSet.univ,
    Set.preimage_univ, configuration_volume_univ, Measure.smul_apply, measure_univ] at hs
  change ENNReal.ofReal (b.volume ^ b.particles) = μ.addHaarScalarFactor (unitHaar b) * 1 at hs
  rw [mul_one] at hs
  change μ = (↑(μ.addHaarScalarFactor (unitHaar b)) : ℝ≥0∞) • unitHaar b at h
  rwa [← hs] at h

/-- Flatten a labelled list of momentum vectors into one integer per coordinate. -/
def momentumCoordinates (b : Box) : ModeAssignment b.particles ≃ (Direction b → ℤ) where
  toFun k p := k p.1 p.2
  invFun l i j := l (i, j)
  left_inv _ := rfl
  right_inv _ := rfl

private def waveScale (b : Box) : ℂ :=
  ((Real.sqrt (b.volume ^ b.particles))⁻¹ : ℝ)

private theorem waveScale_ne_zero (b : Box) : waveScale b ≠ 0 := by
  have hs := Real.sqrt_pos.2 (pow_pos b.volume_pos b.particles)
  unfold waveScale
  exact_mod_cast inv_ne_zero hs.ne'

private theorem waveScale_mul (b : Box) :
    conj (waveScale b) * waveScale b * (b.volume ^ b.particles : ℝ) = 1 := by
  let V := b.volume ^ b.particles
  have hV : 0 < V := pow_pos b.volume_pos b.particles
  have hs : 0 < Real.sqrt V := Real.sqrt_pos.2 hV
  have h : (Real.sqrt V)⁻¹ * (Real.sqrt V)⁻¹ * V = 1 := by
    calc
      (Real.sqrt V)⁻¹ * (Real.sqrt V)⁻¹ * V =
          (Real.sqrt V)⁻¹ * (Real.sqrt V)⁻¹ * (Real.sqrt V) ^ 2 := by
        rw [Real.sq_sqrt hV.le]
      _ = 1 := by field_simp
  simpa only [waveScale, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_one]
    using congrArg Complex.ofReal h

private def pullUnit (b : Box) : C(UnitAddTorus (Direction b), ℂ) →L[ℂ] C(Configuration b, ℂ) :=
  ContinuousMap.compCLM ℂ ℂ ⟨unitCoordinates b, (unitCoordinates b).continuous⟩

private def normalizedPullUnit (b : Box) :
    C(UnitAddTorus (Direction b), ℂ) →L[ℂ] C(Configuration b, ℂ) :=
  waveScale b • pullUnit b

private theorem normalizedPullUnit_surjective (b : Box) : Function.Surjective (normalizedPullUnit b) := by
  intro f
  refine ⟨(waveScale b)⁻¹ • f.comp ⟨(unitCoordinates b).symm, (unitCoordinates b).symm.continuous⟩, ?_⟩
  ext x
  change waveScale b • ((waveScale b)⁻¹ • f ((unitCoordinates b).symm (unitCoordinates b x))) = f x
  rw [(unitCoordinates b).symm_apply_apply, smul_smul, mul_inv_cancel₀ (waveScale_ne_zero b), one_smul]

/-- The normalized product of the labelled one-particle plane waves. -/
def configurationWave (b : Box) (k : ModeAssignment b.particles) : C(Configuration b, ℂ) :=
  normalizedPullUnit b (UnitAddTorus.mFourier (momentumCoordinates b k))


theorem fourier_circleToUnit (L : SideLength) (n : ℤ) (x : AddCircle L.val) :
    fourier n (circleToUnit L x) = fourier n x := by
  induction x using QuotientAddGroup.induction_on
  rename_i z
  have hr : circleToUnit L (z : AddCircle L.val) =
      (z * (L.val⁻¹ * 1) : ℝ) := AddCircle.equivAddCircle_apply_mk _ _ _ _ _
  rw [hr, fourier_coe_apply, fourier_coe_apply]
  congr 1
  simp only [mul_one, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_one, inv_one,
    div_eq_mul_inv, mul_assoc]

theorem configurationWave_apply (b : Box) (k : ModeAssignment b.particles) (X : Configuration b) :
    configurationWave b k X = ((Real.sqrt (b.volume ^ b.particles))⁻¹ : ℝ) *
      ∏ p : Direction b, fourier (k p.1 p.2) (X p.1 p.2) := by
  change configurationWave b k X = waveScale b *
      ∏ p : Direction b, fourier (k p.1 p.2) (X p.1 p.2)
  change waveScale b * (∏ p : Direction b, fourier (k p.1 p.2)
      (circleToUnit b.side (X p.1 p.2))) = _
  simp only [fourier_circleToUnit]

/-- In the physical coordinates the configuration basis uses the product of the
paper's normalized one-particle waves. -/
theorem configurationWave_eq_prod_planeWave (b : Box) (k : ModeAssignment b.particles)
    (X : Configuration b) :
    configurationWave b k X = ∏ i : Fin b.particles, planeWave b.side (k i) (X i) := by
  have hs (n : ℕ) : Real.sqrt (b.volume ^ n) = (Real.sqrt b.volume) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ b.volume, Real.sqrt_mul (pow_nonneg b.volume_pos.le n), ih, pow_succ]
  rw [configurationWave_apply, Fintype.prod_prod_type, hs]
  simp [planeWave, Finset.prod_mul_distrib, Box.volume]

def configurationFourierVector (b : Box) (k : ModeAssignment b.particles) : ConfigurationL2 b :=
  ContinuousMap.toLp 2 volume ℂ (configurationWave b k)

private theorem inner_pullUnit (b : Box)
    (f g : C(UnitAddTorus (Direction b), ℂ)) :
    ⟪ContinuousMap.toLp 2 volume ℂ (pullUnit b f), ContinuousMap.toLp 2 volume ℂ (pullUnit b g)⟫_ℂ =
      (b.volume ^ b.particles : ℝ) •
        ⟪ContinuousMap.toLp 2 (unitHaar b) ℂ f, ContinuousMap.toLp 2 (unitHaar b) ℂ g⟫_ℂ := by
  rw [ContinuousMap.inner_toLp, ContinuousMap.inner_toLp]
  let h (y : UnitAddTorus (Direction b)) := g y * conj (f y)
  have hcont : Continuous h := by
    unfold h
    fun_prop
  change (∫ x, h (unitCoordinates b x) ∂volume) =
    (b.volume ^ b.particles : ℝ) • ∫ y, h y ∂unitHaar b
  have hm : Measurable (unitCoordinates b : Configuration b → _) := (unitCoordinates b).continuous.measurable
  rw [← integral_map hm.aemeasurable hcont.aestronglyMeasurable,
    configuration_volume_map, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg b.volume_pos.le _)]

theorem orthonormal_configurationFourierVector (b : Box) :
    Orthonormal ℂ (configurationFourierVector b) := by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  change ⟪ContinuousMap.toLp 2 volume ℂ
      (waveScale b • pullUnit b (UnitAddTorus.mFourier (momentumCoordinates b k))),
    ContinuousMap.toLp 2 volume ℂ
      (waveScale b • pullUnit b (UnitAddTorus.mFourier (momentumCoordinates b l)))⟫_ℂ = _
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right, inner_pullUnit]
  have h := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Direction b))
    (momentumCoordinates b k) (momentumCoordinates b l)
  change ⟪ContinuousMap.toLp 2 (unitHaar b) ℂ (UnitAddTorus.mFourier (momentumCoordinates b k)),
    ContinuousMap.toLp 2 (unitHaar b) ℂ (UnitAddTorus.mFourier (momentumCoordinates b l))⟫_ℂ =
      (if momentumCoordinates b k = momentumCoordinates b l then 1 else 0) at h
  rw [h]
  simp only [(momentumCoordinates b).apply_eq_iff_eq]
  split_ifs
  · simpa only [Complex.real_smul, mul_one, mul_assoc] using waveScale_mul b
  · simp

theorem span_configurationWave_closure_eq_top (b : Box) :
    (Submodule.span ℂ (Set.range (configurationWave b))).topologicalClosure = ⊤ := by
  have hrange : Set.range (configurationWave b) =
      Set.range (normalizedPullUnit b ∘ UnitAddTorus.mFourier (d := Direction b)) := by
    ext f
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨momentumCoordinates b k, rfl⟩
    · rintro ⟨l, rfl⟩
      obtain ⟨k, rfl⟩ := (momentumCoordinates b).surjective l
      exact ⟨k, rfl⟩
  rw [hrange]
  simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp] using
    (normalizedPullUnit_surjective b).denseRange.topologicalClosure_map_submodule
      (UnitAddTorus.span_mFourier_closure_eq_top (d := Direction b))

private theorem span_configurationFourierVector_closure_eq_top (b : Box) :
    (Submodule.span ℂ (Set.range (configurationFourierVector b))).topologicalClosure = ⊤ := by
  change (Submodule.span ℂ (Set.range (fun k ↦ ContinuousMap.toLp 2 volume ℂ (configurationWave b k)))).topologicalClosure = ⊤
  have h := ContinuousMap.toLp_denseRange ℂ (volume : Measure (Configuration b)) ℂ
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
    Function.comp_def, configurationFourierVector] using
    h.topologicalClosure_map_submodule (span_configurationWave_closure_eq_top b)

/-- Fourier basis in the actual Lebesgue \(L^2\) space of configurations. -/
def configurationFourierBasis (b : Box) :
    HilbertBasis (ModeAssignment b.particles) ℂ (ConfigurationL2 b) :=
  HilbertBasis.mk (orthonormal_configurationFourierVector b)
    (span_configurationFourierVector_closure_eq_top b).ge

@[simp] theorem configurationFourierBasis_apply (b : Box) (k : ModeAssignment b.particles) :
    configurationFourierBasis b k = configurationFourierVector b k := by
  exact congrFun (HilbertBasis.coe_mk _ _) k

theorem configurationFourierBasis_ae_eq (b : Box) (k : ModeAssignment b.particles) :
    configurationFourierBasis b k =ᵐ[volume] configurationWave b k := by
  rw [configurationFourierBasis_apply]
  exact ContinuousMap.coeFn_toLp volume (configurationWave b k)

end
end BoseEinstein
