import BoseEinstein.PeriodicSelectedHusimiSlices
import BoseEinstein.LocalWeylCharacteristicState

/-!
# The actual periodic selected Husimi Fourier transform
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

noncomputable section

open private selectedModeCounts_val_injective from BoseEinstein.CanonicalSelectedHusimi
open private integrable_finiteHusimiAmplitude_norm_sq from BoseEinstein.FiniteModeHusimiEntropy

/-- The Fourier test in the coherent measurement convention. -/
def selectedHusimiPhase {J : Type*} [Fintype J] (α : EuclideanSpace ℂ J) (z : J → ℂ) : ℂ :=
  Complex.exp (⟪WithLp.toLp 2 z, α⟫_ℂ - ⟪α, WithLp.toLp 2 z⟫_ℂ)

theorem continuous_selectedHusimiPhase {J : Type*} [Fintype J] (α : EuclideanSpace ℂ J) :
    Continuous (selectedHusimiPhase α) := by
  unfold selectedHusimiPhase
  fun_prop

theorem norm_selectedHusimiPhase {J : Type*} [Fintype J] (α : EuclideanSpace ℂ J) (z : J → ℂ) :
    ‖selectedHusimiPhase α z‖ = 1 := by
  rw [selectedHusimiPhase, Complex.norm_exp, Complex.sub_re]
  have h : (⟪WithLp.toLp 2 z, α⟫_ℂ).re = (⟪α, WithLp.toLp 2 z⟫_ℂ).re := by
    rw [← inner_conj_symm α (WithLp.toLp 2 z), Complex.conj_re]
  rw [h, sub_self, Real.exp_zero]

theorem selectedHusimiPhase_eq {J : Type*} [Fintype J] (α : EuclideanSpace ℂ J) (z : J → ℂ) :
    selectedHusimiPhase α z =
      Complex.exp (∑ j, 2 * ((conj (z j) * α j).im : ℂ) * Complex.I) := by
  rw [selectedHusimiPhase]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  have h (x : ℂ) : x - conj x = 2 * (x.im : ℂ) * Complex.I := by
    apply Complex.ext
    · simp
    · simp
      ring
  simpa only [map_mul, starRingEnd_self_apply, mul_comm] using h (conj (z j) * α j)

private abbrev selectedOccupationCoe (b : Box) (S : Finset Mode) (d : SelectedModeCounts b.particles S) (j : S) : ℕ :=
  d j

private def selectedHusimiOrbitalRow (b : Box) (S : Finset Mode) (ψ : BosonicL2 b) (e : ExteriorModeOccupation S)
    (z : S → ℂ) : ℂ :=
  finiteHusimiAmplitude (selectedOccupationCoe b S)
    (fun d ↦ periodicSelectedWaveSlice b S ψ e (selectedOccupationCoe b S d)) z

private theorem finiteHusimiCoefficient_eq_selectedExponential (L : SideLength) (S : Finset Mode)
    (n : S → ℕ) (z : S → ℂ) :
    finiteHusimiCoefficient n z =
      ((∏ j, Real.sqrt (Real.exp (-‖z j‖ ^ 2) / Real.pi) : ℝ) : ℂ) *
        selectedModeExponential L S (WithLp.toLp 2 z) n := by
  rw [selectedModeExponential_apply, finiteHusimiCoefficient]
  simp only [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ ↦ by
    rw [husimiNumberCoefficient, oneModeExponentialCoefficient, mul_div_assoc])

private theorem selectedHusimiOrbitalRow_eq (b : Box) (S : Finset Mode) (ψ : BosonicL2 b)
    (e : ExteriorModeOccupation S) (z : S → ℂ) :
    selectedHusimiOrbitalRow b S ψ e z =
      ((∏ j, Real.sqrt (Real.exp (-‖z j‖ ^ 2) / Real.pi) : ℝ) : ℂ) *
        ⟪selectedModeExponential b.side S (WithLp.toLp 2 z), periodicSelectedWaveSlice b S ψ e⟫_ℂ := by
  let u := selectedModeExponential b.side S (WithLp.toLp 2 z)
  let v := periodicSelectedWaveSlice b S ψ e
  let G : ℂ := ((∏ j, Real.sqrt (Real.exp (-‖z j‖ ^ 2) / Real.pi) : ℝ) : ℂ)
  have hSupp : Function.support (fun n : S → ℕ ↦ ⟪u n, v n⟫_ℂ) ⊆ range (selectedOccupationCoe b S) := by
    intro n hn
    apply periodicSelectedWaveSlice_support b S ψ e
    exact fun hv ↦ hn (by change ⟪u n, v n⟫_ℂ = 0; rw [show v n = 0 from hv, inner_zero_right])
  change selectedHusimiOrbitalRow b S ψ e z = G * ⟪u, v⟫_ℂ
  rw [lp.inner_eq_tsum, ← (selectedModeCounts_val_injective (N := b.particles) (S := S)).tsum_eq hSupp, tsum_fintype]
  simp only [selectedHusimiOrbitalRow, finiteHusimiAmplitude, Finset.mul_sum, RCLike.inner_apply']
  refine Finset.sum_congr rfl (fun d _ ↦ ?_)
  change conj (finiteHusimiCoefficient (selectedOccupationCoe b S d) z) * v (selectedOccupationCoe b S d) =
    G * (conj (u (selectedOccupationCoe b S d)) * v (selectedOccupationCoe b S d))
  rw [finiteHusimiCoefficient_eq_selectedExponential b.side, map_mul, Complex.conj_ofReal]
  exact mul_assoc _ _ _

private theorem selectedHusimiOrbitalRow_integral (b : Box) (S : Finset Mode) (ψ : BosonicL2 b)
    (e : ExteriorModeOccupation S) (α : EuclideanSpace ℂ S) :
    (∫ z, selectedHusimiPhase α z ∂volume.withDensity
      (fun z ↦ ENNReal.ofReal (‖selectedHusimiOrbitalRow b S ψ e z‖ ^ 2))) =
      Complex.exp (-⟪α, α⟫_ℂ / 2) *
        ⟪periodicSelectedWaveSlice b S ψ e, selectedModeWeyl b.side S α (periodicSelectedWaveSlice b S ψ e)⟫_ℂ := by
  let u := periodicSelectedWaveSlice b S ψ e
  have hMeas : Measurable (fun z ↦ ENNReal.ofReal (‖selectedHusimiOrbitalRow b S ψ e z‖ ^ 2)) :=
    ((continuous_finiteHusimiAmplitude _ _).norm.pow 2).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hMeas (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  have h :
      (∫ z, husimiFourierIntegrand (selectedModeExponential b.side S) α u u z) =
        Complex.exp (-⟪α, α⟫_ℂ / 2) * ⟪u, selectedModeWeyl b.side S α u⟫_ℂ :=
    integral_husimi_weyl (selectedModeExponential b.side S)
      (inner_selectedModeExponential b.side S) (selectedModeExponential_dense b.side S) α u u
  change _ = Complex.exp (-⟪α, α⟫_ℂ / 2) * ⟪u, selectedModeWeyl b.side S α u⟫_ℂ
  rw [← h]
  apply integral_congr_ae
  refine Eventually.of_forall (fun z ↦ ?_)
  let G (k : S) := Real.sqrt (Real.exp (-‖z k‖ ^ 2) / Real.pi)
  let w := ∏ k, G k
  have hw : 0 ≤ w := Finset.prod_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)
  have hwk (k : S) : (G k) ^ 2 = Real.exp (-‖z k‖ ^ 2) / Real.pi :=
    Real.sq_sqrt (div_nonneg (Real.exp_nonneg _) Real.pi_pos.le)
  have hwsq : ((w ^ 2 : ℝ) : ℂ) = ∏ k, Complex.exp (-(‖z k‖ ^ 2 : ℝ)) / Real.pi := by
    rw [show w ^ 2 = ∏ k, (G k) ^ 2 from (Finset.prod_pow _ _ _).symm]
    simp only [hwk, Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg]
  change (ENNReal.ofReal (‖selectedHusimiOrbitalRow b S ψ e z‖ ^ 2)).toReal • selectedHusimiPhase α z = _
  rw [ENNReal.toReal_ofReal (sq_nonneg _), selectedHusimiOrbitalRow_eq]
  change (‖(w : ℂ) * ⟪selectedModeExponential b.side S (WithLp.toLp 2 z), u⟫_ℂ‖ ^ 2 : ℝ) •
    selectedHusimiPhase α z = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hw, Complex.real_smul, Complex.ofReal_mul,
    hwsq, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, inner_conj_symm]
  simp only [husimiFourierIntegrand, selectedHusimiPhase]
  ring

/-- The physical periodic Weyl expectation in a fixed-number wave, using
its actual position-space displacement. -/
def periodicSectorWeylExpectation (b : Box) (ψ : BosonicL2 b)
    (f : CartesianCutOrbital (cartesianTerminalCube b.side.val)) : ℂ :=
  let v := (periodicOccupationBasis b.side).repr (lp.single 2 b.particles ψ)
  ⟪v, cartesianModalWeyl b.side f v⟫_ℂ

private theorem periodicSectorWeylExpectation_selected_slice (b : Box) (S : Finset Mode)
    (ψ : BosonicL2 b) (α : EuclideanSpace ℂ S) :
    periodicSectorWeylExpectation b ψ (selectedModeOrbital b.side S α) =
      ∑' e : ExteriorModeOccupation S,
        ⟪periodicSelectedWaveSlice b S ψ e, selectedModeWeyl b.side S α (periodicSelectedWaveSlice b S ψ e)⟫_ℂ := by
  let v := (periodicOccupationBasis b.side).repr (lp.single 2 b.particles ψ)
  let V := occupationAmplitudesReindex (selectedGrandOccupationEquiv S)
  let W := selectedModeWeyl b.side S α
  change ⟪v, cartesianModalWeyl b.side (selectedModeOrbital b.side S α) v⟫_ℂ = _
  rw [← V.inner_map_map, cartesianModalWeyl_selectedModeOrbital]
  have h := occupationReducedExpectation_eq_joint (V v) W.toContinuousLinearEquiv.toContinuousLinearMap
  rw [occupationReducedExpectation_apply, vectorExpectation_apply] at h
  exact h.symm

/-- The actual exterior-traced coherent measurement of a physical wave
has Fourier transform equal to its periodic Weyl expectation times the
Gaussian measurement correction. -/
theorem integral_selectedHusimiVectorDensity_eq_periodicWeyl (b : Box) (S : Finset Mode)
    (ψ : BosonicL2 b) (α : EuclideanSpace ℂ S) :
    (∫ z, selectedHusimiPhase α z ∂volume.withDensity (selectedHusimiVectorDensity b S ψ)) =
      Complex.exp (-⟪α, α⟫_ℂ / 2) *
        periodicSectorWeylExpectation b ψ (selectedModeOrbital b.side S α) := by
  let D := selectedHusimiVectorDensity b S ψ
  let P (e : ExteriorModeOccupation S) :=
    volume.withDensity (fun z ↦ ENNReal.ofReal (‖selectedHusimiOrbitalRow b S ψ e z‖ ^ 2))
  have hP : volume.withDensity D = Measure.sum P := by
    ext Q hQ
    rw [withDensity_apply _ hQ, Measure.sum_apply _ hQ]
    change (∫⁻ z in Q, selectedHusimiVectorDensity b S ψ z) = _
    simp_rw [selectedHusimiVectorDensity_tsum_exterior_split]
    change (∫⁻ z in Q, ∑' e : ExteriorModeOccupation S,
      ENNReal.ofReal (‖selectedHusimiOrbitalRow b S ψ e z‖ ^ 2)) = ∑' e, P e Q
    have hM (e : ExteriorModeOccupation S) : Measurable (fun z ↦ ENNReal.ofReal (‖selectedHusimiOrbitalRow b S ψ e z‖ ^ 2)) :=
      ((continuous_finiteHusimiAmplitude _ _).norm.pow 2).measurable.ennreal_ofReal
    rw [lintegral_tsum (fun e ↦ (hM e).aemeasurable)]
    exact tsum_congr (fun e ↦ (withDensity_apply _ hQ).symm)
  let : IsFiniteMeasure (volume.withDensity D) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ z, selectedHusimiVectorDensity b S ψ z) < ⊤
    rw [lintegral_selectedHusimiVectorDensity]
    exact ENNReal.ofReal_lt_top⟩
  have hInt : Integrable (selectedHusimiPhase α) (volume.withDensity D) :=
    Integrable.of_bound (continuous_selectedHusimiPhase α).aestronglyMeasurable 1
      (Eventually.of_forall (fun z ↦ (norm_selectedHusimiPhase α z).le))
  change (∫ z, selectedHusimiPhase α z ∂volume.withDensity D) = _
  rw [hP] at hInt ⊢
  rw [integral_sum_measure hInt, periodicSectorWeylExpectation_selected_slice, ← tsum_mul_left]
  exact tsum_congr (fun e ↦ selectedHusimiOrbitalRow_integral b S ψ e α)

variable {b : Box} {v : Interaction}

/-- The original periodic displacement averaged in the actual canonical
spectral state. The vector is the physical occupation representation of
each canonical eigenstate. -/
def SectorSpectralTrial.periodicWeylExpectation (s : SectorSpectralTrial b v)
    (f : CartesianCutOrbital (cartesianTerminalCube b.side.val)) : ℂ :=
  ∑' i, (s.weight i : ℂ) * periodicSectorWeylExpectation b (formEmbedding b v (s.state i)) f

/-- The exact canonical selected Husimi characteristic. The Gaussian
factor uses the complex Hilbert normalization of the actual Weyl
displacement and is one half of the squared probe norm. -/
theorem SectorSpectralTrial.integral_selectedHusimiPhase_eq_periodicWeyl
    (s : SectorSpectralTrial b v) (S : Finset Mode) (α : EuclideanSpace ℂ S) :
    (∫ z, selectedHusimiPhase α z ∂s.selectedHusimiMeasure S) =
      Complex.exp (-⟪α, α⟫_ℂ / 2) * s.periodicWeylExpectation (selectedModeOrbital b.side S α) := by
  let ψ (i : s.Index) := formEmbedding b v (s.state i)
  let M (i : Function.support s.weight) := ENNReal.ofReal (s.weight i) •
    volume.withDensity (selectedHusimiVectorDensity b S (ψ i))
  let : Countable (Function.support s.weight) := s.weight_sum.summable.countable_support.to_subtype
  have hM : s.selectedHusimiMeasure S = Measure.sum M := by
    ext Q hQ
    rw [SectorSpectralTrial.selectedHusimiMeasure, withDensity_apply _ hQ, Measure.sum_apply _ hQ]
    simp_rw [s.selectedHusimiDensity_eq_support]
    rw [lintegral_tsum (β := Function.support s.weight)
      (f := fun i z ↦ ENNReal.ofReal (s.weight i) * selectedHusimiVectorDensity b S (ψ i) z)
      (fun i ↦ (measurable_const.mul (measurable_selectedHusimiVectorDensity b S (ψ i))).aemeasurable)]
    refine tsum_congr (fun i ↦ ?_)
    rw [lintegral_const_mul'' _ (measurable_selectedHusimiVectorDensity b S (ψ i)).aemeasurable]
    simp only [M, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hQ]
  have hInt : Integrable (selectedHusimiPhase α) (s.selectedHusimiMeasure S) :=
    Integrable.of_bound (continuous_selectedHusimiPhase α).aestronglyMeasurable 1
      (Eventually.of_forall (fun z ↦ (norm_selectedHusimiPhase α z).le))
  rw [hM] at hInt ⊢
  rw [integral_sum_measure hInt, SectorSpectralTrial.periodicWeylExpectation, ← tsum_mul_left]
  let F (i : s.Index) := Complex.exp (-⟪α, α⟫_ℂ / 2) *
    ((s.weight i : ℂ) * periodicSectorWeylExpectation b (ψ i) (selectedModeOrbital b.side S α))
  have hSupp : Function.support F ⊆ range (fun i : Function.support s.weight ↦ i.1) := by
    intro i hi
    exact ⟨⟨i, fun h ↦ hi (by simp [F, h])⟩, rfl⟩
  change (∑' i : Function.support s.weight, ∫ z, selectedHusimiPhase α z ∂M i) = ∑' i, F i
  rw [← (Subtype.val_injective (p := fun i ↦ i ∈ Function.support s.weight)).tsum_eq hSupp]
  refine tsum_congr (fun i ↦ ?_)
  simp only [M, integral_smul_measure, ENNReal.toReal_ofReal (s.weight_nonneg _),
    integral_selectedHusimiVectorDensity_eq_periodicWeyl, Complex.real_smul, F]
  ring

end
end BoseEinstein
