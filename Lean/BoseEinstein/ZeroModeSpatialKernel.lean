import BoseEinstein.OpenCyclePosition
import BoseEinstein.NormalMomentum

/-!
# Zero-mode occupation and the spatial kernel

The plane wave at momentum zero is constant. Its mean occupation is
the integral of the canonical open-path kernel over both endpoints,
divided by the volume.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ComplexConjugate ENNReal

noncomputable section

theorem measurable_openRootPair_endpointData (b : Box) (v : Interaction) (t : ℝ)
    (root : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) :
    Measurable (fun p : (Configuration b × BathConfiguration b root) × (Torus b.side × Torus b.side) ↦
      openRootPair b v t root σ p.1.1 p.1.2 p.2.1 p.2.2) := by
  let E := (splitRootConfiguration b root).symm
  let P := (Configuration b × BathConfiguration b root) × (Torus b.side × Torus b.side)
  have hX : Measurable (fun p : P ↦ p.1.1) := measurable_fst.fst
  have hY : Measurable (fun p : P ↦ p.1.2) := measurable_fst.snd
  have hx : Measurable (fun p : P ↦ p.2.1) := measurable_snd.fst
  have hy : Measurable (fun p : P ↦ p.2.2) := measurable_snd.snd
  have hK := measurable_interactionKernel b v t
  exact (hK.comp (hX.prodMk (E.measurable.comp (hx.prodMk hY)))).mul
    (hK.comp (hX.prodMk ((relabelConfiguration b σ).measurable.comp (E.measurable.comp (hy.prodMk hY)))))

private theorem planeWave_zero_mul_conj (b : Box) (x y : Torus b.side) :
    planeWave b.side 0 x * conj (planeWave b.side 0 y) = ((b.volume⁻¹ : ℝ) : ℂ) := by
  rw [planeWave_zero, planeWave_zero, ← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  rw [← pow_two, inv_pow, Real.sq_sqrt (pow_nonneg b.side.property.le _)]
  rfl

private theorem exists_positive_integral_triple {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (ν : Measure α) (μ : Measure β)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (c : ℝ) {F : α × (β × β) → ℝ}
    (hF : Measurable F) (hF₀ : ∀ p, 0 ≤ F p) {C : ℝ} (hFbd : ∀ p, ‖F p‖ ≤ C) :
    ∃ m : ℝ, 0 ≤ m ∧
      (∫ Y, ∫ x, ∫ y, ((c * F (Y, x, y) : ℝ) : ℂ) ∂μ ∂μ ∂ν) = ((c * m : ℝ) : ℂ) ∧
      ENNReal.ofReal m = ∫⁻ Y, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (F (Y, x, y)) ∂μ ∂μ ∂ν := by
  have hInt : Integrable F (ν.prod (μ.prod μ)) :=
    (integrable_const C).mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall hFbd)
  have hMeasSlice (Y : α) : Measurable (fun p ↦ F (Y, p)) :=
    hF.comp measurable_prodMk_left
  have hIntSlice (Y : α) : Integrable (fun p ↦ F (Y, p)) (μ.prod μ) :=
    (integrable_const C).mono' (hMeasSlice Y).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ hFbd (Y, p))
  let M := ∫ p, F p ∂ν.prod (μ.prod μ)
  have hM : (∫ Y, ∫ x, ∫ y, F (Y, x, y) ∂μ ∂μ ∂ν) = M := by
    unfold M
    rw [integral_prod F hInt]
    apply integral_congr_ae
    filter_upwards with Y
    exact (integral_prod _ (hIntSlice Y)).symm
  refine ⟨M, integral_nonneg hF₀, ?_, ?_⟩
  · simp_rw [integral_complex_ofReal, integral_const_mul, hM]
  · unfold M
    rw [ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall hF₀),
      lintegral_prod _ hF.ennreal_ofReal.aemeasurable]
    apply lintegral_congr
    intro Y
    exact lintegral_prod _ (hMeasSlice Y).ennreal_ofReal.aemeasurable

private theorem openRootPair_norm_bounded (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, ∀ (root : Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
      (X : Configuration b) (Y : BathConfiguration b root) (x y : Torus b.side),
      ‖openRootPair b v t root σ X Y x y‖ ≤ C := by
  obtain ⟨C, hC, hK⟩ := interactionKernel_bounded b v ht
  refine ⟨C * C, ?_⟩
  intro root σ X Y x y
  let e := (splitRootConfiguration b root).symm
  let p : LabelledEndpoints b := (X, e (x, Y))
  let q : LabelledEndpoints b := (X, relabelConfiguration b σ (e (y, Y)))
  change ‖interactionKernel b v t p * interactionKernel b v t q‖ ≤ C * C
  rw [norm_mul, Real.norm_of_nonneg (interactionKernel_nonneg b v t p),
    Real.norm_of_nonneg (interactionKernel_nonneg b v t q)]
  exact mul_le_mul (hK p) (hK q) (interactionKernel_nonneg b v t q) hC

set_option maxHeartbeats 450000 in
private theorem exists_zeroOpenRootModeTerm (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 < t) (root : Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (X : Configuration b) :
    ∃ m : ℝ, 0 ≤ m ∧ openRootModeTerm b v t root σ 0 X = ((b.volume⁻¹ * m : ℝ) : ℂ) ∧
      ENNReal.ofReal m = openRootMassAt b v t root σ X := by
  let μ := (volume : Measure (Torus b.side))
  let ν := (volume : Measure (BathConfiguration b root))
  let P := BathConfiguration b root × (Torus b.side × Torus b.side)
  let E (p : (Configuration b × BathConfiguration b root) × (Torus b.side × Torus b.side)) :=
    openRootPair b v t root σ p.1.1 p.1.2 p.2.1 p.2.2
  let route (p : P) := ((X, p.1), p.2)
  let F := E ∘ route
  have hRoute : Measurable route :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hE : Measurable E := measurable_openRootPair_endpointData b v t root σ
  have hF := hE.comp hRoute
  have hF₀ (p : P) : 0 ≤ F p := openRootPair_nonneg b v t root σ X p.1 p.2.1 p.2.2
  obtain ⟨C, hK⟩ := openRootPair_norm_bounded b v ht
  have hFbd (p : P) : ‖F p‖ ≤ C := hK root σ X p.1 p.2.1 p.2.2
  have hPhase (Y : BathConfiguration b root) (x y : Torus b.side) :
      planeWave b.side 0 x * conj (planeWave b.side 0 y) * (openRootPair b v t root σ X Y x y : ℂ) =
        ((b.volume⁻¹ * F (Y, x, y) : ℝ) : ℂ) := by
    rw [planeWave_zero_mul_conj, Complex.ofReal_mul]
    rfl
  obtain ⟨m, hm, hTerm, hMass⟩ := exists_positive_integral_triple ν μ b.volume⁻¹ (F := F) hF hF₀ hFbd
  refine ⟨m, hm, ?_, hMass⟩
  unfold openRootModeTerm
  simp_rw [hPhase]
  exact hTerm

private theorem ofReal_re_openCycleModeIntegrand_zero_eq (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 < t) (X : Configuration b) :
    ENNReal.ofReal ((openCycleModeIntegrand b v t 0 X).re) =
      (b.particles.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal b.volume⁻¹ *
        ∑ root : Fin b.particles, ∑ σ : Equiv.Perm (Fin b.particles), openRootMassAt b v t root σ X := by
  classical
  choose m hm hTerm hMass using fun (root : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) ↦
    exists_zeroOpenRootModeTerm b v ht root σ X
  have hfac : (b.particles.factorial : ℂ)⁻¹ =
      (((b.particles.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
  have hfac₀ : 0 < (b.particles.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold openCycleModeIntegrand
  rw [hfac]
  simp_rw [hTerm, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re, ← Finset.mul_sum,
    ENNReal.ofReal_mul (inv_nonneg.mpr hfac₀.le), ENNReal.ofReal_mul (inv_nonneg.mpr b.volume_pos.le),
    ENNReal.ofReal_inv_of_pos hfac₀, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun σ _ ↦ hm i σ),
    ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hm _ σ), hMass, mul_assoc]

/-- The integrated zero-mode trace retains the full positive open-path mass. -/
theorem canonicalZeroModeCount_mul_partition_eq_openRootMass
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    (root : Fin b.particles) :
    ENNReal.ofReal (interactionPartitionFunction b v T) *
      (∫⁻ n, ENNReal.ofReal (n.counts 0 : ℝ) ∂
        (canonicalOccupationLaw v b T : Measure (Occupation b.particles))) =
      (b.particles.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal b.volume⁻¹ *
        ∑ i : Fin b.particles, ∑ σ : Equiv.Perm (Fin b.particles), openRootMass b v (T.val⁻¹ / 2) i σ := by
  let t := T.val⁻¹ / 2
  let w := (b.particles.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal b.volume⁻¹
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  have hfac : (b.particles.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos b.particles).ne'
  have hw : w ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hfac) ENNReal.ofReal_ne_top
  rw [canonicalModeMean_mul_partition_eq_openCycle b v T hZ root 0]
  calc
    _ = ∫⁻ X : Configuration b, w * ∑ i : Fin b.particles, ∑ σ : Equiv.Perm (Fin b.particles),
        openRootMassAt b v t i σ X := lintegral_congr (ofReal_re_openCycleModeIntegrand_zero_eq b v ht)
    _ = _ := by
      rw [lintegral_const_mul' _ _ hw, lintegral_finsetSum _ (fun i _ ↦
        Finset.measurable_fun_sum _ fun σ _ ↦ measurable_openRootMassAt b v t i σ)]
      simp_rw [lintegral_finsetSum _ (fun σ _ ↦ measurable_openRootMassAt b v t _ σ), openRootMass, t]
      rfl

private theorem measurable_lintegral_first_pair {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {F : (α × β) × γ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun p : γ ↦ ∫⁻ x, ∫⁻ y, F ((x, y), p) ∂ν ∂μ) := by
  have hRoute : Measurable (fun p : β × (α × γ) ↦ ((p.2.1, p.1), p.2.2)) :=
    (measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd
  have hIntegrate : Measurable (fun p : α × γ ↦ ∫⁻ y, F ((p.1, y), p.2) ∂ν) :=
    (hF.comp hRoute).lintegral_prod_left'
  exact hIntegrate.lintegral_prod_left'

theorem measurable_openRootDensity (b : Box) (v : Interaction) (t : ℝ)
    (root : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) :
     Measurable (fun p : Torus b.side × Torus b.side ↦ openRootDensity b v t root σ p.1 p.2) :=
  measurable_lintegral_first_pair (volume : Measure (Configuration b))
    (volume : Measure (BathConfiguration b root))
    (measurable_openRootPair_endpointData b v t root σ).ennreal_ofReal

private theorem lintegral_openRootDensity_eq_openRootMass (b : Box) (v : Interaction) (t : ℝ)
    (root : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) :
    (∫⁻ x : Torus b.side, ∫⁻ y : Torus b.side, openRootDensity b v t root σ x y) =
      openRootMass b v t root σ := by
  let μ := (volume : Measure (Torus b.side))
  let ν := (volume : Measure (Configuration b)).prod (volume : Measure (BathConfiguration b root))
  let F (p : (Configuration b × BathConfiguration b root) × (Torus b.side × Torus b.side)) :=
    ENNReal.ofReal (openRootPair b v t root σ p.1.1 p.1.2 p.2.1 p.2.2)
  have hF : Measurable F := (measurable_openRootPair_endpointData b v t root σ).ennreal_ofReal
  calc
    _ = ∫⁻ p, openRootDensity b v t root σ p.1 p.2 ∂μ.prod μ :=
      (lintegral_prod _ (measurable_openRootDensity b v t root σ).aemeasurable).symm
    _ = ∫⁻ p, ∫⁻ q, F (q, p) ∂ν ∂μ.prod μ := by
      apply lintegral_congr
      intro p
      exact (lintegral_prod _ (hF.comp measurable_prodMk_right).aemeasurable).symm
    _ = ∫⁻ p, F p ∂ν.prod (μ.prod μ) := (lintegral_prod_symm' F hF).symm
    _ = ∫⁻ q, ∫⁻ p, F (q, p) ∂μ.prod μ ∂ν := lintegral_prod F hF.aemeasurable
    _ = _ := by
      unfold openRootMass openRootMassAt
      rw [lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]
      apply lintegral_congr
      intro X
      apply lintegral_congr
      intro Y
      exact lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable

set_option maxHeartbeats 600000 in
/-- Integrating the canonical spatial kernel and dividing by the volume
gives the canonical mean occupation of momentum zero. -/
theorem canonicalZeroModeCount_eq_lintegral_openCycleKernel
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    (root : Fin b.particles) :
    ENNReal.ofReal (modeMeanCount (canonicalOccupationLaw v) b T 0) =
      ENNReal.ofReal b.volume⁻¹ *
        (∫⁻ x : Torus b.side, ∫⁻ y : Torus b.side, canonicalOpenCycleKernel b v T x y) := by
  let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
  let W := (b.particles.factorial : ℝ≥0∞)⁻¹
  let V := ENNReal.ofReal b.volume⁻¹
  let t := T.val⁻¹ / 2
  let μ := (canonicalOccupationLaw v b T : Measure (Occupation b.particles))
  have hInt : Integrable (fun n ↦ (n.counts 0 : ℝ)) μ :=
    (integrable_const (b.particles : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun n ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast count_le_particles n 0)
  have hMeas := measurable_openRootDensity b v t
  have hI : (∫⁻ x : Torus b.side, ∫⁻ y : Torus b.side, canonicalOpenCycleKernel b v T x y) =
      (Z⁻¹ * W) * ∑ i : Fin b.particles, ∑ σ : Equiv.Perm (Fin b.particles), openRootMass b v t i σ := by
    simp only [canonicalOpenCycleKernel]
    rw [← lintegral_prod _ ((Finset.measurable_fun_sum _ (fun i _ ↦
      Finset.measurable_fun_sum _ (fun σ _ ↦ hMeas i σ))).const_mul _).aemeasurable]
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun i _ ↦
      Finset.measurable_fun_sum _ (fun σ _ ↦ hMeas i σ))), lintegral_finsetSum _
        (fun i _ ↦ Finset.measurable_fun_sum _ (fun σ _ ↦ hMeas i σ))]
    simp_rw [lintegral_finsetSum _ (fun σ _ ↦ hMeas _ σ), lintegral_prod _ (hMeas _ _).aemeasurable,
      lintegral_openRootDensity_eq_openRootMass]
    rfl
  have hMass := canonicalZeroModeCount_mul_partition_eq_openRootMass b v T hZ root
  change Z * (∫⁻ n, ENNReal.ofReal (n.counts 0 : ℝ) ∂μ) =
    W * V * ∑ i : Fin b.particles, ∑ σ : Equiv.Perm (Fin b.particles), openRootMass b v t i σ at hMass
  have hZ₀ : Z ≠ 0 := (ENNReal.ofReal_pos.mpr hZ).ne'
  unfold modeMeanCount
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _), hI]
  calc
    _ = Z⁻¹ * (Z * ∫⁻ n, ENNReal.ofReal (n.counts 0 : ℝ) ∂μ) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hZ₀ ENNReal.ofReal_ne_top, one_mul]
    _ = _ := by rw [hMass]; ac_rfl

end
end BoseEinstein
