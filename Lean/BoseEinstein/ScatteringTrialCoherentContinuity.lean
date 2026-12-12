import BoseEinstein.ScatteringTrialGaussianOrbital
import BoseEinstein.CoherentPoissonPositionFock
import BoseEinstein.LocalWeylGaussianAverage

/-!
# Continuity of the coherent torus position law
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology InnerProductSpace ComplexConjugate
open private memLp_torusCoherentSector from BoseEinstein.CoherentPoissonPositionFock

noncomputable section

private abbrev TorusFock (L : SideLength) := lp (fun n ↦ BosonicL2 ⟨n, L⟩) 2

private theorem torusOrbital_sq_integrable (L : SideLength) (u : ScatteringTorusOrbital L) :
    Integrable (fun x ↦ ‖u x‖ ^ 2) (volume : Measure (Torus L)) :=
  (Lp.memLp u).integrable_norm_pow (by decide)

private def torusOrbitalCoherent (L : SideLength) (u : ScatteringTorusOrbital L) : TorusFock L :=
  torusCoherentFockVector (Lp.stronglyMeasurable u).measurable (torusOrbital_sq_integrable L u)

private def torusOrbitalExponential (L : SideLength) (u : ScatteringTorusOrbital L) : TorusFock L :=
  (Real.exp (‖u‖ ^ 2 / 2) : ℂ) • torusOrbitalCoherent L u

private theorem coherentIntensity_orbital_mass (L : SideLength) (u : ScatteringTorusOrbital L) :
    (coherentIntensity volume u).real univ = ‖u‖ ^ 2 := by
  rw [coherentIntensity_measureReal _ _ (torusOrbital_sq_integrable L u) MeasurableSet.univ,
    Measure.restrict_univ, integral_lp_norm_sq]

private theorem torusOrbitalExponential_sector_ae (L : SideLength) (u : ScatteringTorusOrbital L) (n : ℕ) :
    (torusOrbitalExponential L u n).val =ᵐ[volume]
      fun X ↦ (∏ i, u (X i)) / (Real.sqrt (n.factorial : ℝ) : ℂ) := by
  let a : ℂ := Real.exp (‖u‖ ^ 2 / 2)
  let f := (torusOrbitalCoherent L u n).val
  have hf : f =ᵐ[volume] coherentSectorAmplitude volume u n :=
    (memLp_torusCoherentSector (Lp.stronglyMeasurable u).measurable
      (torusOrbital_sq_integrable L u) n).coeFn_toLp
  change a • f =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul a f, hf] with X hX hF
  rw [hX, Pi.smul_apply, hF, coherentSectorAmplitude, coherentIntensity_orbital_mass]
  have ha : a * (↑(Real.exp (-(‖u‖ ^ 2) / 2) / Real.sqrt (n.factorial : ℝ)) : ℂ) =
      (↑(Real.sqrt (n.factorial : ℝ)) : ℂ)⁻¹ := by
    dsimp only [a]
    rw [← Complex.ofReal_mul, ← mul_div_assoc, ← Real.exp_add, show ‖u‖ ^ 2 / 2 + -(‖u‖ ^ 2) / 2 = 0 by ring,
      Real.exp_zero, one_div, Complex.ofReal_inv]
  rw [smul_eq_mul, ← mul_assoc, ha, div_eq_mul_inv, mul_comm]

private theorem inner_torusOrbitalExponential_sector (L : SideLength) (u v : ScatteringTorusOrbital L) (n : ℕ) :
    ⟪torusOrbitalExponential L u n, torusOrbitalExponential L v n⟫_ℂ =
      ⟪u, v⟫_ℂ ^ n / n.factorial := by
  let d : ℂ := Real.sqrt (n.factorial : ℝ)
  let G (X : Configuration ⟨n, L⟩) := ∏ i, ⟪u (X i), v (X i)⟫_ℂ
  change ⟪(torusOrbitalExponential L u n).val, (torusOrbitalExponential L v n).val⟫_ℂ = _
  rw [L2.inner_def]
  have h : (fun X ↦ ⟪(torusOrbitalExponential L u n).val X, (torusOrbitalExponential L v n).val X⟫_ℂ)
      =ᵐ[volume] (fun X ↦ G X / (n.factorial : ℂ)) := by
    filter_upwards [torusOrbitalExponential_sector_ae L u n, torusOrbitalExponential_sector_ae L v n]
      with X hU hV
    rw [hU, hV, RCLike.inner_apply]
    change ((∏ i, v (X i)) / d) * conj ((∏ i, u (X i)) / d) = _
    have hd : conj d = d := Complex.conj_ofReal _
    have hSq : d * d = (n.factorial : ℂ) := by
      rw [← sq]
      change (↑(Real.sqrt (n.factorial : ℝ)) : ℂ) ^ 2 = _
      exact_mod_cast Real.sq_sqrt (show 0 ≤ (n.factorial : ℝ) by positivity)
    rw [map_div₀, hd, div_mul_div_comm, hSq, map_prod, ← Finset.prod_mul_distrib]
    rfl
  rw [integral_congr_ae h, integral_div]
  congr 1
  rw [volume_pi]
  change (∫ X : Fin n → Torus L, ∏ i, ⟪u (X i), v (X i)⟫_ℂ
    ∂Measure.pi fun _ : Fin n ↦ volume) = _
  rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin n) x ↦ ⟪u x, v x⟫_ℂ)
    (μ := fun _ : Fin n ↦ volume)]
  simp only [← L2.inner_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem inner_torusOrbitalExponential (L : SideLength) (u v : ScatteringTorusOrbital L) :
    ⟪torusOrbitalExponential L u, torusOrbitalExponential L v⟫_ℂ = Complex.exp ⟪u, v⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  simp_rw [inner_torusOrbitalExponential_sector L]
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp ⟪u, v⟫_ℂ).tsum_eq

set_option maxHeartbeats 1000000 in
private theorem continuous_torusOrbitalCoherent (L : SideLength) : Continuous (torusOrbitalCoherent L) := by
  have h := continuous_weylExponential (torusOrbitalExponential L) (inner_torusOrbitalExponential L)
  have he (u : ScatteringTorusOrbital L) :
      (Real.exp (-(‖u‖ ^ 2 / 2)) : ℂ) • torusOrbitalExponential L u = torusOrbitalCoherent L u := by
    rw [torusOrbitalExponential, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, Complex.ofReal_one, one_smul]
  have hc : Continuous (fun u : ScatteringTorusOrbital L ↦ (Real.exp (-(‖u‖ ^ 2 / 2)) : ℂ)) := by fun_prop
  exact (hc.smul h).congr he


private def restrictCoherentConfiguration (L : SideLength) {S : Set (CoherentPositionConfiguration (Torus L))}
    (hS : MeasurableSet S) (n : ℕ) : ConfigurationL2 ⟨n, L⟩ →+ ConfigurationL2 ⟨n, L⟩ where
  toFun f := (MemLp.indicator ((measurable_coherentPosition_mk n) hS) (Lp.memLp f)).toLp
    ((Sigma.mk n ⁻¹' S).indicator f)
  map_zero' := by
    apply Lp.ext
    filter_upwards [(MemLp.indicator ((measurable_coherentPosition_mk n) hS)
      (Lp.memLp (0 : ConfigurationL2 ⟨n, L⟩))).coeFn_toLp, Lp.coeFn_zero ℂ 2
        (volume : Measure (Configuration ⟨n, L⟩))] with x hx hz
    change _ = (0 : ConfigurationL2 ⟨n, L⟩) x
    rw [hx, hz]
    by_cases h : Sigma.mk n x ∈ S <;> simp [h]
  map_add' f g := by
    apply Lp.ext
    let hs := (measurable_coherentPosition_mk n) hS
    filter_upwards [(MemLp.indicator hs (Lp.memLp (f + g))).coeFn_toLp,
      (MemLp.indicator hs (Lp.memLp f)).coeFn_toLp, (MemLp.indicator hs (Lp.memLp g)).coeFn_toLp,
      Lp.coeFn_add f g, Lp.coeFn_add ((MemLp.indicator hs (Lp.memLp f)).toLp ((Sigma.mk n ⁻¹' S).indicator f))
        ((MemLp.indicator hs (Lp.memLp g)).toLp ((Sigma.mk n ⁻¹' S).indicator g))]
      with x hfg hf hg ha hb
    rw [hfg, hb, Pi.add_apply, hf, hg]
    by_cases h : Sigma.mk n x ∈ S
    · simpa only [Set.indicator_of_mem (show x ∈ Sigma.mk n ⁻¹' S from h), Pi.add_apply] using ha
    · simp [h]

private theorem restrictCoherentConfiguration_ae (L : SideLength) {S : Set (CoherentPositionConfiguration (Torus L))}
    (hS : MeasurableSet S) (n : ℕ) (f : ConfigurationL2 ⟨n, L⟩) :
    restrictCoherentConfiguration L hS n f =ᵐ[volume] (Sigma.mk n ⁻¹' S).indicator f :=
  (MemLp.indicator ((measurable_coherentPosition_mk n) hS) (Lp.memLp f)).coeFn_toLp

private theorem norm_restrictCoherentConfiguration_le (L : SideLength) {S : Set (CoherentPositionConfiguration (Torus L))}
    (hS : MeasurableSet S) (n : ℕ) (f : ConfigurationL2 ⟨n, L⟩) :
    ‖restrictCoherentConfiguration L hS n f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_lt_top f).ne
  apply eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
  filter_upwards [restrictCoherentConfiguration_ae L hS n f] with x hx
  rw [hx]
  exact norm_indicator_le_norm_self _ _

private def restrictTorusFock (L : SideLength) {S : Set (CoherentPositionConfiguration (Torus L))}
    (hS : MeasurableSet S) : TorusFock L →+ lp (fun n ↦ ConfigurationL2 ⟨n, L⟩) 2 where
  toFun f := ⟨fun n ↦ restrictCoherentConfiguration L hS n (f n).val, by
    have hf := (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by simp)).mp f.property
    refine memℓp_gen (hf.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun n ↦ ?_))
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_restrictCoherentConfiguration_le L hS n (f n).val) 2⟩
  map_zero' := by apply lp.ext; funext n; exact (restrictCoherentConfiguration L hS n).map_zero
  map_add' f g := by apply lp.ext; funext n; exact (restrictCoherentConfiguration L hS n).map_add (f n).val (g n).val

private theorem norm_restrictTorusFock_le (L : SideLength) {S : Set (CoherentPositionConfiguration (Torus L))}
    (hS : MeasurableSet S) (f : TorusFock L) :
    ‖restrictTorusFock L hS f‖ ≤ ‖f‖ := by
  have ht (p : lp (fun n ↦ ConfigurationL2 ⟨n, L⟩) 2) :
      ‖p‖ ^ 2 = ∑' n, ‖p n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) p
  have hs : ‖f‖ ^ 2 = ∑' n, ‖f n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) f
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [ht, hs]
  apply Summable.tsum_le_tsum
  · exact fun n ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_restrictCoherentConfiguration_le L hS n (f n).val) 2
  · simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by simp)).mp (restrictTorusFock L hS f).property
  · simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by simp)).mp f.property

private theorem continuous_restrictTorusFock (L : SideLength)
    {S : Set (CoherentPositionConfiguration (Torus L))} (hS : MeasurableSet S) :
    Continuous (restrictTorusFock L hS) :=
  (AddMonoidHomClass.lipschitz_of_bound (restrictTorusFock L hS) 1
    (fun f ↦ by simpa only [one_mul] using norm_restrictTorusFock_le L hS f)).continuous

private theorem coherentPoissonPosition_apply_eq_norm_sq (L : SideLength) (u : ScatteringTorusOrbital L)
    {S : Set (CoherentPositionConfiguration (Torus L))} (hS : MeasurableSet S) :
    coherentPoissonPosition (coherentIntensity volume u) S =
      ENNReal.ofReal (‖restrictTorusFock L hS (torusOrbitalCoherent L u)‖ ^ 2) := by
  let f := torusOrbitalCoherent L u
  let T := restrictTorusFock L hS f
  have hSectors := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) T
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hSectors
  have hSum := (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by simp)).mp T.property
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hSum
  rw [← coherentPosition_born_eq _ (Lp.stronglyMeasurable u).measurable
    (torusOrbital_sq_integrable L u), Measure.sum_apply _ hS]
  change _ = ENNReal.ofReal (‖T‖ ^ 2)
  rw [hSectors, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hSum]
  apply tsum_congr
  intro n
  let s := (@Sigma.mk ℕ (fun j ↦ Fin j → Torus L) n) ⁻¹' S
  have hs : MeasurableSet s := (measurable_coherentPosition_mk n) hS
  rw [Measure.map_apply (measurable_coherentPosition_mk n) hS, coherentSectorPosition,
    withDensity_apply _ hs, ← volume_pi, ← lintegral_sq_enorm_Lp_eq, ← lintegral_indicator hs]
  have hf : (f n).val =ᵐ[volume] coherentSectorAmplitude volume u n :=
    (memLp_torusCoherentSector (Lp.stronglyMeasurable u).measurable
      (torusOrbital_sq_integrable L u) n).coeFn_toLp
  apply lintegral_congr_ae
  filter_upwards [hf, restrictCoherentConfiguration_ae L hS n (f n).val] with x hfx htx
  rw [show T n x = _ from htx]
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hfx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, enorm_zero, zero_pow (by decide)]

/-- The coherent Poisson position probabilities of every measurable
event are continuous in the physical orbital's square-integrable norm. -/
theorem continuous_coherentPoissonPosition_orbital_apply (L : SideLength)
    {S : Set (CoherentPositionConfiguration (Torus L))} (hS : MeasurableSet S) :
    Continuous (fun u : ScatteringTorusOrbital L ↦ coherentPoissonPosition (coherentIntensity volume u) S) := by
  have h := (continuous_restrictTorusFock L hS).comp (continuous_torusOrbitalCoherent L)
  exact (ENNReal.continuous_ofReal.comp (h.norm.pow 2)).congr
    (fun u ↦ (coherentPoissonPosition_apply_eq_norm_sq L u hS).symm)

end
end BoseEinstein

