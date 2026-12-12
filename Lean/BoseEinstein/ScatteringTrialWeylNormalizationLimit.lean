import BoseEinstein.ScatteringTrialWeylExactLimits

/-!
# Normalization in the exact-profile limit

The vacuum column gives a uniform positive lower bound on the filtered
trace. Passing to the cutoff in the mass and number traces uses the
same positive Weyl Born measure as the global energy limit.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

variable {L : SideLength} {β m D : ℝ}

private theorem scatteringTrialProfile_multiplier_zeroSector (f : ScatteringTrialProfile L) (ψ : BosonicL2 ⟨0, L⟩) :
    f.multiplier 0 ψ = ψ := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [f.multiplier_ae 0 ψ] with X hX
  have h : f.factor 0 X = 1 := by
    simp [ScatteringTrialProfile.factor, scatteringTrialFactor, scatteringTrialDeletedFactor, scatteringTrialPairs]
  rw [hX, h, Complex.ofReal_one, one_mul]

set_option maxHeartbeats 1000000 in
private theorem exists_pos_weylVacuumColumn (L : SideLength) (β m D : ℝ) :
    ∃ i : ℕ × ExcitedOccupation, 0 < ‖weylScatteringReferenceColumn L β m D 0 i‖ ^ 2 := by
  classical
  let P := displacedOccupationSectorProjection L 0
  let B := displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D))
  by_contra! hf
  have hZero (i : ℕ × ExcitedOccupation) : P (B i) = 0 := by
    have hi := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hf i) (sq_nonneg _)))
    change ((Real.sqrt (displacedThermalWeight L β m i) : ℂ) • P (B i)) = 0 at hi
    exact (smul_eq_zero.1 hi).resolve_left (by
      exact mod_cast (Real.sqrt_pos.2 (displacedThermalWeight_pos L β m i)).ne')
  have hDense : Dense (Submodule.span ℂ (Set.range B) : Set (OccupationAmplitudes (ℕ × ExcitedOccupation))) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact B.dense_span
  have hP : P = 0 := by
    apply ContinuousLinearMap.ext_on hDense
    rintro _ ⟨i, rfl⟩
    exact hZero i
  let a : Occupation 0 := ⟨0, Finsupp.sum_zero_index⟩
  let e := grandOccupationZeroModeEquiv ⟨0, a⟩
  let u : OccupationAmplitudes (ℕ × ExcitedOccupation) := lp.single 2 e (1 : ℂ)
  have h := congrArg (fun P ↦ (occupationBasis ⟨0, L⟩).repr (P u) a) hP
  change (occupationBasis ⟨0, L⟩).repr (displacedOccupationSectorProjection L 0 u) a =
    (occupationBasis ⟨0, L⟩).repr 0 a at h
  rw [displacedOccupationSectorProjection_apply, repr_displacedOccupationSectorWave, map_zero] at h
  change u e = _ at h
  simp [u] at h

set_option maxHeartbeats 900000 in
/-- A single weighted vacuum column controls the full normalization of
every physical Jastrow profile at the fixed thermodynamic parameters. -/
theorem exists_pos_le_weylScatteringSectorTrace (hβ : 0 < β) (hm : 0 < m) (D : ℝ) :
    ∃ c > (0 : ℝ), ∀ f : ScatteringTrialProfile L,
      c ≤ ∑' n, weylScatteringSectorTrace (β := β) (m := m) (D := D) f n := by
  obtain ⟨i, hi⟩ := exists_pos_weylVacuumColumn L β m D
  refine ⟨_, hi, fun f ↦ ?_⟩
  have h0 := scatteringTrial_summable_map_normSq (weylScatteringReferenceColumn L β m D 0)
    (weylScatteringReferenceColumn_summable L β m D hβ hm 0) (f.multiplier 0)
  have hTerm := le_hasSum h0.hasSum i (fun _ _ ↦ sq_nonneg _)
  rw [scatteringTrialProfile_multiplier_zeroSector f] at hTerm
  have hAll : Summable (weylScatteringSectorTrace (β := β) (m := m) (D := D) f) :=
    (weylScatteringSectorTrace_hasSum hβ hm f).summable
  exact hTerm.trans (le_hasSum hAll.hasSum 0 (fun n _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _))

set_option maxHeartbeats 950000 in
/-- The full normalization and particle-weighted normalization pass to
the pointwise exact Jastrow cutoff by dominated convergence. -/
theorem tendsto_weylScatteringSectorTrace_mul_tsum (hβ : 0 < β) (hm : 0 < m)
    (f : ℕ → ScatteringTrialProfile L) (G : (n : ℕ) → Configuration ⟨n, L⟩ → ℝ)
    (hLimit : ∀ n X, Tendsto (fun k ↦ (f k).factor n X) atTop (𝓝 (G n X)))
    (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n)
    (hFin : (∫⁻ x : CoherentPositionConfiguration (Torus L), ENNReal.ofReal (q x.1)
      ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤) :
    Tendsto (fun k ↦ ∑' n, weylScatteringSectorTrace (β := β) (m := m) (D := D) (f k) n * q n) atTop
      (𝓝 (∫ x, G x.1 x.2 ^ 2 * q x.1 ∂weylDisplacedThermalPosition L hβ hm D)) := by
  let μ := weylDisplacedThermalPosition L hβ hm D
  let Q (x : CoherentPositionConfiguration (Torus L)) := q x.1
  let F (k : ℕ) (x : CoherentPositionConfiguration (Torus L)) := (f k).factor x.1 x.2 ^ 2 * q x.1
  let g (x : CoherentPositionConfiguration (Torus L)) := G x.1 x.2 ^ 2 * q x.1
  have hQ : Measurable Q := measurable_coherentPosition_of_sectors (fun n ↦ by
    change Measurable (fun _ : Fin n → Torus L ↦ q n)
    exact measurable_const)
  have hQInt : Integrable Q μ := ⟨hQ.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x : CoherentPositionConfiguration (Torus L) ↦ hq x.1)).2
      (lt_top_iff_ne_top.2 hFin)⟩
  have hMeas (k : ℕ) : AEStronglyMeasurable (F k) μ :=
    (measurable_coherentPosition_of_sectors fun n ↦ (((f k).measurable_factor n).pow_const 2).mul_const (q n)).aestronglyMeasurable
  have hBound (k : ℕ) : ∀ᵐ x ∂μ, ‖F k x‖ ≤ Q x := Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hq x.1))]
    exact mul_le_of_le_one_left (hq x.1) (by
      simpa only [one_pow] using pow_le_pow_left₀ ((f k).factor_mem_Icc x.1 x.2).1 ((f k).factor_mem_Icc x.1 x.2).2 2)
  have hConverges : ∀ᵐ x ∂μ, Tendsto (fun k ↦ F k x) atTop (𝓝 (g x)) :=
    Eventually.of_forall fun x ↦ ((hLimit x.1 x.2).pow 2).mul_const (q x.1)
  have hIntegral := tendsto_integral_of_dominated_convergence Q hMeas hQInt hBound hConverges
  have hTrace (k : ℕ) : (∑' n, weylScatteringSectorTrace (β := β) (m := m) (D := D) (f k) n * q n) =
      ∫ x, F k x ∂μ := (weylScatteringSectorTrace_mul_hasSum hβ hm (f k) q hq hFin).tsum_eq
  simp_rw [hTrace]
  exact hIntegral

set_option maxHeartbeats 900000 in
/-- Dividing the convergent energy trace by the physical normalization
gives convergence of the normalized energy at any pointwise cutoff limit. -/
theorem tendsto_weylScatteringNormalizedEnergy (hβ : 0 < β) (hm : 0 < m)
    (f : ℕ → ScatteringTrialProfile L) (G : (n : ℕ) → Configuration ⟨n, L⟩ → ℝ)
    (hLimit : ∀ n X, Tendsto (fun k ↦ (f k).factor n X) atTop (𝓝 (G n X)))
    {E : ℕ → ℝ} {E₀ : ℝ} (hE : Tendsto E atTop (𝓝 E₀)) :
    let Z₀ := ∫ x, G x.1 x.2 ^ 2 ∂weylDisplacedThermalPosition L hβ hm D
    0 < Z₀ ∧ Tendsto (fun k ↦ E k / ∑' n, weylScatteringSectorTrace (β := β) (m := m) (D := D) (f k) n)
      atTop (𝓝 (E₀ / Z₀)) := by
  intro Z₀
  have hFin : (∫⁻ _ : CoherentPositionConfiguration (Torus L), ENNReal.ofReal (1 : ℝ)
    ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤ := by simp
  have hZ : Tendsto (fun k ↦ ∑' n, weylScatteringSectorTrace (β := β) (m := m) (D := D) (f k) n) atTop (𝓝 Z₀) := by
    simpa only [mul_one] using tendsto_weylScatteringSectorTrace_mul_tsum hβ hm f G hLimit
      (fun _ ↦ 1) (fun _ ↦ zero_le_one) hFin
  obtain ⟨c, hc₀, hc⟩ := exists_pos_le_weylScatteringSectorTrace (L := L) hβ hm D
  have hPos : 0 < Z₀ := hc₀.trans_le (ge_of_tendsto hZ (Eventually.of_forall fun k ↦ hc (f k)))
  exact ⟨hPos, hE.div hZ hPos.ne'⟩

end
end BoseEinstein
