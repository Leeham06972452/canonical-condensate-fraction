import BoseEinstein.ColdNativeCloseProbes
import BoseEinstein.ColdNativeSoftMoment

/-! # Sparse cut moments from the interaction's own short-arc kernel -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal Topology

noncomputable section

/-- Stationarity evaluates the position probe against the canonical cut law
at the midpoint of any admissible short interval. -/
theorem lintegral_canonicalCutLaw_closeProbe_eq_nativeArcMoment
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {t : ℝ} (ht : 0 < t) (hShort : t < T.val⁻¹ / 2) (u : Time)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (z : ℝ) :
    (∫⁻ X, ENNReal.ofReal (Real.exp (z * cutProbeCount b A X)) ∂canonicalCutLaw b v T) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b (closeProbeArcScore b.side A u z) ω))
        ∂(freePathLaw b.particles b.side t).withDensity (canonicalSubperiodArcDensity b v T t) := by
  let F := closeProbeArcScore b.side A u z
  have hF : Measurable F := measurable_closeProbeArcScore b.side hA u z
  let w := prefixTime (canonicalColdArmClock T t ht hShort) u
  let H (x : Configuration b) := ENNReal.ofReal (Real.exp (z * cutProbeCount b A x))
  have hH : Measurable H := ((measurable_cutProbeCount b hA).const_mul z).exp.ennreal_ofReal
  have hEq (ω : ConfigurationPath b.particles b.side) : canonicalColdArcTotalScore b F ω = z * cutProbeCount b A (ω u) := by
    unfold canonicalColdArcTotalScore F closeProbeArcScore cutProbeCount cutFieldSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  rw [← map_canonicalHalfPathMeasure_subperiodPrefix_eq_withDensity b v T t ht hShort,
    ← map_canonicalHalfPathMeasure_phase_eq_cutLaw b v T hZ w, lintegral_map hH (continuous_eval_const w).measurable]
  have hScore : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F ω))) :=
    (measurable_canonicalColdArcTotalScore b hF).exp.ennreal_ofReal
  rw [lintegral_map hScore (configurationPrefix_continuous b.particles b.side _).measurable]
  apply lintegral_congr
  intro ω
  rw [hEq]
  rfl

/-- One localized degree of the removed-arc kernel. The full sector alone
normalizes the quantity, so it is defined for either repulsive interaction. -/
def canonicalColdCloseKernelCoefficient (b : Box) (v : Interaction) (T : Temperature)
    (t h : ℝ) (ψ : Torus b.side → ℝ) (q : ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  (j.factorial : ℝ≥0∞)⁻¹ * (((b.particles.descFactorial j : ℝ≥0∞) *
    (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹) *
    (q ^ j * ∫⁻ p, canonicalSubperiodRemovedArcKernel b (b.particles - j) j v t (T.val⁻¹ - t) p *
      (∏ i, coldSingletonLocalizedHeatTest b h ψ (coldSingletonEndpoint (b.withParticles j) p i))
      ∂EndpointVolume (b.withParticles j)))

set_option maxHeartbeats 1800000 in
/-- The actual random child probes obey the occupation estimate once the
interaction's localized kernel has geometric coefficients at the small
physical charge. Only the free bridge majorant uses the child geometry. -/
theorem exists_eventually_canonicalColdCloseProbeMomentBound_of_kernel :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ (b : Box) (v : Interaction) (T : Temperature),
        1 ≤ b.side.val → 0 < interactionPartitionFunction b v T → (2 : ℝ) < T.val⁻¹ / 2 →
        ∀ {k : ℕ}, 0 < k → 2 ≤ torusMeshWidth b.side k →
        ∀ (S : Finset (Child k)) [Nonempty S] (Y : ℝ),
        let ψ := fun x ↦ Real.exp (-(2 * c) * coldCoverDistance b.side (202 * torusMeshWidth b.side k)
          (fun i : S ↦ torusMeshCenter b.side i.val) x ^ 2 / 8)
        let q := ENNReal.ofReal (u ^ (1 / 200 : ℝ)) * C
        (∀ j ≤ b.particles, canonicalColdCloseKernelCoefficient b v T 2 8 ψ q j ≤
          ((2 : ℝ≥0∞)⁻¹) ^ j * ENNReal.ofReal (Real.exp ((S.card : ℝ) * Y))) →
        canonicalColdCloseProbeMomentBound b v T S u (2 * ENNReal.ofReal (Real.exp Y)) := by
  obtain ⟨c, hc, C, hC, hBridge⟩ := exists_bridgeEndpointKernel_physicalThinCloseProbe_le_localizedHeat
    (t := 1) (W := 3) zero_lt_one (by norm_num)
  refine ⟨c, hc, C, hC, ?_⟩
  filter_upwards [eventually_closeProbeParameters (W := 1 / 2) (by norm_num) 0] with u hParms
  intro b v T hSide hZ hShort k hk hRadius S hS Y ψ q hCoeff
  let m := ⌈b.side.val⌉₊
  let n := closeProbeSubdivision u
  intro hn index shape hShape s offset
  let : NeZero (n ^ 3) := ⟨(pow_pos hn 3).ne'⟩
  let z := closeProbeTilt u
  let A := closeChildProbeRegion b.side hn index shape S (200 * torusMeshWidth b.side k) s offset
  let time := subperiodCutTime 1 1 zero_lt_one zero_lt_one
  let F := closeProbeArcScore b.side A time z
  let α : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  have hA : MeasurableSet A := measurableSet_closeChildProbeRegion b.side hn index shape S _ s offset
  have hF : Measurable F := measurable_closeProbeArcScore b.side hA time z
  obtain ⟨_, _, _, hz, _, _, hCharge⟩ := hParms
  have hF₀ (ω : ConfigurationPath 1 b.side) : 0 ≤ F ω :=
    mul_nonneg hz (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  obtain ⟨hm, _, hWidth⟩ := closeProbe_parentMeshWidth b.side hSide
  have hQ := (closeProbe_parentMeshGeometry b.side hSide hRadius).1
  have hThin : ENNReal.ofReal (Real.exp z - 1) * ((shape.card : ℝ≥0∞) / (Fintype.card (ZMod (n ^ 3)) : ℝ≥0∞)) * C ≤ q := by
    have hPos : 0 < (n : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hn) _
    have hTilt : 0 ≤ Real.exp z - 1 := sub_nonneg.mpr (Real.one_le_exp hz)
    refine mul_le_mul' ?_ le_rfl
    rw [hShape, ZMod.card, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, Nat.cast_pow,
      ← ENNReal.ofReal_div_of_pos hPos, ← ENNReal.ofReal_mul hTilt]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)).trans hCharge
  let U := coldSingletonLocalizedHeatTest b 8 ψ
  have hB (p : LabelledEndpoints (b.withParticles 1)) : bridgeEndpointKernel (b.withParticles 1) 2
      (fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)) p ≤ q * U p := by
    have h := hBridge b (by nlinarith) hm hn (by linarith only [hWidth]) index shape S _ _ hQ s offset z p
    norm_num only at h
    exact h.trans (mul_le_mul' hThin le_rfl)
  have hMajor (j : ℕ) (hj : j ≤ b.particles) :
      canonicalNativeColdUnorderedScoreCoefficient b v T α 2 (by norm_num) hShort j F ≤
        canonicalColdCloseKernelCoefficient b v T 2 8 ψ q j := by
    have hN := Nat.sub_add_cancel hj
    have h := canonicalNativeColdUnorderedScoreCoefficient_le_endpointMajorant b (b.particles - j) j v T α 2
      (by norm_num) hShort hF (fun p ↦ q * U p) hB
    dsimp only at h
    rw [hN] at h
    refine h.trans_eq ?_
    congr 2
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
    simp_rw [show ∀ p : LabelledEndpoints (b.withParticles j),
      canonicalSubperiodRemovedArcKernel b (b.particles - j) j v 2 (T.val⁻¹ - 2) p * q ^ j *
        (∏ i, U (coldSingletonEndpoint (b.withParticles j) p i)) =
        q ^ j * (canonicalSubperiodRemovedArcKernel b (b.particles - j) j v 2 (T.val⁻¹ - 2) p *
          (∏ i, U (coldSingletonEndpoint (b.withParticles j) p i))) from fun _ ↦ by ac_rfl]
    have hψ : Measurable ψ :=
      (((continuous_coldCoverDistance b.side _ _).measurable.pow_const 2).const_mul _ |>.div_const _).exp
    have hEnd (i : Fin j) : Measurable (fun p : LabelledEndpoints (b.withParticles j) ↦
        coldSingletonEndpoint (b.withParticles j) p i) :=
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply i).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply i).comp measurable_snd)
    have hIntegrand := (measurable_canonicalSubperiodRemovedArcKernel b (b.particles - j) j v 2 (T.val⁻¹ - 2)).mul
      (Finset.measurable_fun_prod (Finset.univ : Finset (Fin j)) fun i _ ↦
        (measurable_coldSingletonLocalizedHeatTest b 8 hψ).comp (hEnd i))
    exact lintegral_const_mul _ hIntegrand
  have hLaplace := lintegral_canonicalSubperiodArcDensity_expScore_le_of_geometricCoefficients b v T α 2
    (by norm_num) hShort hF hF₀ ((S.card : ℝ) * Y) (fun j hj ↦ (hMajor j hj).trans (hCoeff j hj))
  rw [lintegral_canonicalCutLaw_closeProbe_eq_nativeArcMoment b v T hZ (by norm_num) hShort time hA z]
  refine hLaplace.trans ?_
  have hN : 1 ≤ S.card := by
    obtain ⟨j⟩ := hS
    exact Finset.card_pos.mpr ⟨j.val, j.property⟩
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_nat_mul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Real.exp_nonneg _), mul_pow, mul_comm]
  exact mul_le_mul' (by simpa only [pow_one, ENNReal.ofReal_ofNat] using
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hN)) le_rfl

/-- Uniform geometric bounds on the localized coefficients give the physical
close-failure field of the cold path interface for either interaction. -/
theorem exists_eventually_canonicalColdCloseFailure_le_of_kernel :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (Y : ℝ) {p : ℝ≥0∞}, 0 < p →
      ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ (b : Box) (v : Interaction) (T : Temperature),
        1 ≤ b.side.val → 0 < interactionPartitionFunction b v T → (2 : ℝ) < T.val⁻¹ / 2 →
        ∀ {l r : ℝ}, 0 < l → (hr : 0 < r) → l + r = T.val⁻¹ / 2 →
        ∀ {k : ℕ}, 0 < k → 2 ≤ torusMeshWidth b.side k →
        ∀ (V : Finset GoodSiteWitness.Position) (hValid : ∀ w ∈ V, ∀ j, w j < k)
          (anchorCap visitorCap : ℕ),
        (let S := subperiodWitnessSites V hValid
         ∀ hS : Nonempty S,
          letI := hS
          let ψ := fun x ↦ Real.exp (-(2 * c) * coldCoverDistance b.side (202 * torusMeshWidth b.side k)
            (fun i : S ↦ torusMeshCenter b.side i.val) x ^ 2 / 8)
          let q := ENNReal.ofReal (u ^ (1 / 200 : ℝ)) * C
          ∀ j ≤ b.particles, canonicalColdCloseKernelCoefficient b v T 2 8 ψ q j ≤
            ((2 : ℝ≥0∞)⁻¹) ^ j * ENNReal.ofReal (Real.exp ((S.card : ℝ) * Y))) →
        ∀ phase : Fin 3,
          canonicalSubperiodLiftedMeasure b v T l hr {x | ∀ w ∈ V, subperiodFineSiteTest (m := k)
            (canonicalSubperiodSiteCloseFailure b r (torusMeshWidth b.side k) u (u ^ (1 / 16 : ℝ))
              anchorCap visitorCap phase) x w} ≤ p ^ V.card := by
  obtain ⟨c, hc, C, hC, hMoment⟩ := exists_eventually_canonicalColdCloseProbeMomentBound_of_kernel
  refine ⟨c, hc, C, hC, fun Y p hp ↦ ?_⟩
  let M : ℝ≥0∞ := 2 * ENNReal.ofReal (Real.exp Y)
  have hM : M ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  filter_upwards [hMoment, eventually_canonicalColdCloseFailure_le_of_probeMoment hM hp] with
    u hMoment hTail
  intro b v T hSide hZ hShort l r hl hr ht k hk hWidth V hValid anchorCap visitorCap hCoeff
  refine hTail b v T hSide hZ hl hr ht hk hWidth V hValid anchorCap visitorCap (fun hV ↦ ?_)
  let S := subperiodWitnessSites V hValid
  have hS : Nonempty S := by
    have hCard : 0 < S.card := by rw [card_subperiodWitnessSites]; exact Finset.card_pos.mpr hV
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hCard
    exact ⟨⟨i, hi⟩⟩
  exact hMoment b v T hSide hZ hShort hk hWidth S Y (hCoeff hS)

end
end BoseEinstein
