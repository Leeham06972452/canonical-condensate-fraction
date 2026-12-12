import BoseEinstein.SparseProbeBridgeBinShape

/-! The Gaussian endpoint factors and independent internal shape of a
direct proposal bin. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere.Wiener

noncomputable section

open private sparseProbe_covariance_bridgeIncrement integral_sparseProbeScalarBridgeIncrement
  from BoseEinstein.SparseProbeBridgeBinCovariance
open private measurable_sparseProbeBridgeSingleBinResidual sparseProbeBridgeSingleBinSlope
  from BoseEinstein.SparseProbeBridgeSingleBinRegression
open private sparseProbeBridgeBinTime_one from BoseEinstein.SparseProbeBridgeBinShape

private theorem measurable_sparseProbeScalarBridgeIncrement (s t : Time) :
    Measurable (sparseProbeScalarBridgeIncrement s t) :=
  ((continuous_eval_const t).measurable.comp measurable_bridge).sub
    ((continuous_eval_const s).measurable.comp measurable_bridge)

/-- The pin increment variance is exactly the bin length times one
minus the bin length. -/
theorem sparseProbeScalarBridgeIncrement_hasLaw (s t : Time) (hst : s ≤ t) :
    let d := (t : ℝ) - (s : ℝ)
    HasLaw (sparseProbeScalarBridgeIncrement s t) (gaussianReal 0 (Real.toNNReal (d * (1 - d)))) law := by
  intro d
  let I := sparseProbeScalarBridgeIncrement s t
  let time : Fin 2 → Time := ![s, t]
  let ev (j : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let F := ev 1 - ev 0
  have hG : HasGaussianLaw I law := (finite_bridge_gaussian time).map_fun F
  have hCov : cov[I, I; law] = d * (1 - d) := by
    change cov[sparseProbeScalarBridgeIncrement s t, sparseProbeScalarBridgeIncrement s t; law] = _
    have hst' : (s : ℝ) ≤ (t : ℝ) := hst
    rw [sparseProbe_covariance_bridgeIncrement, min_self, min_eq_left hst', min_eq_right hst', min_self]
    unfold d
    ring
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, integral_sparseProbeScalarBridgeIncrement, ← covariance_self hG.aemeasurable, hCov]

private theorem sparseProbe_residual_indepFun_increment (s t : Time) (hst : s ≤ t)
    (hd : (t : ℝ) - (s : ℝ) < 1) :
    IndepFun (sparseProbeBridgeSingleBinResidual s t) (sparseProbeScalarBridgeIncrement s t) law := by
  have h := (sparseProbe_singleBinResidual_indepFun_binPath s t hst hd).comp measurable_id
    (continuous_eval_const (1 : Time)).measurable
  convert h using 1
  · rfl
  · funext ω
    simp only [Function.comp_apply, sparseProbeBridgeBinPath, ContinuousMap.sub_apply, ContinuousMap.comp_apply,
      ContinuousMap.const_apply, sparseProbeBridgeBinTime_one, sparseProbeScalarBridgeIncrement]

/-- The entire normalized bin law separates into two scalar Gaussian
factors and one scaled unit Brownian bridge. -/
theorem sparseProbeBridgeBin_noise_factorization (s t : Time) (hst : s ≤ t)
    (hs : (s : ℝ) < 1) (hd : (t : ℝ) - (s : ℝ) < 1) :
    let d := (t : ℝ) - (s : ℝ)
    let v := (s : ℝ) * (1 - (t : ℝ)) / (1 - d)
    law.map (fun ω ↦ ((sparseProbeBridgeSingleBinResidual s t ω, sparseProbeScalarBridgeIncrement s t ω),
      sparseProbeBridgeBinShape s t hst ω)) =
      ((gaussianReal 0 (Real.toNNReal v)).prod (gaussianReal 0 (Real.toNNReal (d * (1 - d))))).prod
        (bridgeLaw.map (fun β ↦ Real.sqrt d • β)) := by
  intro d v
  let R := sparseProbeBridgeSingleBinResidual s t
  let I := sparseProbeScalarBridgeIncrement s t
  let F := sparseProbeBridgeBinShape s t hst
  let g (p : Bool → ℝ) := (p true + sparseProbeBridgeSingleBinSlope s t * (p false - p true), p false - p true)
  have hg : Measurable g := by
    exact ((measurable_pi_apply true).add (((measurable_pi_apply false).sub
      (measurable_pi_apply true)).const_mul _)).prodMk ((measurable_pi_apply false).sub (measurable_pi_apply true))
  have hR : Measurable R := measurable_sparseProbeBridgeSingleBinResidual s t
  have hI : Measurable I := measurable_sparseProbeScalarBridgeIncrement s t
  have hF : Measurable F := measurable_sparseProbeBridgeBinShape s t hst
  have hSep : IndepFun (fun ω ↦ (R ω, I ω)) F law :=
    (sparseProbeBridgeBinShape_indepFun_pins s t hst).comp hg measurable_id
  have hG := sparseProbe_residual_indepFun_increment s t hst hd
  change law.map (fun ω ↦ ((R ω, I ω), F ω)) = _
  rw [hSep.map_prod_eq_prod_map_map (hR.prodMk hI).aemeasurable hF.aemeasurable,
    hG.map_prod_eq_prod_map_map hR.aemeasurable hI.aemeasurable,
    (sparseProbe_singleBinResidual_hasLaw s t hst hd).map_eq,
    (sparseProbeScalarBridgeIncrement_hasLaw s t hst).map_eq, sparseProbeBridgeBinShape_law s t hst hs]

/-- The full continuous bin is recovered from the independent record,
keeping the exact regression shift of its starting point. -/
theorem sparseProbeBridgeBin_record_read (s t : Time) (hst : s ≤ t) (ω : Noise) (q : Time) :
    bridge ω (sparseProbeBridgeBinTime s t hst q) =
      sparseProbeBridgeSingleBinResidual s t ω +
        ((q : ℝ) - sparseProbeBridgeSingleBinSlope s t) * sparseProbeScalarBridgeIncrement s t ω +
        sparseProbeBridgeBinShape s t hst ω q := by
  rw [sparseProbeBridgeBinShape_apply]
  unfold sparseProbeBridgeSingleBinResidual sparseProbeScalarBridgeIncrement sparseProbeScalarBridgeBinFluctuation
  ring

end
end BoseEinstein
