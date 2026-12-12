import BoseEinstein.SparseProbeBridgeBinIndependentPaths

/-! One-bin regression for contact between independent replacement arms. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere.Wiener

noncomputable section

private def sparseProbeBridgeSingleBinSlope (s v : Time) : ℝ :=
  (s : ℝ) / (1 - ((v : ℝ) - (s : ℝ)))

/-- Remove a single bin increment from the initial bridge position. -/
def sparseProbeBridgeSingleBinResidual (s v : Time) (ω : Noise) : ℝ :=
  bridge ω s + sparseProbeBridgeSingleBinSlope s v * sparseProbeScalarBridgeIncrement s v ω

open private sparseProbeScalarBridgeIncrement_memLp sparseProbe_covariance_bridgeIncrement
  integral_sparseProbeScalarBridgeIncrement from BoseEinstein.SparseProbeBridgeBinCovariance

private theorem sparseProbe_singleBin_cov_eval_increment (s q : Time) (hsq : s ≤ q) :
    cov[(fun ω ↦ bridge ω s), sparseProbeScalarBridgeIncrement s q; law] =
      -(s : ℝ) * ((q : ℝ) - (s : ℝ)) := by
  unfold sparseProbeScalarBridgeIncrement
  rw [covariance_fun_sub_right (bridge_eval_law s).hasGaussianLaw.memLp_two
    (bridge_eval_law q).hasGaussianLaw.memLp_two (bridge_eval_law s).hasGaussianLaw.memLp_two]
  rw [bridge_covariance, bridge_covariance, min_self, min_eq_left (show (s : ℝ) ≤ (q : ℝ) from hsq)]
  ring

private theorem sparseProbe_singleBin_cov_increment (s q v : Time) (hsq : s ≤ q) (hqv : q ≤ v) :
    cov[sparseProbeScalarBridgeIncrement s v, sparseProbeScalarBridgeIncrement s q; law] =
      ((q : ℝ) - (s : ℝ)) * (1 - ((v : ℝ) - (s : ℝ))) := by
  have hsq' : (s : ℝ) ≤ (q : ℝ) := hsq
  have hqv' : (q : ℝ) ≤ (v : ℝ) := hqv
  rw [sparseProbe_covariance_bridgeIncrement, min_eq_right hqv', min_eq_right (hsq'.trans hqv'),
    min_eq_left hsq', min_self]
  ring

private theorem sparseProbe_singleBinResidual_cov_increment (s q v : Time)
    (hsq : s ≤ q) (hqv : q ≤ v) (hd : (v : ℝ) - (s : ℝ) < 1) :
    cov[sparseProbeBridgeSingleBinResidual s v, sparseProbeScalarBridgeIncrement s q; law] = 0 := by
  let c := sparseProbeBridgeSingleBinSlope s v
  change cov[(fun ω ↦ bridge ω s) + (fun ω ↦ c * sparseProbeScalarBridgeIncrement s v ω),
    sparseProbeScalarBridgeIncrement s q; law] = 0
  rw [covariance_add_left (bridge_eval_law s).hasGaussianLaw.memLp_two
    ((sparseProbeScalarBridgeIncrement_memLp s v).const_mul _) (sparseProbeScalarBridgeIncrement_memLp s q),
    covariance_const_mul_left, sparseProbe_singleBin_cov_eval_increment s q hsq,
    sparseProbe_singleBin_cov_increment s q v hsq hqv]
  have hd' : 1 - ((v : ℝ) - (s : ℝ)) ≠ 0 := (sub_pos.mpr hd).ne'
  dsimp only [c, sparseProbeBridgeSingleBinSlope]
  field_simp
  ring

private theorem sparseProbe_singleBinResidual_variance (s v : Time) (hsv : s ≤ v)
    (hd : (v : ℝ) - (s : ℝ) < 1) :
    cov[sparseProbeBridgeSingleBinResidual s v, sparseProbeBridgeSingleBinResidual s v; law] =
      (s : ℝ) * (1 - (v : ℝ)) / (1 - ((v : ℝ) - (s : ℝ))) := by
  let c := sparseProbeBridgeSingleBinSlope s v
  let B (ω : Noise) := bridge ω s
  let I := sparseProbeScalarBridgeIncrement s v
  have hB : MemLp B 2 law := (bridge_eval_law s).hasGaussianLaw.memLp_two
  have hI : MemLp I 2 law := sparseProbeScalarBridgeIncrement_memLp s v
  have hBI := hB.add (hI.const_mul c)
  have hZero := sparseProbe_singleBinResidual_cov_increment s v v hsv le_rfl hd
  change cov[B + (fun ω ↦ c * I ω), I; law] = 0 at hZero
  change cov[B + (fun ω ↦ c * I ω), B + (fun ω ↦ c * I ω); law] = _
  rw [covariance_add_right hBI hB (hI.const_mul c), covariance_const_mul_right, hZero, mul_zero, add_zero,
    covariance_add_left hB (hI.const_mul c) hB, covariance_const_mul_left, covariance_comm I B,
    sparseProbe_singleBin_cov_eval_increment s v hsv]
  change cov[(fun ω ↦ bridge ω s), (fun ω ↦ bridge ω s); law] +
    c * (-(s : ℝ) * ((v : ℝ) - (s : ℝ))) = _
  rw [bridge_covariance, min_self]
  have hd' : 1 - ((v : ℝ) - (s : ℝ)) ≠ 0 := (sub_pos.mpr hd).ne'
  dsimp only [c, sparseProbeBridgeSingleBinSlope]
  field_simp
  ring

private theorem sparseProbe_singleBinProcess_jointGaussian (s v : Time) (hsv : s ≤ v) :
    IsGaussianProcess (Sum.elim (fun _ : Unit ↦ sparseProbeBridgeSingleBinResidual s v)
      (fun q : Time ↦ fun ω ↦ sparseProbeBridgeBinPath s v hsv ω q)) law := by
  classical
  constructor
  intro I
  let ts : Fin 2 → Time := ![s, v]
  let loc : Fin 2 ⊕ I → Time := Sum.elim ts fun j ↦ j.val.elim (fun _ ↦ s)
    fun q ↦ sparseProbeBridgeBinTime s v hsv q
  let ev (i : Fin 2 ⊕ I) : (Fin 2 ⊕ I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let R := ev (.inl 0) + sparseProbeBridgeSingleBinSlope s v • (ev (.inl 1) - ev (.inl 0))
  let L : (Fin 2 ⊕ I → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun j ↦ j.val.elim
    (fun _ ↦ R) (fun _ ↦ ev (.inr j) - ev (.inl 0))
  convert (finite_bridge_gaussian loc).map_fun L using 1
  funext ω j
  rcases h : j.val with _ | q
  · simp [Finset.restrict, L, loc, R, ev, ts, h, sparseProbeBridgeSingleBinResidual,
      sparseProbeScalarBridgeIncrement]
  · simp [L, loc, ev, ts, h, sparseProbeBridgeBinPath]

private theorem measurable_sparseProbeBridgeSingleBinResidual (s v : Time) :
    Measurable (sparseProbeBridgeSingleBinResidual s v) := by
  have h (q : Time) : Measurable (fun ω : Noise ↦ bridge ω q) :=
    (continuous_eval_const q).measurable.comp measurable_bridge
  exact (h s).add (((h v).sub (h s)).const_mul _)

/-- Regression on the full continuous bin increment path leaves a
Gaussian coordinate independent of that path, including its final increment. -/
theorem sparseProbe_singleBinResidual_indepFun_binPath (s v : Time) (hsv : s ≤ v)
    (hd : (v : ℝ) - (s : ℝ) < 1) :
    IndepFun (sparseProbeBridgeSingleBinResidual s v) (sparseProbeBridgeBinPath s v hsv) law := by
  let read (q : Time → ℝ) (n : ℕ) := q (TopologicalSpace.denseSeq Time n)
  have hread : Measurable read := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have h := (sparseProbe_singleBinProcess_jointGaussian s v hsv).indepFun_of_covariance_eq_zero
    (fun _ ↦ (measurable_sparseProbeBridgeSingleBinResidual s v).aemeasurable)
    (fun q ↦ ((continuous_eval_const q).measurable.comp (measurable_sparseProbeBridgeBinPath s v hsv)).aemeasurable)
    (fun (_ : Unit) q ↦ by
      let w := sparseProbeBridgeBinTime s v hsv q
      have hs : s ≤ w := by
        change (s : ℝ) ≤ (1 - (q : ℝ)) * (s : ℝ) + (q : ℝ) * (v : ℝ)
        have hv : (s : ℝ) ≤ (v : ℝ) := hsv
        nlinarith only [mul_nonneg q.property.1 (sub_nonneg.mpr hv)]
      have hv : w ≤ v := by
        change (1 - (q : ℝ)) * (s : ℝ) + (q : ℝ) * (v : ℝ) ≤ (v : ℝ)
        have hv : (s : ℝ) ≤ (v : ℝ) := hsv
        nlinarith only [mul_nonneg (sub_nonneg.mpr q.property.2) (sub_nonneg.mpr hv)]
      exact sparseProbe_singleBinResidual_cov_increment s w v hs hv hd)
  have h' := h.comp (measurable_pi_apply ()) hread
  have h'' := h'.comp measurable_id denseEval_embedding.measurable_invFun
  convert h'' using 1
  · rfl
  · funext ω
    exact (denseEval_embedding.leftInverse_invFun _).symm

/-- Exact law of the independent local residual, for intervals not
covering the entire bridge. -/
theorem sparseProbe_singleBinResidual_hasLaw (s v : Time) (hsv : s ≤ v)
    (hd : (v : ℝ) - (s : ℝ) < 1) :
    HasLaw (sparseProbeBridgeSingleBinResidual s v)
      (gaussianReal 0 (Real.toNNReal ((s : ℝ) * (1 - (v : ℝ)) / (1 - ((v : ℝ) - (s : ℝ)))))) law := by
  let R := sparseProbeBridgeSingleBinResidual s v
  have hG : HasGaussianLaw R law :=
    (sparseProbe_singleBinProcess_jointGaussian s v hsv).hasGaussianLaw_eval (Sum.inl ())
  have hMean : (∫ ω, R ω ∂law) = 0 := by
    unfold R sparseProbeBridgeSingleBinResidual
    rw [integral_add (bridge_eval_law s).hasGaussianLaw.integrable
      (((sparseProbeScalarBridgeIncrement_memLp s v).integrable (by norm_num)).const_mul
        (sparseProbeBridgeSingleBinSlope s v)),
      (bridge_eval_law s).integral_eq, integral_id_gaussianReal, integral_const_mul,
      integral_sparseProbeScalarBridgeIncrement, mul_zero, add_zero]
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hMean, ← covariance_self hG.aemeasurable,
    sparseProbe_singleBinResidual_variance s v hsv hd]

end
end BoseEinstein
