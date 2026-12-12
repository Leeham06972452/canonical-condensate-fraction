import BoseEinstein.SparseProbeGaussianContactRegression
import OAI.Analysis.HardSphere.Bridges.BridgeResidual

/-! Exact regression covariance for two disjoint equal-size Brownian bridge bins. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere.Wiener
open scoped NNReal ENNReal

noncomputable section

/-- One coordinate of the centered bridge increment between two cut times. -/
def sparseProbeScalarBridgeIncrement (s t : Time) (ω : Noise) : ℝ :=
  bridge ω t - bridge ω s

private theorem sparseProbeScalarBridgeIncrement_memLp (s t : Time) :
    MemLp (sparseProbeScalarBridgeIncrement s t) 2 law :=
  ((bridge_eval_law t).hasGaussianLaw.memLp_two).sub ((bridge_eval_law s).hasGaussianLaw.memLp_two)

private theorem sparseProbe_covariance_bridgeIncrement (s t u v : Time) :
    cov[sparseProbeScalarBridgeIncrement s t, sparseProbeScalarBridgeIncrement u v; law] =
      min (t : ℝ) (v : ℝ) - min (t : ℝ) (u : ℝ) - min (s : ℝ) (v : ℝ) + min (s : ℝ) (u : ℝ) -
        ((t : ℝ) - (s : ℝ)) * ((v : ℝ) - (u : ℝ)) := by
  have h (z : Time) := (bridge_eval_law z).hasGaussianLaw.memLp_two
  unfold sparseProbeScalarBridgeIncrement
  rw [covariance_fun_sub_fun_sub (h t) (h s) (h v) (h u)]
  simp only [bridge_covariance]
  ring

/-- For two disjoint bins of size `d`, the two centered increments have
diagonal variance `d(1-d)` and off-diagonal covariance `-d²`. The
separation increment shares the first bin and excludes the second. -/
theorem sparseProbe_bridgeBinCovariances (s₀ s₁ t₀ t₁ : Time)
    (hs : s₀ ≤ s₁) (hst : s₁ ≤ t₀) (ht : t₀ ≤ t₁)
    (hSize : (s₁ : ℝ) - (s₀ : ℝ) = (t₁ : ℝ) - (t₀ : ℝ)) :
    let d := (s₁ : ℝ) - (s₀ : ℝ)
    let δ := (t₀ : ℝ) - (s₀ : ℝ)
    let X := sparseProbeScalarBridgeIncrement s₀ t₀
    let U := sparseProbeScalarBridgeIncrement s₀ s₁
    let V := sparseProbeScalarBridgeIncrement t₀ t₁
    cov[X, X; law] = δ * (1 - δ) ∧ cov[U, U; law] = d * (1 - d) ∧ cov[V, V; law] = d * (1 - d) ∧
      cov[U, V; law] = -d ^ 2 ∧ cov[X, U; law] = d * (1 - δ) ∧ cov[X, V; law] = -δ * d := by
  intro d δ X U V
  have h₀ : (s₀ : ℝ) ≤ (s₁ : ℝ) := hs
  have h₁ : (s₁ : ℝ) ≤ (t₀ : ℝ) := hst
  have h₂ : (t₀ : ℝ) ≤ (t₁ : ℝ) := ht
  have h₀₂ := h₀.trans h₁
  have h₀₃ := h₀₂.trans h₂
  have h₁₃ := h₁.trans h₂
  dsimp only [X, U, V, d, δ]
  simp only [sparseProbe_covariance_bridgeIncrement, min_eq_left h₀, min_eq_left h₁, min_eq_left h₂,
    min_eq_left h₀₂, min_eq_left h₀₃, min_eq_left h₁₃, min_eq_right h₀, min_eq_right h₁,
    min_eq_right h₂, min_eq_right h₀₂, min_self]
  refine ⟨by ring, by ring, ?_, ?_, by ring, ?_⟩ <;> nlinarith only [hSize,
    congrArg (fun x : ℝ ↦ x ^ 2) hSize,
    congrArg (fun x : ℝ ↦ x * ((s₁ : ℝ) - (s₀ : ℝ))) hSize,
    congrArg (fun x : ℝ ↦ x * ((t₀ : ℝ) - (s₀ : ℝ))) hSize]

private def sparseProbeBridgeBinRegressionOne (d δ : ℝ) := (1 - δ - d) / (1 - 2 * d)
private def sparseProbeBridgeBinRegressionTwo (d δ : ℝ) := (d - δ) / (1 - 2 * d)

/-- Subtract the optimal linear predictor from the two bin increments. -/
def sparseProbeBridgeBinResidual (s₀ s₁ t₀ t₁ : Time) (ω : Noise) : ℝ :=
  let d := (s₁ : ℝ) - (s₀ : ℝ)
  let δ := (t₀ : ℝ) - (s₀ : ℝ)
  sparseProbeScalarBridgeIncrement s₀ t₀ ω -
    sparseProbeBridgeBinRegressionOne d δ * sparseProbeScalarBridgeIncrement s₀ s₁ ω -
    sparseProbeBridgeBinRegressionTwo d δ * sparseProbeScalarBridgeIncrement t₀ t₁ ω

set_option maxHeartbeats 1100000 in
/-- Conditioning on both centered endpoint increments removes at most one
bin width from the normalized bridge variance. The residual is
uncorrelated with each bin's increment. -/
theorem sparseProbe_bridgeBinResidual_covariance (s₀ s₁ t₀ t₁ : Time)
    (hs : s₀ ≤ s₁) (hst : s₁ ≤ t₀) (ht : t₀ ≤ t₁)
    (hSize : (s₁ : ℝ) - (s₀ : ℝ) = (t₁ : ℝ) - (t₀ : ℝ))
    (hSmall : (s₁ : ℝ) - (s₀ : ℝ) < 1 / 2) :
    let d := (s₁ : ℝ) - (s₀ : ℝ)
    let δ := (t₀ : ℝ) - (s₀ : ℝ)
    let U := sparseProbeScalarBridgeIncrement s₀ s₁
    let V := sparseProbeScalarBridgeIncrement t₀ t₁
    let R := sparseProbeBridgeBinResidual s₀ s₁ t₀ t₁
    cov[R, U; law] = 0 ∧ cov[R, V; law] = 0 ∧ δ * (1 - δ) - d ≤ cov[R, R; law] := by
  intro d δ U V R
  let X := sparseProbeScalarBridgeIncrement s₀ t₀
  let a := sparseProbeBridgeBinRegressionOne d δ
  let b := sparseProbeBridgeBinRegressionTwo d δ
  have hd₀ : 0 ≤ d := sub_nonneg.mpr (show (s₀ : ℝ) ≤ (s₁ : ℝ) from hs)
  have hd : 0 < 1 - 2 * d := by dsimp only [d]; linarith only [hSmall]
  have hδ : d ≤ δ := by dsimp only [d, δ]; linarith only [show (s₁ : ℝ) ≤ (t₀ : ℝ) from hst]
  have hδ₁ : δ + d ≤ 1 := by dsimp only [d, δ]; linarith only [s₀.property.1, t₁.property.2, hSize]
  obtain ⟨hXX, hUU, hVV, hUV, hXU, hXV⟩ := sparseProbe_bridgeBinCovariances s₀ s₁ t₀ t₁ hs hst ht hSize
  change cov[X, X; law] = δ * (1 - δ) at hXX
  change cov[U, U; law] = d * (1 - d) at hUU
  change cov[V, V; law] = d * (1 - d) at hVV
  change cov[U, V; law] = -d ^ 2 at hUV
  change cov[X, U; law] = d * (1 - δ) at hXU
  change cov[X, V; law] = -δ * d at hXV
  have hX : MemLp X 2 law := sparseProbeScalarBridgeIncrement_memLp s₀ t₀
  have hU : MemLp U 2 law := sparseProbeScalarBridgeIncrement_memLp s₀ s₁
  have hV : MemLp V 2 law := sparseProbeScalarBridgeIncrement_memLp t₀ t₁
  have haU : MemLp (fun p ↦ a * U p) 2 law := hU.const_mul a
  have hbV : MemLp (fun p ↦ b * V p) 2 law := hV.const_mul b
  have hR : MemLp R 2 law := (hX.sub haU).sub hbV
  have hLeft (Y : Noise → ℝ) (hY : MemLp Y 2 law) :
      cov[R, Y; law] = cov[X, Y; law] - a * cov[U, Y; law] - b * cov[V, Y; law] := by
    change cov[(X - (fun p ↦ a * U p)) - (fun p ↦ b * V p), Y; law] = _
    rw [covariance_sub_left (hX.sub haU) hbV hY, covariance_sub_left hX haU hY,
      covariance_const_mul_left, covariance_const_mul_left]
  have hRU : cov[R, U; law] = 0 := by
    rw [hLeft U hU, covariance_comm V U, hXU, hUU, hUV]
    dsimp only [a, b, sparseProbeBridgeBinRegressionOne, sparseProbeBridgeBinRegressionTwo]
    rw [sub_sub, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, sub_eq_zero, eq_div_iff hd.ne']
    ring
  have hRV : cov[R, V; law] = 0 := by
    rw [hLeft V hV, hXV, hUV, hVV]
    dsimp only [a, b, sparseProbeBridgeBinRegressionOne, sparseProbeBridgeBinRegressionTwo]
    rw [sub_sub, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, sub_eq_zero, eq_div_iff hd.ne']
    ring
  refine ⟨hRU, hRV, ?_⟩
  have hRight : cov[R, R; law] = cov[R, X; law] := by
    change cov[R, (X - (fun p ↦ a * U p)) - (fun p ↦ b * V p); law] = _
    rw [covariance_sub_right hR (hX.sub haU) hbV, covariance_sub_right hR hX haU,
      covariance_const_mul_right, covariance_const_mul_right, hRU, hRV, mul_zero, mul_zero, sub_zero, sub_zero]
  rw [hRight, hLeft X hX, hXX, covariance_comm U X, covariance_comm V X, hXU, hXV]
  have ha : 0 ≤ a := div_nonneg (by linarith only [hδ₁]) hd.le
  have hb : b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδ) hd.le
  have hab : a - b = 1 := by
    dsimp only [a, b, sparseProbeBridgeBinRegressionOne, sparseProbeBridgeBinRegressionTwo]
    rw [← sub_div, show 1 - δ - d - (d - δ) = 1 - 2 * d by ring, div_self hd.ne']
  have hδ₀ : 0 ≤ δ := hd₀.trans hδ
  have hδ₂ : δ ≤ 1 := by linarith only [hδ₁, hd₀]
  have hA := mul_le_mul_of_nonneg_left (show d * (1 - δ) ≤ d by nlinarith only [hd₀, hδ₀]) ha
  have hB := mul_le_mul_of_nonneg_left (show δ * d ≤ d by nlinarith only [hδ₂, hd₀]) (neg_nonneg.mpr hb)
  have hSum := congrArg (fun x : ℝ ↦ x * d) hab
  nlinarith only [hA, hB, hSum]

set_option maxHeartbeats 1200000 in
/-- The actual Gaussian record of the regression residual and the bin
increments, before taking any conditional probability. -/
theorem sparseProbe_bridgeBinResidual_jointGaussian (s₀ s₁ t₀ t₁ : Time) :
    let R := sparseProbeBridgeBinResidual s₀ s₁ t₀ t₁
    let U := sparseProbeScalarBridgeIncrement s₀ s₁
    let V := sparseProbeScalarBridgeIncrement t₀ t₁
    HasGaussianLaw (fun ω ↦ ((fun _ : Unit ↦ R ω), fun i : Fin 2 ↦ if i = 0 then U ω else V ω)) law := by
  intro R U V
  let ts : Fin 4 → Time := ![s₀, s₁, t₀, t₁]
  let proj (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let d := (s₁ : ℝ) - (s₀ : ℝ)
  let δ := (t₀ : ℝ) - (s₀ : ℝ)
  let A := proj 1 - proj 0
  let B := proj 3 - proj 2
  let D := proj 2 - proj 0 - sparseProbeBridgeBinRegressionOne d δ • A - sparseProbeBridgeBinRegressionTwo d δ • B
  let L := (ContinuousLinearMap.pi (fun _ : Unit ↦ D)).prod
    (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then A else B)
  convert (finite_bridge_gaussian ts).map_fun L using 1
  funext ω
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> rfl

/-- The Gaussian residual is independent of the two endpoint increments. -/
theorem sparseProbe_bridgeBinResidual_indepFun (s₀ s₁ t₀ t₁ : Time)
    (hs : s₀ ≤ s₁) (hst : s₁ ≤ t₀) (ht : t₀ ≤ t₁)
    (hSize : (s₁ : ℝ) - (s₀ : ℝ) = (t₁ : ℝ) - (t₀ : ℝ))
    (hSmall : (s₁ : ℝ) - (s₀ : ℝ) < 1 / 2) :
    IndepFun (sparseProbeBridgeBinResidual s₀ s₁ t₀ t₁)
      (fun ω (i : Fin 2) ↦ if i = 0 then sparseProbeScalarBridgeIncrement s₀ s₁ ω
        else sparseProbeScalarBridgeIncrement t₀ t₁ ω) law := by
  obtain ⟨hU, hV, _⟩ := sparseProbe_bridgeBinResidual_covariance s₀ s₁ t₀ t₁ hs hst ht hSize hSmall
  have h := (sparseProbe_bridgeBinResidual_jointGaussian s₀ s₁ t₀ t₁).indepFun_of_covariance_eval
    (fun (_ : Unit) (i : Fin 2) ↦ by
      fin_cases i
      · exact hU
      · exact hV)
  exact h.comp (measurable_pi_apply ()) measurable_id

private theorem integral_sparseProbeScalarBridgeIncrement (s t : Time) :
    (∫ ω, sparseProbeScalarBridgeIncrement s t ω ∂law) = 0 := by
  unfold sparseProbeScalarBridgeIncrement
  rw [integral_sub (bridge_eval_law t).hasGaussianLaw.integrable (bridge_eval_law s).hasGaussianLaw.integrable,
    (bridge_eval_law t).integral_eq, (bridge_eval_law s).integral_eq, integral_id_gaussianReal,
    integral_id_gaussianReal, sub_zero]

/-- The same-arm regression residual is centered Gaussian under the actual
scalar Brownian bridge. Its variance is the covariance bounded above. -/
theorem sparseProbe_bridgeBinResidual_hasLaw (s₀ s₁ t₀ t₁ : Time) :
    let R := sparseProbeBridgeBinResidual s₀ s₁ t₀ t₁
    HasLaw R (gaussianReal 0 (Real.toNNReal (cov[R, R; law]))) law := by
  intro R
  have hG : HasGaussianLaw R law := (sparseProbe_bridgeBinResidual_jointGaussian s₀ s₁ t₀ t₁).fst.eval ()
  let d := (s₁ : ℝ) - (s₀ : ℝ)
  let δ := (t₀ : ℝ) - (s₀ : ℝ)
  let X := sparseProbeScalarBridgeIncrement s₀ t₀
  let U := sparseProbeScalarBridgeIncrement s₀ s₁
  let V := sparseProbeScalarBridgeIncrement t₀ t₁
  let a := sparseProbeBridgeBinRegressionOne d δ
  let b := sparseProbeBridgeBinRegressionTwo d δ
  have hX : Integrable X law := (sparseProbeScalarBridgeIncrement_memLp s₀ t₀).integrable (by norm_num)
  have hU : Integrable U law := (sparseProbeScalarBridgeIncrement_memLp s₀ s₁).integrable (by norm_num)
  have hV : Integrable V law := (sparseProbeScalarBridgeIncrement_memLp t₀ t₁).integrable (by norm_num)
  have hMean : (∫ ω, R ω ∂law) = 0 := by
    change (∫ ω, (X - (fun p ↦ a * U p)) ω - b * V ω ∂law) = 0
    rw [integral_sub (hX.sub (hU.const_mul a)) (hV.const_mul b)]
    change (∫ ω, X ω - a * U ω ∂law) - (∫ ω, b * V ω ∂law) = 0
    rw [integral_sub hX (hU.const_mul a), integral_const_mul, integral_const_mul]
    simp only [X, U, V, integral_sparseProbeScalarBridgeIncrement, mul_zero, sub_zero]
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hMean, covariance_self hG.aemeasurable]

/-- The centered pin-to-pin fluctuation at an internal time of a bin. -/
def sparseProbeScalarBridgeBinFluctuation (u q v : Time) (θ : ℝ) (ω : Noise) : ℝ :=
  bridge ω q - (1 - θ) * bridge ω u - θ * bridge ω v

/-- A centered internal bin fluctuation is uncorrelated with every
evaluation at or outside the bin's two pins. -/
theorem sparseProbe_bridgeBinFluctuation_covariance_eval_eq_zero
    (u q v x : Time) (hU : u ≤ q) (hV : q ≤ v)
    (θ : ℝ) (hq : (q : ℝ) = (1 - θ) * (u : ℝ) + θ * (v : ℝ))
    (hOut : x ≤ u ∨ v ≤ x) :
    cov[sparseProbeScalarBridgeBinFluctuation u q v θ, fun ω ↦ bridge ω x; law] = 0 := by
  let B (t : Time) (ω : Noise) := bridge ω t
  have hL (t : Time) : MemLp (B t) 2 law := (bridge_eval_law t).hasGaussianLaw.memLp_two
  change cov[(B q - (fun ω ↦ (1 - θ) * B u ω)) - (fun ω ↦ θ * B v ω), B x; law] = 0
  rw [covariance_sub_left ((hL q).sub ((hL u).const_mul (1 - θ))) ((hL v).const_mul θ) (hL x),
    covariance_sub_left (hL q) ((hL u).const_mul (1 - θ)) (hL x), covariance_const_mul_left,
    covariance_const_mul_left]
  simp only [B, bridge_covariance]
  rcases hOut with hx | hx
  · have hxu : (x : ℝ) ≤ (u : ℝ) := hx
    have hxq : (x : ℝ) ≤ (q : ℝ) := hx.trans hU
    have hxv : (x : ℝ) ≤ (v : ℝ) := hx.trans (hU.trans hV)
    rw [min_eq_right hxu, min_eq_right hxq, min_eq_right hxv, hq]
    ring
  · have hvx : (v : ℝ) ≤ (x : ℝ) := hx
    have hqx : (q : ℝ) ≤ (x : ℝ) := hV.trans hx
    have hux : (u : ℝ) ≤ (x : ℝ) := hU.trans (hV.trans hx)
    rw [min_eq_left hvx, min_eq_left hqx, min_eq_left hux, hq]
    ring

end
end BoseEinstein
