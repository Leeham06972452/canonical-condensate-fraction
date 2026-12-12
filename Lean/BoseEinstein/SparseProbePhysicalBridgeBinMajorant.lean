import BoseEinstein.SparseProbeBridgeBinGaussianMeasure

/-! Anchor-independent Gaussian majorant for a physical scalar proposal segment. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere.Wiener
open scoped NNReal ENNReal

noncomputable section

open private sparseProbeBridgeSingleBinSlope measurable_sparseProbeBridgeSingleBinResidual
  from BoseEinstein.SparseProbeBridgeSingleBinRegression
open private measurable_sparseProbeScalarBridgeIncrement from BoseEinstein.SparseProbeBridgeBinFactorization

/-- The physical bin record keeps its initial coordinate, total
increment, and internal pinned fluctuation. -/
def sparseProbePhysicalScalarBinRecord (s t : Time) (hst : s ≤ t)
    (u v σ : ℝ) (ω : Noise) : (ℝ × ℝ) × C(Time, ℝ) :=
  (((1 - (s : ℝ)) * u + (s : ℝ) * v + σ * bridge ω s,
      ((t : ℝ) - (s : ℝ)) * (v - u) + σ * sparseProbeScalarBridgeIncrement s t ω),
    σ • sparseProbeBridgeBinShape s t hst ω)

/-- Exact physical segment from the scalar record. -/
theorem sparseProbePhysicalScalarBinRecord_read (s t : Time) (hst : s ≤ t)
    (u v σ : ℝ) (ω : Noise) (q : Time) :
    let p := sparseProbePhysicalScalarBinRecord s t hst u v σ ω
    let z := sparseProbeBridgeBinTime s t hst q
    (1 - (z : ℝ)) * u + (z : ℝ) * v + σ * bridge ω z = p.1.1 + (q : ℝ) * p.1.2 + p.2 q := by
  intro p z
  simp only [p, sparseProbePhysicalScalarBinRecord, ContinuousMap.smul_apply, smul_eq_mul,
    sparseProbeBridgeBinShape_apply, sparseProbeScalarBridgeBinFluctuation, sparseProbeScalarBridgeIncrement]
  change (1 - ((1 - (q : ℝ)) * (s : ℝ) + (q : ℝ) * (t : ℝ))) * u +
      ((1 - (q : ℝ)) * (s : ℝ) + (q : ℝ) * (t : ℝ)) * v + σ * bridge ω z = _
  ring

/-- Law of the actual physical bin record, in regression coordinates. -/
theorem sparseProbePhysicalScalarBinRecord_law (s t : Time) (hst : s ≤ t)
    (hs : (s : ℝ) < 1) (hd : (t : ℝ) - (s : ℝ) < 1) (u v σ : ℝ) :
    let d := (t : ℝ) - (s : ℝ)
    let m := (1 - (s : ℝ)) * u + (s : ℝ) * v
    let a := d * (v - u)
    let V := (NNReal.mk (σ ^ 2) (sq_nonneg _)) *
      Real.toNNReal ((s : ℝ) * (1 - (t : ℝ)) / (1 - d))
    let D := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (d * (1 - d))
    law.map (sparseProbePhysicalScalarBinRecord s t hst u v σ) =
      (sparseProbeRegressionGaussianMeasure m (sparseProbeBridgeSingleBinSlope s t) a V D).prod
        (bridgeLaw.map (fun β ↦ (σ * Real.sqrt d) • β)) := by
  intro d m a V D
  let R (ω : Noise) := ((sparseProbeBridgeSingleBinResidual s t ω, sparseProbeScalarBridgeIncrement s t ω),
    sparseProbeBridgeBinShape s t hst ω)
  let K (p : (ℝ × ℝ) × C(Time, ℝ)) := ((σ * p.1.1, a + σ * p.1.2), σ • p.2)
  let P (p : (ℝ × ℝ) × C(Time, ℝ)) := ((m - sparseProbeBridgeSingleBinSlope s t * (p.1.2 - a) + p.1.1, p.1.2), p.2)
  have hR : Measurable R :=
    ((measurable_sparseProbeBridgeSingleBinResidual s t).prodMk (measurable_sparseProbeScalarBridgeIncrement s t)).prodMk
      (measurable_sparseProbeBridgeBinShape s t hst)
  have hK : Measurable K := by unfold K; fun_prop
  have hP : Measurable P := by unfold P; fun_prop
  have hEq : sparseProbePhysicalScalarBinRecord s t hst u v σ = P ∘ K ∘ R := by
    funext ω
    apply Prod.ext
    · apply Prod.ext
      · change m + σ * bridge ω s = _
        unfold P K R sparseProbeBridgeSingleBinResidual
        dsimp
        ring
      · rfl
    · rfl
  rw [hEq, ← Measure.map_map hP (hK.comp hR), ← Measure.map_map hK hR]
  unfold R
  rw [sparseProbeBridgeBin_noise_factorization s t hst hs hd]
  let F (r : ℝ) := σ * r
  let G (z : ℝ) := a + σ * z
  let S (w : C(Time, ℝ)) := σ • w
  let J (p : ℝ × ℝ) := (m - sparseProbeBridgeSingleBinSlope s t * (p.2 - a) + p.1, p.2)
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hS : Measurable S := by unfold S; fun_prop
  have hJ : Measurable J := by unfold J; fun_prop
  have hFn : (gaussianReal 0 (Real.toNNReal ((s : ℝ) * (1 - (t : ℝ)) / (1 - d)))).map F =
      gaussianReal 0 V := by
    unfold F V
    rw [gaussianReal_map_const_mul, mul_zero]
  have hGn : (gaussianReal 0 (Real.toNNReal (d * (1 - d)))).map G = gaussianReal a D := by
    unfold G D
    have hf : Measurable (fun x : ℝ ↦ a + x) := by fun_prop
    rw [show (fun z : ℝ ↦ a + σ * z) = (fun x : ℝ ↦ a + x) ∘ F by rfl,
      ← Measure.map_map hf hF, show F = (fun r : ℝ ↦ σ * r) by rfl,
      gaussianReal_map_const_mul, mul_zero, gaussianReal_map_const_add, zero_add]
  have hSn : (bridgeLaw.map (fun β ↦ Real.sqrt d • β)).map S =
      bridgeLaw.map (fun β ↦ (σ * Real.sqrt d) • β) := by
    rw [Measure.map_map hS (by fun_prop)]
    congr 1
    funext β
    exact smul_smul _ _ _
  have hKE : K = Prod.map (Prod.map F G) S := rfl
  have hPE : P = Prod.map J id := rfl
  rw [hKE, hPE,
    ← Measure.map_prod_map _ _ (hF.prodMap hG) hS,
    ← Measure.map_prod_map _ _ hF hG, hFn, hGn, hSn,
    ← Measure.map_prod_map _ _ hJ measurable_id, Measure.map_id]
  rfl

/-- For a short physical bin, the complete record is dominated by a
reference law with independent start, increment, and internal shape. -/
theorem sparseProbePhysicalScalarBinRecord_le (s t : Time) (hst : s ≤ t)
    (hs : (s : ℝ) < 1) (hd : (t : ℝ) - (s : ℝ) < 1) (u v σ m₀ : ℝ) :
    let d := (t : ℝ) - (s : ℝ)
    let m := (1 - (s : ℝ)) * u + (s : ℝ) * v
    let a := d * (v - u)
    let c := sparseProbeBridgeSingleBinSlope s t
    let V := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal ((s : ℝ) * (1 - (t : ℝ)) / (1 - d))
    let D := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (d * (1 - d))
    0 < V → 0 < D → c ^ 2 * (8 * (D : ℝ)) ≤ (V : ℝ) →
    law.map (sparseProbePhysicalScalarBinRecord s t hst u v σ) ≤
      ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp ((m - m₀ + c * a) ^ 2 / V + a ^ 2 / (2 * D))) •
        ((gaussianReal m₀ (2 * V)).prod (gaussianReal 0 (4 * D))).prod
          (bridgeLaw.map (fun β ↦ (σ * Real.sqrt d) • β)) := by
  intro d m a c V D hV hD hSmall
  rw [sparseProbePhysicalScalarBinRecord_law s t hst hs hd u v σ]
  rw [← Measure.prod_smul_left]
  exact Measure.prod_mono (sparseProbeRegressionGaussianMeasure_le m m₀ c a hV hD hSmall) le_rfl

end
end BoseEinstein
