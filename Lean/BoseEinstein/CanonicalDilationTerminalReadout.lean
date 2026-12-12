import BoseEinstein.CanonicalDilationPartition
import BoseEinstein.CanonicalTerminalScaledShortCycleBound
import BoseEinstein.CanonicalDeletionTerminalCube
import BoseEinstein.CanonicalDilationTerminalRectangles

/-! # Exact dilation of the terminal-position and permutation law -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped Classical ENNReal
open private interactionKernel_canonicalDilation map_endpointVolume_canonicalDilationEndpoints from
  BoseEinstein.CanonicalDilationPartition

noncomputable section

private theorem lintegral_fixedPermutationLoopMeasure_endpoints (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 < t) (σ : Equiv.Perm (Fin b.particles))
    (F : LabelledEndpoints b → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p.1 ∂fixedPermutationLoopMeasure b v t σ) =
      ∫⁻ p, F p * ENNReal.ofReal (permutationLoopPair b v t σ p) ∂EndpointVolume b := by
  let K := bridgeEndpointKernel b t (interactionPathWeight b v t)
  let R := loopBranchReference b
  have hM : Measurable (fun p : LoopPathSample b ↦ F p.1) := hF.comp measurable_fst
  obtain ⟨C, hC, h⟩ := bridgeEndpointKernel_bounded b ht (interactionPathWeight_le_one b v ht.le)
  rw [fixedPermutationLoopMeasure, lintegral_withDensity_eq_lintegral_mul _
    (measurable_loopSampleWeight b v t σ) hM]
  calc
    _ = ∫⁻ p, ∫⁻ r : LoopBranch b × LoopBranch b,
        loopSampleWeight b v t σ (p, r) * F p ∂(R.prod R) ∂EndpointVolume b :=
      lintegral_prod _ ((measurable_loopSampleWeight b v t σ).mul hM).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro p
      let q := (p.1, relabelConfiguration b σ p.2)
      have hW : Measurable (fun r : LoopBranch b × LoopBranch b ↦
          loopBranchWeight b v t p r.1 * loopBranchWeight b v t q r.2) :=
        ((measurable_loopBranchWeight_at b v t p).comp measurable_fst).mul
          ((measurable_loopBranchWeight_at b v t q).comp measurable_snd)
      change (∫⁻ r : LoopBranch b × LoopBranch b,
        (loopBranchWeight b v t p r.1 * loopBranchWeight b v t q r.2) * F p ∂(R.prod R)) =
        F p * ENNReal.ofReal ((K p).toReal * (K q).toReal)
      rw [lintegral_mul_const _ hW, lintegral_prod_mul
        (measurable_loopBranchWeight_at b v t p).aemeasurable
        (measurable_loopBranchWeight_at b v t q).aemeasurable,
        lintegral_loopBranchWeight, lintegral_loopBranchWeight,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ((h p).trans_lt (lt_top_iff_ne_top.mpr hC)).ne,
        ENNReal.ofReal_toReal ((h q).trans_lt (lt_top_iff_ne_top.mpr hC)).ne, mul_comm]

private theorem permutationLoopPair_canonicalDilation (b : Box) (v : Interaction) (s : SideLength)
    {t : ℝ} (ht : 0 < t) (σ : Equiv.Perm (Fin b.particles)) (p : LabelledEndpoints b) :
    permutationLoopPair (canonicalDilationBox b s) (v.canonicalDilation s (canonicalKineticDilationAmplitude s))
      (s.val ^ 2 * t) σ (canonicalDilationEndpoints b s p) =
      (s.val⁻¹ ^ Fintype.card (Direction b)) ^ 2 * permutationLoopPair b v t σ p := by
  let B := canonicalDilationBox b s
  unfold permutationLoopPair
  rw [interactionKernel_canonicalDilation b v s ht p,
    show ((canonicalDilationEndpoints b s p).1, relabelConfiguration B σ (canonicalDilationEndpoints b s p).2) =
      canonicalDilationEndpoints b s (p.1, relabelConfiguration b σ p.2) by
        apply Prod.ext
        · rfl
        · funext i
          simp only [relabelConfiguration_apply, canonicalDilationEndpoints, canonicalDilationConfiguration],
    interactionKernel_canonicalDilation b v s ht]
  ring

private theorem lintegral_permutationLoopPair_canonicalDilation (b : Box) (v : Interaction) (s : SideLength)
    {t : ℝ} (ht : 0 < t) (σ : Equiv.Perm (Fin b.particles))
    (F : LabelledEndpoints (canonicalDilationBox b s) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p * ENNReal.ofReal (permutationLoopPair (canonicalDilationBox b s)
      (v.canonicalDilation s (canonicalKineticDilationAmplitude s)) (s.val ^ 2 * t) σ p)
      ∂EndpointVolume (canonicalDilationBox b s)) =
      ∫⁻ p, F (canonicalDilationEndpoints b s p) * ENNReal.ofReal (permutationLoopPair b v t σ p) ∂EndpointVolume b := by
  let B := canonicalDilationBox b s
  let w := v.canonicalDilation s (canonicalKineticDilationAmplitude s)
  let X (p : LabelledEndpoints B) := F p * ENNReal.ofReal (permutationLoopPair B w (s.val ^ 2 * t) σ p)
  let f := canonicalDilationEndpoints b s
  let κ := ((ENNReal.ofReal s.val⁻¹) ^ Fintype.card (Direction b)) ^ 2
  have hX : Measurable X := hF.mul (((measurable_interactionKernel B w _).mul
    ((measurable_interactionKernel B w _).comp
      (measurable_fst.prodMk ((relabelConfiguration B σ).measurable.comp measurable_snd)))).ennreal_ofReal)
  have hf : Measurable f := (continuous_canonicalDilationConfiguration b s).measurable.prodMap
    (continuous_canonicalDilationConfiguration b s).measurable
  have h := lintegral_map (μ := EndpointVolume b) hX hf
  rw [show (EndpointVolume b).map f = κ • EndpointVolume B from map_endpointVolume_canonicalDilationEndpoints b s,
    lintegral_smul_measure, smul_eq_mul] at h
  have hPoint (p : LabelledEndpoints b) : X (f p) =
      κ * (F (f p) * ENNReal.ofReal (permutationLoopPair b v t σ p)) := by
    change F (f p) * ENNReal.ofReal (permutationLoopPair B w (s.val ^ 2 * t) σ (f p)) = _
    rw [permutationLoopPair_canonicalDilation b v s ht σ p, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow (pow_nonneg (inv_nonneg.mpr s.property.le) _),
      ENNReal.ofReal_pow (inv_nonneg.mpr s.property.le)]
    exact mul_left_comm _ _ _
  have hK₀ : κ ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (inv_pos.mpr s.property)).ne')
  have hKTop : κ ≠ ∞ := ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  apply (ENNReal.mul_left_inj hK₀ hKTop).mp
  have hExact : κ * (∫⁻ p, X p ∂EndpointVolume B) =
      κ * ∫⁻ p, F (f p) * ENNReal.ofReal (permutationLoopPair b v t σ p) ∂EndpointVolume b :=
    h.trans (by simp_rw [hPoint]; rw [lintegral_const_mul' _ _ hKTop])
  exact (mul_comm _ _).trans (hExact.trans (mul_comm _ _))

/-- Kernel and volume factors cancel for every nonnegative measured test
of the two cuts and the closing permutation. -/
theorem lintegral_canonicalLoopMeasure_canonicalDilation_endpoints (b : Box) (v : Interaction)
    (T : Temperature) (s : SideLength)
    (F : Equiv.Perm (Fin b.particles) → LabelledEndpoints (canonicalDilationBox b s) → ℝ≥0∞)
    (hF : ∀ σ, Measurable (F σ)) :
    let B := canonicalDilationBox b s
    let A := canonicalKineticDilationAmplitude s
    let w := v.canonicalDilation s A
    let τ : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
    (∫⁻ p : CanonicalLoopSample B, F p.1 p.2.1 ∂canonicalLoopMeasure B w τ) =
      ∫⁻ p : CanonicalLoopSample b, F p.1 (canonicalDilationEndpoints b s p.2.1) ∂canonicalLoopMeasure b v T := by
  intro B A w τ
  let f := canonicalDilationEndpoints b s
  have hf : Measurable f := (continuous_canonicalDilationConfiguration b s).measurable.prodMap
    (continuous_canonicalDilationConfiguration b s).measurable
  have hT : τ.val⁻¹ / 2 = s.val ^ 2 * (T.val⁻¹ / 2) := by
    unfold τ A canonicalKineticDilationAmplitude
    simp only [mul_inv, inv_inv]
    ring
  have hm₁ : Measurable (fun p : CanonicalLoopSample B ↦ F p.1 p.2.1) :=
    measurable_from_prod_countable_right fun σ ↦ (hF σ).comp measurable_fst
  have hm₂ : Measurable (fun p : CanonicalLoopSample b ↦ F p.1 (f p.2.1)) :=
    measurable_from_prod_countable_right fun σ ↦ ((hF σ).comp hf).comp measurable_fst
  rw [canonicalLoopMeasure, canonicalLoopMeasure, lintegral_smul_measure, lintegral_smul_measure]
  rw [show interactionPartitionFunction B w τ = interactionPartitionFunction b v T from
    interactionPartitionFunction_canonicalDilation b v T s]
  unfold permutationLoopMeasure
  rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_finsetSum_measure, lintegral_finsetSum_measure]
  congr 2
  apply Finset.sum_congr rfl
  intro σ _
  have hM₁ : Measurable (fun p : LoopPathSample B ↦ (σ, p)) := measurable_const.prodMk measurable_id
  have hM₂ : Measurable (fun p : LoopPathSample b ↦ (σ, p)) := measurable_const.prodMk measurable_id
  rw [lintegral_map hm₁ hM₁, lintegral_map hm₂ hM₂]
  change (∫⁻ p : LoopPathSample B, F σ p.1 ∂fixedPermutationLoopMeasure B w (τ.val⁻¹ / 2) σ) =
    ∫⁻ p : LoopPathSample b, F σ (f p.1) ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ
  rw [lintegral_fixedPermutationLoopMeasure_endpoints B w (half_pos (inv_pos.mpr τ.property)) σ _ (hF σ),
    lintegral_fixedPermutationLoopMeasure_endpoints b v (half_pos (inv_pos.mpr T.property)) σ
      (fun e ↦ F σ (f e)) ((hF σ).comp hf), hT]
  exact lintegral_permutationLoopPair_canonicalDilation b v s (half_pos (inv_pos.mpr T.property)) σ _ (hF σ)

private def terminalEndpointCount (b : Box) (Q : Set (Torus b.side))
    (test : Fin b.particles → Set (Equiv.Perm (Fin b.particles))) (σ : Equiv.Perm (Fin b.particles))
    (p : LabelledEndpoints b) : ℝ :=
  ∑ j, if p.2 j ∈ Q ∧ σ ∈ test j then 1 else 0

private theorem measurable_terminalEndpointCount (b : Box) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    (test : Fin b.particles → Set (Equiv.Perm (Fin b.particles))) (σ : Equiv.Perm (Fin b.particles)) :
    Measurable (terminalEndpointCount b Q test σ) := by
  unfold terminalEndpointCount
  exact Finset.measurable_fun_sum _ fun j _ ↦ Measurable.ite
    (((measurable_pi_apply j).comp measurable_snd) hQ |>.inter (MeasurableSet.const _))
    measurable_const measurable_const

private theorem terminalEndpointCount_eq (b : Box) (Q : Set (Torus b.side))
    (test : Fin b.particles → Set (Equiv.Perm (Fin b.particles))) (p : CanonicalLoopSample b) :
    terminalEndpointCount b Q test p.1 p.2.1 = canonicalTerminalCount b Q test p := by
  unfold terminalEndpointCount canonicalTerminalCount
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [indicator_apply]
  rfl

/-- All permutation-selected terminal count deviations are invariant under
the spatial change of units when the corresponding normalizer is used. -/
theorem integral_abs_canonicalTerminalCount_canonicalDilation (b : Box) (v : Interaction)
    (T : Temperature) (s : SideLength) (hZ : 0 < interactionPartitionFunction b v T)
    {Q : Set (Torus (canonicalDilationSide b.side s))} (hQ : MeasurableSet Q)
    (test : Fin b.particles → Set (Equiv.Perm (Fin b.particles))) (V target : ℝ) :
    let B := canonicalDilationBox b s
    let A := canonicalKineticDilationAmplitude s
    let w := v.canonicalDilation s A
    let τ : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
    (∫ p, |canonicalTerminalCount B Q test p / V - target| ∂canonicalLoopMeasure B w τ) =
      ∫ p, |canonicalTerminalCount b (canonicalDilationTorus b.side s ⁻¹' Q) test p / V - target|
        ∂canonicalLoopMeasure b v T := by
  intro B A w τ
  let f := canonicalDilationEndpoints b s
  let K := canonicalDilationTorus b.side s ⁻¹' Q
  let F (σ : Equiv.Perm (Fin b.particles)) (p : LabelledEndpoints B) : ℝ≥0∞ :=
    ENNReal.ofReal |terminalEndpointCount B Q test σ p / V - target|
  have hF (σ : Equiv.Perm (Fin b.particles)) : Measurable (F σ) :=
    (((measurable_terminalEndpointCount B hQ test σ).div_const _).sub_const _).abs.ennreal_ofReal
  have hL := lintegral_canonicalLoopMeasure_canonicalDilation_endpoints b v T s F hF
  have h₁ (p : CanonicalLoopSample B) : F p.1 p.2.1 =
      ENNReal.ofReal |canonicalTerminalCount B Q test p / V - target| := by
    dsimp only [F]
    rw [terminalEndpointCount_eq]
  have h₂ (p : CanonicalLoopSample b) : F p.1 (f p.2.1) =
      ENNReal.ofReal |canonicalTerminalCount b K test p / V - target| := by
    dsimp only [F]
    rw [← terminalEndpointCount_eq]
    rfl
  have hPos : 0 < interactionPartitionFunction B w τ :=
    (interactionPartitionFunction_canonicalDilation b v T s).symm ▸ hZ
  have : IsProbabilityMeasure (canonicalLoopMeasure B w τ) := isProbabilityMeasure_canonicalLoopMeasure B w τ hPos
  have : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have hK : MeasurableSet K := (measurableEmbedding_canonicalDilationTorus b.side s).measurable hQ
  have hInt₁ := (((canonicalTerminalCount_integrable B Q hQ test (canonicalLoopMeasure B w τ)).div_const V).sub
    (integrable_const target)).abs
  have hInt₂ := (((canonicalTerminalCount_integrable b K hK test (canonicalLoopMeasure b v T)).div_const V).sub
    (integrable_const target)).abs
  dsimp only [B, A, w, τ, f] at h₁ h₂ hL
  simp_rw [h₁, h₂] at hL
  change Integrable (fun p ↦ |canonicalTerminalCount B Q test p / V - target|) (canonicalLoopMeasure B w τ) at hInt₁
  change Integrable (fun p ↦ |canonicalTerminalCount b K test p / V - target|) (canonicalLoopMeasure b v T) at hInt₂
  change (∫⁻ p, ENNReal.ofReal |canonicalTerminalCount B Q test p / V - target| ∂canonicalLoopMeasure B w τ) =
    ∫⁻ p, ENNReal.ofReal |canonicalTerminalCount b K test p / V - target| ∂canonicalLoopMeasure b v T at hL
  rw [← ofReal_integral_eq_lintegral_ofReal hInt₁ (Eventually.of_forall fun _ ↦ abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hInt₂ (Eventually.of_forall fun _ ↦ abs_nonneg _)] at hL
  have h := congrArg ENNReal.toReal hL
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)] using h

theorem torusTerminalCubeWidth_canonicalDilation (L s : SideLength) (m n : ℕ) (w : ℝ) :
    torusTerminalCubeWidth (canonicalDilationSide L s) m n w = s.val * torusTerminalCubeWidth L m n w := by
  unfold torusTerminalCubeWidth torusMeshWidth canonicalDilationSide
  dsimp only
  ring

/-- The physical normalization `ρ |Q|` agrees with the exact volume of
the same rounded terminal cube in density units. -/
theorem integral_abs_canonicalTerminalCount_densityDilation_cube (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {ρ : ℝ} (hρ : 0 < ρ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (site : Fin 3 → Fin m) (cell : Fin 3 → Fin n) {w : ℝ} (hw : 0 ≤ w) (hw₁ : w < 1 / 2)
    (test : Fin b.particles → Set (Equiv.Perm (Fin b.particles))) (target : ℝ) :
    let B := scaledBox hρ b
    let Q := torusTerminalCube b.side site w cell
    let Q' := torusTerminalCube B.side site w cell
    (∫ p, |canonicalTerminalCount B Q' test p / (volume : Measure (Torus B.side)).real Q' - target|
      ∂canonicalLoopMeasure B (v.densityDilation hρ) (densityDilationTemperature hρ T)) =
    ∫ p, |canonicalTerminalCount b Q test p / (ρ * (volume : Measure (Torus b.side)).real Q) - target|
      ∂canonicalLoopMeasure b v T := by
  intro B Q Q'
  let s := densityDilationScale hρ
  let A := canonicalKineticDilationAmplitude s
  let τ : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
  have hS : s.val ^ 3 = ρ := by
    change (densityLength ρ)⁻¹ ^ 3 = ρ
    rw [inv_pow, densityLength_cube hρ, inv_inv]
  have hT : densityDilationTemperature hρ T = τ := Subtype.ext (densityDilationTemperature_val hρ T)
  have hVol (L : SideLength) :
      (volume : Measure (Torus L)).real (torusTerminalCube L site w cell) = torusTerminalCubeWidth L m n w ^ 3 := by
    rw [measureReal_def, volume_torusTerminalCube L hm hn site cell hw hw₁.le,
      ENNReal.toReal_ofReal (pow_nonneg (torusTerminalCubeWidth_pos L hm hn hw₁).le _)]
  have hV : (volume : Measure (Torus (canonicalDilationSide b.side s))).real
      (torusTerminalCube (canonicalDilationSide b.side s) site w cell) =
      ρ * (volume : Measure (Torus b.side)).real Q := by
    rw [hVol, torusTerminalCubeWidth_canonicalDilation, mul_pow, hS]
    unfold Q
    rw [hVol]
  have hRead := integral_abs_canonicalTerminalCount_canonicalDilation b v T s hZ
    (measurableSet_torusTerminalCube (canonicalDilationSide b.side s) site w cell) test
    (ρ * (volume : Measure (Torus b.side)).real Q) target
  dsimp only at hRead
  rw [preimage_torusTerminalCube_canonicalDilation] at hRead
  conv_lhs at hRead => rw [← hV]
  let read (L : SideLength) (T' : Temperature) :=
    let B' : Box := ⟨b.particles, L⟩
    let U := torusTerminalCube L site w cell
    ∫ p, |canonicalTerminalCount B' U test p / (volume : Measure (Torus L)).real U - target|
      ∂canonicalLoopMeasure B' (v.densityDilation hρ) T'
  change read B.side (densityDilationTemperature hρ T) = _
  rw [← show canonicalDilationSide b.side s = B.side from congrArg Box.side (canonicalDilationBox_density b hρ), hT]
  exact hRead

end
end BoseEinstein
