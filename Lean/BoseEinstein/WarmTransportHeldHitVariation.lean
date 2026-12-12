import BoseEinstein.WarmTransportKernelWeightTV
import BoseEinstein.DeletionTransportRetainedRemainderLaw
import BoseEinstein.DeletionTransportGibbsCoordinateMarginal

/-! The effect of the terminal hit on the law of the surviving positions. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

set_option maxHeartbeats 1800000

variable {I X Y : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X] [MeasurableSpace Y]

omit [Fintype I] [DecidableEq I] in
/-- Randomly assigning the surviving names is a Markov readout and
contracts total variation of the projected position laws. -/
theorem deletionMarkovReadout_totalVariation_le
    (K : Kernel X Y) [IsMarkovKernel K] (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ((K ∘ₘ P).toSignedMeasure - (K ∘ₘ Q).toSignedMeasure).totalVariation univ ≤
      (P.toSignedMeasure - Q.toSignedMeasure).totalVariation univ := by
  let Δ := P.toSignedMeasure - Q.toSignedMeasure
  let A := Δ.toJordanDecomposition.posPart
  let B := Δ.toJordanDecomposition.negPart
  have hDiff : A.toSignedMeasure - B.toSignedMeasure = Δ :=
    Δ.toSignedMeasure_toJordanDecomposition
  have hJoint : P + B = Q + A := by
    have hSign : (P + B).toSignedMeasure = (Q + A).toSignedMeasure := by
      rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
      dsimp only [Δ] at hDiff
      calc
        _ = Q.toSignedMeasure + (P.toSignedMeasure - Q.toSignedMeasure) + B.toSignedMeasure := by abel
        _ = _ := by rw [← hDiff]; abel
    ext S hS
    have he := congrArg (fun W : SignedMeasure X ↦ ENNReal.ofReal (W S)) hSign
    simpa only [Measure.toSignedMeasure_apply_measurable hS, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] using he
  have hBindAdd (μ ν : Measure X) : K ∘ₘ (μ + ν) = (K ∘ₘ μ) + (K ∘ₘ ν) := by
    ext S hS
    rw [Measure.bind_apply hS K.aemeasurable, Measure.add_apply,
      Measure.bind_apply hS K.aemeasurable, Measure.bind_apply hS K.aemeasurable, lintegral_add_measure]
  have hBoundEq : (K ∘ₘ P).toSignedMeasure - (K ∘ₘ Q).toSignedMeasure =
      (K ∘ₘ A).toSignedMeasure - (K ∘ₘ B).toSignedMeasure := by
    have he : (K ∘ₘ (P + B)).toSignedMeasure = (K ∘ₘ (Q + A)).toSignedMeasure := by
      ext S hS
      rw [Measure.toSignedMeasure_apply_measurable hS, Measure.toSignedMeasure_apply_measurable hS, hJoint]
    have hSignedAdd (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
        (K ∘ₘ (μ + ν)).toSignedMeasure = (K ∘ₘ μ).toSignedMeasure + (K ∘ₘ ν).toSignedMeasure := by
      rw [← Measure.toSignedMeasure_add]
      ext S hS
      rw [Measure.toSignedMeasure_apply_measurable hS, Measure.toSignedMeasure_apply_measurable hS, hBindAdd]
    rw [hSignedAdd, hSignedAdd] at he
    calc
      _ = ((K ∘ₘ P).toSignedMeasure + (K ∘ₘ B).toSignedMeasure) -
          (K ∘ₘ Q).toSignedMeasure - (K ∘ₘ B).toSignedMeasure := by abel
      _ = _ := by rw [he]; abel
  have hUniv (μ : Measure X) : (K ∘ₘ μ) univ = μ univ := by
    rw [Measure.bind_apply MeasurableSet.univ K.aemeasurable]
    simp only [measure_univ, lintegral_one]
  rw [hBoundEq, SignedMeasure.totalVariation_eq_variation, sub_eq_add_neg]
  refine (VectorMeasure.variation_add_le univ).trans_eq ?_
  rw [Measure.add_apply]
  simp only [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_neg]
  rw [SignedMeasure.totalVariation_eq_variation (K ∘ₘ A).toSignedMeasure,
    SignedMeasure.totalVariation_eq_variation (K ∘ₘ B).toSignedMeasure,
    Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure, hUniv, hUniv]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- A positive likelihood comparison after deterministic erasure also
applies after a subsequent randomized readout. -/
theorem deletionMarkovReadout_ofDensityVariation_le
    {Z : Type*} [MeasurableSpace Z] (π : Measure X) [IsFiniteMeasure π]
    (φ : X → Z) (hφ : Measurable φ) (K : Kernel Z Y) [IsMarkovKernel K]
    {R : X → ℝ} (hInt : Integrable R π) (hNonneg : 0 ≤ᵐ[π] R) {ε : ℝ≥0∞}
    (hTV : SignedMeasure.totalVariation
      ((π.withDensityᵥ R).map φ - (π.withDensityᵥ (fun _ ↦ (1 : ℝ))).map φ) univ ≤ ε) :
    let Q := π.withDensity (fun u ↦ ENNReal.ofReal (R u))
    let _ : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal hInt.2
    ((K ∘ₘ π.map φ).toSignedMeasure - (K ∘ₘ Q.map φ).toSignedMeasure).totalVariation univ ≤ ε := by
  intro Q hQ
  have hBase : π.withDensityᵥ (fun _ ↦ (1 : ℝ)) = π.toSignedMeasure := by
    rw [← deletion_withDensity_toSignedMeasure (integrable_const (μ := π) (1 : ℝ))
      (Eventually.of_forall fun _ ↦ zero_le_one)]
    simp only [ENNReal.ofReal_one]
    congr 1
    exact withDensity_one
  rw [hBase, ← deletion_withDensity_toSignedMeasure hInt hNonneg,
    ← deletion_toSignedMeasure_map hφ, ← deletion_toSignedMeasure_map hφ] at hTV
  apply (deletionMarkovReadout_totalVariation_le K (π.map φ) (Q.map φ)).trans
  rw [← neg_sub, SignedMeasure.totalVariation_neg]
  exact hTV

private theorem deletionHit_map_fst {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) [SFinite ν] (κ : Kernel Z X) [IsSFiniteKernel κ]
    {U : Set X} (hU : MeasurableSet U) :
    ((ν ⊗ₘ κ).restrict (Prod.snd ⁻¹' U)).map Prod.fst =
      ν.withDensity (fun y ↦ κ y U) := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA),
    withDensity_apply _ hA]
  exact Measure.compProd_apply_prod hA hU

/-- When the hinged coordinate is erased, the exact hit can be replaced by
the ordinary unary mass. The estimate is for the unnormalized hit law, so it
also applies to arbitrarily small terminal probabilities. -/
theorem deletionGibbsHit_readoutVariation_le
    (μ : Measure X) [IsFiniteMeasure μ] (E : Finset (I × I)) (f : I → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad] (i : I) {U : Set X} (hU : MeasurableSet U)
    (hBad : MeasurableSet {z : X × X | bad z.1 z.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    (hNoLoop : ∀ e ∈ E, e.1 ≠ e.2)
    (hf : Integrable (f i) μ) (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f i x) (hf₁ : (∫ x, f i x ∂μ) = 1)
    {M v : ℝ} {d : ℕ} (hM₀ : 0 ≤ M) (hM : ∀ᵐ x ∂μ, f i x ≤ M)
    (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hD : (deletionIncidentEdges E i).card ≤ d) (hSmall : M * ((d : ℝ) * v) < 1)
    (K : Kernel ({j : I // j ≠ i} → X) Y) [IsMarkovKernel K] :
    let ρ := Measure.pi (fun _ : I ↦ μ)
    let W := deletionPositionGibbsWeight E f (fun x y ↦ if bad x y then 0 else 1)
    let π := ρ.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ W u))
    Measurable W → (∀ u, 0 ≤ W u) → Integrable W ρ →
    (hπ : IsProbabilityMeasure π) →
    let _ : IsProbabilityMeasure π := hπ
    let φ := deletionRetainedRemainder (X := X) i
    let A := {u : I → X | u i ∈ U}
    let q := ∫ x in U, f i x ∂μ
    ((K ∘ₘ ((π.restrict A).map φ)).toSignedMeasure -
      q • (K ∘ₘ π.map φ).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (M * ((d : ℝ) * v)) := by
  intro ρ W π hW hW₀ hWI hπ hπ' φ A q
  let θ := Measure.pi (fun _ : {j : I // j ≠ i} ↦ μ)
  let split := deletionSiteSplit (X := X) i
  let F := W ∘ split.symm
  let ext := deletionExteriorMeasure θ μ F
  let κ := deletionExteriorConditional μ F
  let ε := M * ((d : ℝ) * v)
  have hF : Measurable F := hW.comp split.symm.measurable
  have hF₀ (p : ({j : I // j ≠ i} → X) × X) : 0 ≤ F p := hW₀ _
  have hSplit : MeasurePreserving split ρ (θ.prod μ) := measurePreserving_deletionSiteSplit μ i
  have hFI : Integrable F (θ.prod μ) := (hSplit.symm split).integrable_comp_of_integrable hWI
  have hZ : (∫ p, F p ∂(θ.prod μ)) = ∫ u, W u ∂ρ := (hSplit.symm split).integral_comp' W
  have hMap : π.map split = ext ⊗ₘ κ := by
    rw [deletionExteriorMeasure_compProd θ μ hF hF₀ hFI]
    have hPull : (fun z ↦ ENNReal.ofReal (deletionNormalizedDensity (θ.prod μ) F z)) ∘ split =
        (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ W u)) := by
      funext u
      simp only [Function.comp_apply, deletionNormalizedDensity, hZ]
      rw [show F (split u) = W u by simp [F]]
    unfold π
    rw [← hPull]
    exact map_withDensity_comp_of_preserving hSplit (hF.div_const _).ennreal_ofReal
  have hMarginal : π.map φ = ext := by
    change π.map (Prod.fst ∘ split) = ext
    rw [← Measure.map_map measurable_fst split.measurable, hMap]
    exact deletionExteriorMeasure_compProd_map_fst θ μ hF hF₀
      (deletionExteriorMeasure_ae_partition_pos θ μ hF hF₀)
  have hProbMap : IsProbabilityMeasure (π.map φ) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_deletionRetainedRemainder i).aemeasurable).mpr hπ
  have hProbExt : IsProbabilityMeasure ext := hMarginal ▸ hProbMap
  let c (y : {j : I // j ≠ i} → X) := (κ y).real U
  have hc : Measurable c := (κ.measurable_coe hU).ennreal_toReal
  have hPos := deletionExteriorMeasure_ae_partition_pos θ μ hF hF₀
  have hCRead : ∀ᵐ y ∂ext, c y =
      ∫ x in U, deletionNormalizedDensity μ (fun x ↦ F (y, x)) x ∂μ := by
    have hSect : ∀ᵐ y ∂ext, Integrable (fun x ↦ F (y, x)) μ :=
      hFI.prod_right_ae.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [hPos, hSect] with y hy hIy
    change (deletionExteriorConditional μ F y).real U = _
    rw [deletionExteriorConditional_apply μ hF, measureReal_def, withDensity_apply _ hU]
    have hN : ∀ᵐ x ∂μ.restrict U, 0 ≤ deletionNormalizedDensity μ (fun x ↦ F (y, x)) x :=
      Eventually.of_forall fun x ↦ div_nonneg (hF₀ (y, x)) hy.le
    have hNormI : Integrable (deletionNormalizedDensity μ (fun x ↦ F (y, x))) μ := hIy.div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hNormI.integrableOn hN,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hN)]
  have hC₁ : ∀ᵐ y ∂ext, κ y univ = 1 := hPos.mono fun y hy ↦
    deletionExteriorConditional_apply_univ μ hF hF₀ hy
  have hCut : (π.restrict A).map φ = ext.withDensity (fun y ↦ ENNReal.ofReal (c y)) := by
    change (π.restrict (split ⁻¹' (Prod.snd ⁻¹' U))).map (Prod.fst ∘ split) = _
    rw [← Measure.map_map measurable_fst split.measurable, ← Measure.restrict_map split.measurable
      (measurable_snd hU), hMap, deletionHit_map_fst ext κ hU]
    apply withDensity_congr_ae
    filter_upwards [hC₁] with y hy
    exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by rw [hy]; exact ENNReal.one_ne_top)
      (measure_mono (subset_univ U)))).symm
  have hc₁ : ∀ᵐ y ∂ext, |c y| ≤ 1 := by
    filter_upwards [hC₁] with y hy
    rw [abs_of_nonneg measureReal_nonneg]
    change (κ y U).toReal ≤ 1
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [ENNReal.ofReal_one, ← hy]
      exact measure_mono (subset_univ U))
  have hcI : Integrable c ext := (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hc₁)
  have hq : 0 ≤ q := integral_nonneg_of_ae (ae_restrict_of_ae hf₀)
  have hX : Nonempty X := by
    by_contra h
    have : IsEmpty X := not_nonempty_iff.mp h
    exact zero_ne_one ((integral_of_isEmpty).symm.trans hf₁)
  have hQ : ∀ᵐ y ∂ext, |c y - q| ≤ ε := by
    filter_upwards [hPos, hCRead] with y hy hRead
    let x₀ := Classical.choice hX
    change 0 < ∫ x, W (deletionSiteInsert i y x) ∂μ at hy
    have hSite := deletionEndpointGibbsSiteMass_sub_le E f bad (deletionSiteInsert i y x₀) i U
      hBad hSym hNoLoop hf hf₀ hf₁ hM₀ hM hv hVol hD hSmall
      (by simpa only [deletionSiteInsert_update] using hy)
    rw [hRead]
    change |(∫ x in U, deletionNormalizedDensity μ (fun x ↦ W (deletionSiteInsert i y x)) x ∂μ) - q| ≤ ε
    simpa only [deletionEndpointGibbsSiteMass, deletionSiteInsert_update] using hSite
  have hConst : ext.withDensity (fun _ ↦ ENNReal.ofReal q) = ENNReal.ofReal q • ext :=
    withDensity_const _
  let _ := isFiniteMeasure_withDensity_ofReal (integrable_const (μ := ext) q).2
  let _ := isFiniteMeasure_withDensity_ofReal hcI.2
  have hScaled : (K ∘ₘ ext.withDensity (fun _ ↦ ENNReal.ofReal q)).toSignedMeasure =
      q • (K ∘ₘ ext).toSignedMeasure := by
    ext S hS
    rw [Measure.toSignedMeasure_apply_measurable hS, smul_apply,
      Measure.toSignedMeasure_apply_measurable hS, smul_eq_mul, measureReal_def, measureReal_def,
      hConst, Measure.bind_smul _ _ K.aemeasurable, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hq]
  have hTV := warmTransportKernelWeight_totalVariation_le ext K hc (measurable_const (a := q)) hcI
    (integrable_const q) (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun _ ↦ hq)
  have hSigned (P Q : Measure ({j : I // j ≠ i} → X)) [IsFiniteMeasure P] [IsFiniteMeasure Q]
      (h : P = Q) : (K ∘ₘ P).toSignedMeasure = (K ∘ₘ Q).toSignedMeasure := by
    subst Q
    rfl
  rw [hSigned _ _ hCut, hSigned _ _ hMarginal, ← hScaled]
  refine (?_ : _ ≤ ENNReal.ofReal (∫ x, |c x - q| ∂ext)).trans (ENNReal.ofReal_le_ofReal ?_)
  · exact hTV
  · have hInt := integral_mono_ae (f := fun x ↦ |c x - q|) ((hcI.sub (integrable_const q)).abs)
      (integrable_const ε) hQ
    simpa only [integral_const, probReal_univ, one_smul] using hInt

end
end BoseEinstein
