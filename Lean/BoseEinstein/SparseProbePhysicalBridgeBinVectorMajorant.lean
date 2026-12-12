import BoseEinstein.SparseProbePhysicalBridgeBinMajorant
import BoseEinstein.SparseProbePhysicalSameArmContact
import BoseEinstein.OpenArmCanonicalSubperiodEndpointExpansion

/-! A positive physical proposal segment has an anchor-independent
reference law on its entire three-dimensional torus path. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped NNReal ENNReal

open private sparseProbeBridgeSingleBinSlope from BoseEinstein.SparseProbeBridgeSingleBinRegression
open private sparseProbeBridgeCoordinates sparseProbeBridgeCoordinates_preserving
  from BoseEinstein.SparseProbePhysicalSameArmContact
open private pi_smul_finite from BoseEinstein.OpenArmCanonicalSubperiodEndpointExpansion

noncomputable section

private abbrev SparseProbePhysicalBinRecord := Fin 3 → ((ℝ × ℝ) × C(Time, ℝ))

private theorem sparseProbe_measure_pi_mono {I : Type*} [Fintype I] {X : Type*} [MeasurableSpace X]
    (μ ν : I → Measure X) (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  rw [Measure.le_iff]
  intro S hS
  rw [Measure.pi, Measure.pi, toMeasure_apply _ _ hS, toMeasure_apply _ _ hS]
  have hOuter : OuterMeasure.pi (fun i ↦ (μ i).toOuterMeasure) ≤
      OuterMeasure.pi (fun i ↦ (ν i).toOuterMeasure) := by
    rw [OuterMeasure.le_pi]
    intro A _
    exact (OuterMeasure.pi_pi_le _ _).trans (Finset.prod_le_prod fun i _ ↦ h i (A i))
  exact hOuter S

/-- A reference bin sampled from independent start, increment, and
continuous pinned fluctuation coordinates. -/
def sparseProbeReferenceBinRecord (center : Point) (v d : ℝ≥0) (scale : ℝ) :
    Measure SparseProbePhysicalBinRecord :=
  Measure.pi fun j : Fin 3 ↦ ((gaussianReal (center j) (2 * v)).prod (gaussianReal 0 (4 * d))).prod
    (bridgeLaw.map (fun f ↦ scale • f))

/-- Read a physical bin by projecting its entire affine-plus-pinned
coordinate paths. -/
def sparseProbeReadBinRecord (L : SideLength) (p : SparseProbePhysicalBinRecord) : ConfigurationPath 1 L where
  toFun q := fun _ ↦ localTorusPositionProject L (fun j ↦
    (p j).1.1 + (q : ℝ) * (p j).1.2 + (p j).2 q)
  continuous_toFun := continuous_pi fun _ ↦
    (continuous_localTorusPositionProject L).comp (continuous_pi fun _ ↦ by fun_prop)

theorem measurable_sparseProbeReadBinRecord (L : SideLength) :
    Measurable (sparseProbeReadBinRecord L) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  let Z (p : SparseProbePhysicalBinRecord × Time) (j : Fin 3) :=
    (p.1 j).1.1 + (p.2 : ℝ) * (p.1 j).1.2 + (p.1 j).2 p.2
  change Continuous ((localTorusPositionProject L) ∘ Z)
  refine (continuous_localTorusPositionProject L).comp (continuous_pi fun j ↦ ?_)
  have hE : Continuous (fun p : SparseProbePhysicalBinRecord × Time ↦ p.1 j) :=
    (continuous_apply j).comp continuous_fst
  have hF : Continuous (fun p : SparseProbePhysicalBinRecord × Time ↦ (p.1 j).2 p.2) :=
    continuous_eval.comp (hE.snd.prodMk continuous_snd)
  exact (hE.fst.fst.add ((continuous_subtype_val.comp continuous_snd).mul hE.fst.snd)).add hF

private theorem measurable_sparseProbePhysicalScalarBinRecord (s t : Time) (hst : s ≤ t) (u v σ : ℝ) :
    Measurable (sparseProbePhysicalScalarBinRecord s t hst u v σ) := by
  have hE : Measurable (fun ω : Noise ↦ bridge ω s) :=
    (continuous_eval_const s).measurable.comp measurable_bridge
  have hI : Measurable (sparseProbeScalarBridgeIncrement s t) :=
    ((continuous_eval_const t).measurable.comp measurable_bridge).sub hE
  exact ((hE.const_mul σ).const_add _ |>.prodMk ((hI.const_mul σ).const_add _)).prodMk
    ((measurable_sparseProbeBridgeBinShape s t hst).const_smul σ)

private theorem sparseProbePhysicalBinRecord_readMap (L : SideLength) (τ : ℝ) (u v : Point)
    (s t : Time) (hst : s ≤ t) (ω : Fin 3 → Noise) :
    (openArmPinnedSamplePath L τ (u, v, sparseProbeBridgeCoordinates ω)).comp (sparseProbeBridgeBinTime s t hst) =
      sparseProbeReadBinRecord L (fun j ↦ sparseProbePhysicalScalarBinRecord s t hst (u j) (v j)
        (Real.sqrt (2 * τ)) (ω j)) := by
  ext q i j
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp only [ContinuousMap.comp_apply, openArmPinnedSamplePath_apply, sparseProbeReadBinRecord]
  change ((1 - (sparseProbeBridgeBinTime s t hst q : ℝ)) * u j +
    (sparseProbeBridgeBinTime s t hst q : ℝ) * v j +
    Real.sqrt (2 * τ) * bridge (ω j) (sparseProbeBridgeBinTime s t hst q) : AddCircle L.val) = _
  exact congrArg (fun x : ℝ ↦ (x : AddCircle L.val))
    (sparseProbePhysicalScalarBinRecord_read s t hst (u j) (v j) (Real.sqrt (2 * τ)) (ω j) q)

set_option maxHeartbeats 1400000 in
/-- The actual positive direct bridge segment is dominated by a product
reference law whose center is fixed independently of the original pin.
The deterministic displacement bound can hold uniformly on an entire
anchor cell. -/
theorem sparseProbePhysicalDirectBin_le_reference (L : SideLength) (τ : ℝ) (u v center : Point)
    (s t : Time) (hst : s ≤ t) (hs : (s : ℝ) < 1) (hd : (t : ℝ) - (s : ℝ) < 1) (M : ℝ) :
    let σ := Real.sqrt (2 * τ)
    let d := (t : ℝ) - (s : ℝ)
    let c := sparseProbeBridgeSingleBinSlope s t
    let V := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal ((s : ℝ) * (1 - (t : ℝ)) / (1 - d))
    let D := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (d * (1 - d))
    0 < V → 0 < D → c ^ 2 * (8 * (D : ℝ)) ≤ (V : ℝ) →
    (∀ j : Fin 3, (((1 - (s : ℝ)) * u j + (s : ℝ) * v j) - center j + c * (d * (v j - u j))) ^ 2 / V +
      (d * (v j - u j)) ^ 2 / (2 * D) ≤ M) →
    Bridge.law.map (fun β ↦ (openArmPinnedSamplePath L τ (u, v, β)).comp (sparseProbeBridgeBinTime s t hst)) ≤
      ENNReal.ofReal ((2 * Real.sqrt 2 * Real.exp M) ^ 3) •
        (sparseProbeReferenceBinRecord center V D (σ * Real.sqrt d)).map (sparseProbeReadBinRecord L) := by
  intro σ d c V D hV hD hSmall hM
  let μ := Measure.pi (fun _ : Fin 3 ↦ Wiener.law)
  let R (j : Fin 3) := sparseProbePhysicalScalarBinRecord s t hst (u j) (v j) σ
  let ρ (j : Fin 3) := ((gaussianReal (center j) (2 * V)).prod (gaussianReal 0 (4 * D))).prod
    (bridgeLaw.map (fun β ↦ (σ * Real.sqrt d) • β))
  let z := ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp M)
  have hR (j : Fin 3) : Measurable (R j) := measurable_sparseProbePhysicalScalarBinRecord s t hst _ _ _
  have hρ (j : Fin 3) : IsProbabilityMeasure (ρ j) := by
    have : IsProbabilityMeasure (bridgeLaw.map (fun β : C(Time, ℝ) ↦ (σ * Real.sqrt d) • β)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop : AEMeasurable (fun β : C(Time, ℝ) ↦
        (σ * Real.sqrt d) • β) bridgeLaw)).2 inferInstance
    unfold ρ
    infer_instance
  have hEach (j : Fin 3) : Wiener.law.map (R j) ≤ z • ρ j := by
    refine (sparseProbePhysicalScalarBinRecord_le s t hst hs hd (u j) (v j) σ (center j) hV hD hSmall).trans ?_
    rw [Measure.le_iff]
    intro S _
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hM j)) (by positivity))) le_rfl
  have hMap : μ.map (fun ω j ↦ R j (ω j)) = Measure.pi (fun j ↦ Wiener.law.map (R j)) :=
    Measure.pi_map_pi (fun j ↦ (hR j).aemeasurable)
  have hRMeas : Measurable (fun ω : Fin 3 → Noise ↦ fun j ↦ R j (ω j)) :=
    Measurable.of_eval fun j ↦ (hR j).comp (measurable_pi_apply j)
  have hDom : μ.map (fun ω j ↦ R j (ω j)) ≤ z ^ 3 • Measure.pi ρ := by
    rw [hMap]
    refine (sparseProbe_measure_pi_mono _ _ hEach).trans_eq ?_
    rw [← pi_smul_finite ρ (fun _ ↦ z) (fun _ ↦ ENNReal.ofReal_ne_top),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hEq (ω : Fin 3 → Noise) := sparseProbePhysicalBinRecord_readMap L τ u v s t hst ω
  have hPath : Measurable (fun β ↦ (openArmPinnedSamplePath L τ (u, v, β)).comp (sparseProbeBridgeBinTime s t hst)) := by
    have hP : Measurable (fun β : Bridge.Noise ↦ openArmPinnedSamplePath L τ (u, v, β)) :=
      (measurable_openArmPinnedSamplePath L τ).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    let Q (p : ConfigurationPath 1 L) := p.comp (sparseProbeBridgeBinTime s t hst)
    have hQ : Continuous Q := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_eval.comp (continuous_fst.prodMk ((sparseProbeBridgeBinTime s t hst).continuous.comp continuous_snd))
    exact hQ.measurable.comp hP
  rw [← sparseProbeBridgeCoordinates_preserving.map_eq, Measure.map_map hPath sparseProbeBridgeCoordinates_preserving.measurable]
  rw [show ((fun β ↦ (openArmPinnedSamplePath L τ (u, v, β)).comp (sparseProbeBridgeBinTime s t hst)) ∘
      sparseProbeBridgeCoordinates) = sparseProbeReadBinRecord L ∘ (fun ω j ↦ R j (ω j)) from funext hEq,
      ← Measure.map_map (measurable_sparseProbeReadBinRecord L) hRMeas, ENNReal.ofReal_pow (by positivity)]
  change _ ≤ z ^ 3 • (Measure.pi ρ).map (sparseProbeReadBinRecord L)
  rw [← Measure.map_smul _ (measurable_sparseProbeReadBinRecord L).aemeasurable]
  exact Measure.map_mono hDom (measurable_sparseProbeReadBinRecord L)

end
end BoseEinstein
