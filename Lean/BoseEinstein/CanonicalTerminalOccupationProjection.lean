import BoseEinstein.CanonicalTerminalBoundedPosition
import BoseEinstein.CanonicalTerminalOccupationRounding
import BoseEinstein.LocalCubeRestrictionForm
import BoseEinstein.LocalExchangeOutputMarginal
import BoseEinstein.LocalWeylCore

/-! # Sharp-cut number projections for the canonical terminal occupation -/

namespace BoseEinstein

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Topology

noncomputable section

abbrev CartesianCutSector (Q : Set (Fin 3 → ℝ)) (k : ℕ) : Type :=
  Lp ℂ 2 (Measure.pi fun _ : Fin k ↦ (volume : Measure (Fin 3 → ℝ)).restrict Q)

/-- The direct sum of the labelled Cartesian sectors used for the sharp
spatial restriction. -/
abbrev CartesianCutFock (Q : Set (Fin 3 → ℝ)) : Type :=
  lp (CartesianCutSector Q) 2

/-- The bounded projection onto local particle number (k). -/
def cartesianCutNumberProjection (Q : Set (Fin 3 → ℝ)) (k : ℕ) :
    CartesianCutFock Q →L[ℂ] CartesianCutFock Q :=
  (lp.singleContinuousLinearMap ℂ (CartesianCutSector Q) 2 k).comp
    (lp.evalCLM ℂ (CartesianCutSector Q) 2 k)

private theorem cartesianCutNumberProjection_single (Q : Set (Fin 3 → ℝ)) (k n : ℕ)
    (u : CartesianCutSector Q n) :
    cartesianCutNumberProjection Q k (lp.single 2 n u) =
      if n = k then lp.single 2 n u else 0 := by
  change lp.single 2 k ((lp.single 2 n u : CartesianCutFock Q) k) = _
  by_cases h : n = k
  · subst k
    simp
  · rw [lp.single_apply_ne _ _ _ (Ne.symm h), ite_eq_right h]
    exact (lp.singleContinuousLinearMap ℂ (CartesianCutSector Q) 2 k).map_zero

/-- Product volume of the positions inside the cut on a labelled branch. -/
def cutInsideMeasure (b : Box) (S : Finset (Fin b.particles))
    (Q : Set (Fin 3 → ℝ)) : Measure (LocalCubeInside b S) :=
  volume.restrict (localCubeInsideSet b S Q)

/-- Product volume of the spectator positions outside the cut. -/
def cutOutsideMeasure (b : Box) (S : Finset (Fin b.particles))
    (Q : Set (Fin 3 → ℝ)) : Measure (LocalCubeOutside b S) :=
  volume.restrict (localCubeOutsideSet b S Q)

private theorem cutInsideMeasure_eq_pi (b : Box) (S : Finset (Fin b.particles))
    (Q : Set (Fin 3 → ℝ)) :
    cutInsideMeasure b S Q = Measure.pi fun _ : S ↦ (volume : Measure (Fin 3 → ℝ)).restrict Q := by
  exact Measure.restrict_pi_pi _ _

private instance cutInsideMeasure_finite (b : Box) (S : Finset (Fin b.particles))
    (Q : Set (Fin 3 → ℝ)) [IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict Q)] :
    IsFiniteMeasure (cutInsideMeasure b S Q) := by
  rw [cutInsideMeasure_eq_pi]
  infer_instance

private instance cutOutsideMeasure_finite (b : Box) (S : Finset (Fin b.particles))
    (Q : Set (Fin 3 → ℝ)) : IsFiniteMeasure (cutOutsideMeasure b S Q) := by
  unfold cutOutsideMeasure
  infer_instance

private def cutInsideReindex (b : Box) (S : Finset (Fin b.particles))
    (Q : Set (Fin 3 → ℝ)) :
    Lp ℂ 2 (cutInsideMeasure b S Q) →ₗᵢ[ℂ] CartesianCutSector Q S.card := by
  let e : Fin S.card ≃ S := ((Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))).symm
  have h := measurePreserving_piCongrLeft
    (fun _ : S ↦ (volume : Measure (Fin 3 → ℝ)).restrict Q) e
  exact Lp.compMeasurePreservingₗᵢ ℂ _ ((cutInsideMeasure_eq_pi b S Q).symm ▸ h)

section

variable (b : Box) {Q : Set (Fin 3 → ℝ)}
  (hQ : MeasurableSet Q) (hSub : Q ⊆ localHalfOpenCube 0 b.side.val)
  [IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict Q)]
  {I J : Finset (Fin b.particles) → Type*} [∀ S, Countable (I S)]
  (A : ∀ S, HilbertBasis (I S) ℂ (Lp ℂ 2 (cutInsideMeasure b S Q)))
  (B : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S Q)))

private def cutBranchColumn (u : ConfigurationL2 b) (S : Finset (Fin b.particles))
    (j : J S) : CartesianCutSector Q S.card :=
  cutInsideReindex b S Q (localExchangeOutputColumn
    (μ := cutInsideMeasure b S Q) (ν := cutOutsideMeasure b S Q)
    (localCubeCutRestrict b S hQ hSub u) (B S j))

include A in
private theorem hasSum_cutBranchColumn_norm_sq (u : ConfigurationL2 b) (S : Finset (Fin b.particles)) :
    HasSum (fun j ↦ ‖cutBranchColumn b hQ hSub B u S j‖ ^ 2)
      (‖localCubeCutRestrict b S hQ hSub u‖ ^ 2) := by
  have h := hasSum_localExchangeOutputColumn_norm_sq (μ := cutInsideMeasure b S Q)
    (ν := cutOutsideMeasure b S Q) (A S) (B S) (localCubeCutRestrict b S hQ hSub u)
  refine h.congr_fun (fun j ↦ ?_)
  exact congrArg (fun x : ℝ ↦ x ^ 2) ((cutInsideReindex b S Q).norm_map _)

/-- Restrict a global wave to each sharp spatial branch, trace out the
exterior coordinates, and sum the resulting local states by sector. -/
def cartesianCutWaveExpectation (u : ConfigurationL2 b) :
    LocalExpectation (CartesianCutFock Q) :=
  ∑ S : Finset (Fin b.particles), ∑' j,
    vectorExpectation (lp.single 2 S.card (cutBranchColumn b hQ hSub B u S j))

include A in
private theorem summable_cartesianCutBranchExpectation (u : ConfigurationL2 b)
    (S : Finset (Fin b.particles)) :
    Summable (fun j ↦ vectorExpectation (lp.single 2 S.card (cutBranchColumn b hQ hSub B u S j))) :=
  Summable.of_norm_bounded (hasSum_cutBranchColumn_norm_sq b hQ hSub A B u S).summable
    (fun j ↦ (norm_vectorExpectation_le _).trans_eq (by rw [lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞))]))

include A in
theorem norm_cartesianCutWaveExpectation_le (u : ConfigurationL2 b) :
    ‖cartesianCutWaveExpectation b hQ hSub B u‖ ≤ ‖u‖ ^ 2 := by
  rw [cartesianCutWaveExpectation, ← sum_norm_localCubeCutRestrict_sq b hQ hSub u]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
  have hSum := hasSum_cutBranchColumn_norm_sq b hQ hSub A B u S
  have hLe (j : J S) : ‖vectorExpectation (lp.single 2 S.card (cutBranchColumn b hQ hSub B u S j))‖ ≤
      ‖cutBranchColumn b hQ hSub B u S j‖ ^ 2 := by
    rw [← lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞)) S.card (cutBranchColumn b hQ hSub B u S j)]
    exact norm_vectorExpectation_le _
  have hNorm := hSum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hLe
  exact (norm_tsum_le_tsum_norm hNorm).trans (hSum.tsum_eq ▸ hNorm.tsum_le_tsum hLe hSum.summable)

include A in
/-- The number projection of the spatially reduced wave has exactly the
position mass of the event that the cube contains (k) labels. -/
theorem cartesianCutWaveExpectation_numberProjection (u : ConfigurationL2 b) (k : ℕ) :
    (cartesianCutWaveExpectation b hQ hSub B u (cartesianCutNumberProjection Q k)).re =
      ∫ X in {X : Configuration b | localNumber (localTorusPositionLift b.side ⁻¹' Q) X = k},
        ‖u X‖ ^ 2 := by
  classical
  let P := cartesianCutNumberProjection Q k
  let F (S : Finset (Fin b.particles)) (j : J S) :=
    vectorExpectation (lp.single 2 S.card (cutBranchColumn b hQ hSub B u S j))
  let eval : LocalExpectation (CartesianCutFock Q) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ P).restrictScalars ℝ)
  change eval (∑ S : Finset (Fin b.particles), ∑' j, F S j) = _
  rw [map_sum]
  have hBranch (S : Finset (Fin b.particles)) :
      eval (∑' j, F S j) =
        (if S.card = k then 1 else 0) * ‖localCubeCutRestrict b S hQ hSub u‖ ^ 2 := by
    rw [eval.map_tsum (summable_cartesianCutBranchExpectation b hQ hSub A B u S)]
    by_cases h : S.card = k
    · simp only [ite_eq_left h, one_mul]
      refine (tsum_congr (fun j ↦ ?_)).trans (hasSum_cutBranchColumn_norm_sq b hQ hSub A B u S).tsum_eq
      change (⟪lp.single 2 S.card (cutBranchColumn b hQ hSub B u S j),
        P (lp.single 2 S.card (cutBranchColumn b hQ hSub B u S j))⟫_ℂ).re = _
      rw [cartesianCutNumberProjection_single, ite_eq_left h]
      change RCLike.re ⟪_, _⟫_ℂ = _
      rw [inner_self_eq_norm_sq, lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞))]
    · simp [eval, P, cartesianCutNumberProjection_single, h]
  simp_rw [hBranch, norm_localCubeCutRestrict_sq]
  rw [sum_setIntegral_localCubeTorusCut b hQ _ ((Lp.memLp u).integrable_norm_pow (by norm_num))]
  let E : Set (Configuration b) := localNumber (localTorusPositionLift b.side ⁻¹' Q) ⁻¹' ({k} : Set ℕ)
  have hE : MeasurableSet E := (measurable_localNumber ((measurePreserving_localTorusPositionLift b.side).measurable hQ))
    (measurableSet_singleton k)
  change _ = (∫ X in E, ‖u X‖ ^ 2)
  rw [← integral_indicator hE]
  apply integral_congr_ae
  filter_upwards with X
  change (if localNumber (localTorusPositionLift b.side ⁻¹' Q) X = k then 1 else 0) * ‖u X‖ ^ 2 = _
  by_cases h : localNumber (localTorusPositionLift b.side ⁻¹' Q) X = k <;> simp [E, Set.indicator, h]

/-- The local sharp-cut expectation of a spectral mixture. -/
def cartesianCutSpectralExpectation {K : Type*} (p : K → ℝ) (ψ : K → ConfigurationL2 b) :
    LocalExpectation (CartesianCutFock Q) :=
  ∑' i, (p i : ℂ) • cartesianCutWaveExpectation b hQ hSub B (ψ i)

include A in
theorem cartesianCutSpectralExpectation_numberProjection {K : Type*}
    (p : K → ℝ) (ψ : K → ConfigurationL2 b) (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hψ : ∀ i, ‖ψ i‖ = 1) (k : ℕ) :
    (cartesianCutSpectralExpectation b hQ hSub B p ψ (cartesianCutNumberProjection Q k)).re =
      ∑' i, p i * ∫ X in {X : Configuration b | localNumber (localTorusPositionLift b.side ⁻¹' Q) X = k},
        ‖ψ i X‖ ^ 2 := by
  let P := cartesianCutNumberProjection Q k
  let eval : LocalExpectation (CartesianCutFock Q) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ P).restrictScalars ℝ)
  have hS : Summable (fun i ↦ (p i : ℂ) • cartesianCutWaveExpectation b hQ hSub B (ψ i)) := by
    refine Summable.of_norm_bounded hs (fun i ↦ ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hp i)]
    refine mul_le_of_le_one_right (hp i) ((norm_cartesianCutWaveExpectation_le b hQ hSub A B _).trans ?_)
    rw [hψ i, one_pow]
  change eval (∑' i, (p i : ℂ) • cartesianCutWaveExpectation b hQ hSub B (ψ i)) = _
  rw [eval.map_tsum hS]
  apply tsum_congr
  intro i
  change ((p i : ℂ) * cartesianCutWaveExpectation b hQ hSub B (ψ i) P).re = _
  rw [Complex.re_ofReal_mul, cartesianCutWaveExpectation_numberProjection b hQ hSub A B]

/-- The physical Gibbs local state after the sharp spatial cut, with the
exterior traced out in each particle-number branch. -/
def canonicalCartesianCutExpectation (v : Interaction) (T : Temperature) :
    LocalExpectation (CartesianCutFock Q) :=
  match v with
  | .bounded u =>
    cartesianCutSpectralExpectation b hQ hSub B
      (fun i ↦ boltzmannWeight (boundedEigenenergy b u) T i / interactionPartitionFunction b (.bounded u) T)
      (fun i ↦ (boundedEigenbasis b u i).val)
  | .hardSphere a =>
    cartesianCutSpectralExpectation b hQ hSub B
      (fun i ↦ boltzmannWeight (hardSphereEigenenergy b a) T i / interactionPartitionFunction b (.hardSphere a) T)
      (fun i ↦ (hardSphereEigenvector b a i).val)

include A in
/-- Evaluating the fixed local number projector on the sharp-cut Gibbs
state gives the physical phase-zero count probability. -/
theorem canonicalCartesianCutExpectation_numberProjection
    (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) (k : ℕ) :
    (canonicalCartesianCutExpectation b hQ hSub B v T (cartesianCutNumberProjection Q k)).re =
      (canonicalTerminalNumberLaw b v T (localTorusPositionLift b.side ⁻¹' Q)).real {k} := by
  have hQ' : MeasurableSet (localTorusPositionLift b.side ⁻¹' Q) :=
    (measurePreserving_localTorusPositionLift b.side).measurable hQ
  cases v with
  | bounded u =>
    let p (i : BoundedEigenIndex b u) :=
      boltzmannWeight (boundedEigenenergy b u) T i / interactionPartitionFunction b (.bounded u) T
    let ψ (i : BoundedEigenIndex b u) := (boundedEigenbasis b u i).val
    have hp (i : BoundedEigenIndex b u) : 0 ≤ p i :=
      div_nonneg (boltzmannWeight_pos (boundedEigenenergy b u) T i).le hZ.le
    have hψ (i : BoundedEigenIndex b u) : ‖ψ i‖ = 1 :=
      (boundedEigenbasis b u).orthonormal.norm_eq_one i
    change (cartesianCutSpectralExpectation b hQ hSub B p ψ (cartesianCutNumberProjection Q k)).re = _
    rw [cartesianCutSpectralExpectation_numberProjection b hQ hSub A B p ψ
      hp ((boundedBoltzmannTrace b u T).1.div_const _) hψ, measureReal_def,
      canonicalTerminalNumberLaw_bounded_apply b u T hQ', ENNReal.toReal_ofReal]
    exact tsum_nonneg fun i ↦ mul_nonneg (hp i) (integral_nonneg fun _ ↦ sq_nonneg _)
  | hardSphere a =>
    let p (i : HardSphereEigenIndex b a) :=
      boltzmannWeight (hardSphereEigenenergy b a) T i / interactionPartitionFunction b (.hardSphere a) T
    let ψ (i : HardSphereEigenIndex b a) := (hardSphereEigenvector b a i).val
    have hp (i : HardSphereEigenIndex b a) : 0 ≤ p i :=
      div_nonneg (boltzmannWeight_pos (hardSphereEigenenergy b a) T i).le hZ.le
    have hψ (i : HardSphereEigenIndex b a) : ‖ψ i‖ = 1 :=
      (orthonormal_hardSphereEigenvector b a).norm_eq_one i
    change (cartesianCutSpectralExpectation b hQ hSub B p ψ (cartesianCutNumberProjection Q k)).re = _
    rw [cartesianCutSpectralExpectation_numberProjection b hQ hSub A B p ψ
      hp ((hardSphereBoltzmannTrace b a T).1.div_const _) hψ, measureReal_def,
      canonicalTerminalNumberLaw_hardSphere_apply b a T hZ hQ', ENNReal.toReal_ofReal]
    exact tsum_nonneg fun i ↦ mul_nonneg (hp i) (integral_nonneg fun _ ↦ sq_nonneg _)

end

/-- Norm convergence of the physical reduced states on one common Cartesian
cube transfers directly to convergence of all the occupation probabilities. -/
theorem tendsto_canonicalTerminalNumberLaw_fixed_of_state
    {ι : Type*} {l : Filter ι} {Q : Set (Fin 3 → ℝ)} (hQ : MeasurableSet Q)
    [IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict Q)]
    (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (T i))
    (hSub : ∀ i, Q ⊆ localHalfOpenCube 0 (b i).side.val)
    {I J : ∀ i, Finset (Fin (b i).particles) → Type*} [∀ i S, Countable (I i S)]
    (A : ∀ i S, HilbertBasis (I i S) ℂ (Lp ℂ 2 (cutInsideMeasure (b i) S Q)))
    (B : ∀ i S, HilbertBasis (J i S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b i) S Q)))
    (ω : LocalExpectation (CartesianCutFock Q))
    (hState : Tendsto (fun i ↦ canonicalCartesianCutExpectation (b i) hQ (hSub i) (B i) (v i) (T i))
      l (𝓝 ω)) (k : ℕ) :
    Tendsto (fun i ↦ (canonicalTerminalNumberLaw (b i) (v i) (T i)
      (localTorusPositionLift (b i).side ⁻¹' Q)).real {k})
      l (𝓝 ((ω (cartesianCutNumberProjection Q k)).re)) := by
  let eval : LocalExpectation (CartesianCutFock Q) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ (cartesianCutNumberProjection Q k)).restrictScalars ℝ)
  have h := (eval.continuous.tendsto ω).comp hState
  exact h.congr' (Eventually.of_forall (fun i ↦
    canonicalCartesianCutExpectation_numberProjection (b i) hQ (hSub i) (A i) (B i) (v i) (T i) (hZ i) k))

private theorem tendsto_localExpectation_of_compact_tests
    {ι E H : Type*} {l : Filter ι} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : E → H →L[ℂ] H) (s : ι → LocalExpectation H) (ω : LocalExpectation H)
    {K : Set (LocalExpectation H)} (hK : IsCompact K) (hω : ω ∈ K)
    (hS : ∀ᶠ i in l, s i ∈ K)
    (hSeparate : Set.InjOn (fun η z ↦ η (M z)) K)
    (hLim : ∀ z, Tendsto (fun i ↦ s i (M z)) l (𝓝 (ω (M z)))) :
    Tendsto s l (𝓝 ω) := by
  classical
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let W (η : K) (z : E) := η.val (M z)
  have hCont : Continuous W := continuous_pi
    fun z ↦ (ContinuousLinearMap.apply ℂ ℂ (M z)).continuous.comp continuous_subtype_val
  have hInj : Function.Injective W :=
    fun a b h ↦ Subtype.ext (hSeparate a.property b.property h)
  have hEmbed := (hCont.isClosedEmbedding hInj).isEmbedding
  let f (i : ι) : K := if hi : s i ∈ K then ⟨s i, hi⟩ else ⟨ω, hω⟩
  have hf : (fun i ↦ (f i).val) =ᶠ[l] s := hS.mono (fun i hi ↦ by simp [f, hi])
  have hMap : Tendsto (W ∘ f) l (𝓝 (W ⟨ω, hω⟩)) :=
    tendsto_pi_nhds.mpr (fun z ↦ (hLim z).congr' (hf.symm.mono (fun i hi ↦ congrArg (fun u ↦ u (M z)) hi)))
  exact ((continuous_subtype_val.tendsto ⟨ω, hω⟩).comp
    (hEmbed.tendsto_nhds_iff.mpr hMap)).congr' hf

/-- Complete Weyl convergence on a compact family of local expectations
implies convergence of the physical occupation probabilities, provided the
Weyl coefficients separate the states in that family. -/
theorem tendsto_canonicalTerminalNumberLaw_fixed_of_weyl
    {ι E : Type*} {l : Filter ι} {Q : Set (Fin 3 → ℝ)} (hQ : MeasurableSet Q)
    [IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict Q)]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (T i))
    (hSub : ∀ i, Q ⊆ localHalfOpenCube 0 (b i).side.val)
    {I J : ∀ i, Finset (Fin (b i).particles) → Type*} [∀ i S, Countable (I i S)]
    (A : ∀ i S, HilbertBasis (I i S) ℂ (Lp ℂ 2 (cutInsideMeasure (b i) S Q)))
    (B : ∀ i S, HilbertBasis (J i S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b i) S Q)))
    (e : E → CartesianCutFock Q)
    (gram : ∀ x y, ⟪e x, e y⟫_ℂ = Complex.exp ⟪x, y⟫_ℂ)
    (dense : Dense (Submodule.span ℂ (range e) : Set (CartesianCutFock Q)))
    (ω : LocalExpectation (CartesianCutFock Q)) {K : Set (LocalExpectation (CartesianCutFock Q))}
    (hK : IsCompact K) (hω : ω ∈ K)
    (hS : ∀ᶠ i in l, canonicalCartesianCutExpectation (b i) hQ (hSub i) (B i) (v i) (T i) ∈ K)
    (hSeparate : Set.InjOn (fun η z ↦ η
      (weylDisplacement e gram dense z).toLinearIsometry.toContinuousLinearMap) K)
    (hWeyl : ∀ z, Tendsto (fun i ↦ canonicalCartesianCutExpectation (b i) hQ (hSub i) (B i) (v i) (T i)
      (weylDisplacement e gram dense z).toLinearIsometry.toContinuousLinearMap) l
      (𝓝 (ω (weylDisplacement e gram dense z).toLinearIsometry.toContinuousLinearMap))) (k : ℕ) :
    Tendsto (fun i ↦ (canonicalTerminalNumberLaw (b i) (v i) (T i)
      (localTorusPositionLift (b i).side ⁻¹' Q)).real {k})
      l (𝓝 ((ω (cartesianCutNumberProjection Q k)).re)) := by
  apply tendsto_canonicalTerminalNumberLaw_fixed_of_state hQ b v T hZ hSub A B ω _ k
  exact tendsto_localExpectation_of_compact_tests
    (fun z ↦ (weylDisplacement e gram dense z).toLinearIsometry.toContinuousLinearMap)
    (fun i ↦ canonicalCartesianCutExpectation (b i) hQ (hSub i) (B i) (v i) (T i))
    ω hK hω hS hSeparate hWeyl

/-- The Cartesian cube used for a single limit of the terminal width. -/
abbrev cartesianTerminalCube (a : ℝ) : Set (Fin 3 → ℝ) :=
  univ.pi fun _ ↦ Ioc 0 a

theorem measurableSet_cartesianTerminalCube (a : ℝ) : MeasurableSet (cartesianTerminalCube a) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

theorem cartesianTerminalCube_subset_fundamental {a L : ℝ} (h : a < L) :
    cartesianTerminalCube a ⊆ localHalfOpenCube 0 L := by
  intro x hx j _
  simpa only [mem_Ico, Pi.zero_apply, zero_add] using
    And.intro (mem_univ_pi.mp hx j).1.le ((mem_univ_pi.mp hx j).2.trans_lt h)

instance (a : ℝ) : IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict (cartesianTerminalCube a)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) (cartesianTerminalCube a) < _
  rw [cartesianTerminalCube, Measure.pi_pi]
  simp_rw [Real.volume_Ioc]
  exact ENNReal.prod_lt_top (fun _ _ ↦ ENNReal.ofReal_lt_top)

/-- Convert convergence of the sharp-cut local states on the limiting
Cartesian cube into the occupation probabilities of every rounded terminal
cube of the same limiting width. -/
theorem tendsto_canonicalTerminalNumberLaw_cube_of_state
    {ι : Type*} {l : Filter ι} {a d : ℝ} (ha : 0 ≤ a)
    (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (T i))
    (haL : ∀ i, a < (b i).side.val)
    (m n : ι → ℕ) (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    (site : ∀ i, Fin 3 → Fin (m i)) (cell : ∀ i, Fin 3 → Fin (n i))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∀ i, w i < 1 / 2)
    (hWidth : Tendsto (fun i ↦ torusTerminalCubeWidth (b i).side (m i) (n i) (w i)) l (𝓝 a))
    (hDensity : Tendsto (fun i ↦ ((b i).particles : ℝ) / (b i).side.val ^ 3) l (𝓝 d))
    {I J : ∀ i, Finset (Fin (b i).particles) → Type*} [∀ i S, Countable (I i S)]
    (A : ∀ i S, HilbertBasis (I i S) ℂ (Lp ℂ 2 (cutInsideMeasure (b i) S (cartesianTerminalCube a))))
    (B : ∀ i S, HilbertBasis (J i S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b i) S (cartesianTerminalCube a))))
    (ω : LocalExpectation (CartesianCutFock (cartesianTerminalCube a)))
    (hState : Tendsto (fun i ↦ canonicalCartesianCutExpectation (b i)
      (measurableSet_cartesianTerminalCube a) (cartesianTerminalCube_subset_fundamental (haL i))
      (B i) (v i) (T i)) l (𝓝 ω))
    (P : Measure ℕ)
    (hP : ∀ k : ℕ, (ω (cartesianCutNumberProjection (cartesianTerminalCube a) k)).re = P.real {k})
    (k : ℕ) :
    Tendsto (fun i ↦ (canonicalTerminalNumberLaw (b i) (v i) (T i)
      (torusTerminalCube (b i).side (site i) (w i) (cell i))).real {k}) l (𝓝 (P.real {k})) := by
  apply tendsto_canonicalTerminalNumberLaw_cube_of_fixed b v T hZ m n hm hn site cell w hw hw₁
    ha (Eventually.of_forall haL) hWidth hDensity P _ k
  intro j
  rw [← hP j]
  exact tendsto_canonicalTerminalNumberLaw_fixed_of_state (measurableSet_cartesianTerminalCube a)
    b v T hZ (fun i ↦ cartesianTerminalCube_subset_fundamental (haL i)) A B ω hState j

end
end BoseEinstein
