import BoseEinstein.WarmTransportClosePositionEffect
import BoseEinstein.WarmTransportCanonicalSeparationCut

/-! Exact position readout of the local Cartesian pair test. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal InnerProductSpace ComplexConjugate

open private cutInsideMeasure_eq_pi cutInsideReindex cutBranchColumn
  summable_cartesianCutBranchExpectation hasSum_cutBranchColumn_norm_sq
  from BoseEinstein.CanonicalTerminalOccupationProjection

noncomputable section

private abbrev Coordinate := Fin 3 → ℝ

/-- A pair in the cut whose lifted Cartesian positions are close. -/
def warmTransportCartesianCloseInCut (b : Box) (Q : Set Coordinate) (s : ℝ) : Set (Configuration b) :=
  {X | ∃ i j, i ≠ j ∧ localTorusPositionLift b.side (X i) ∈ Q ∧
    localTorusPositionLift b.side (X j) ∈ Q ∧
    dist (localTorusPositionLift b.side (X i)) (localTorusPositionLift b.side (X j)) ≤ s}

theorem measurableSet_warmTransportCartesianCloseInCut (b : Box) {Q : Set Coordinate} (hQ : MeasurableSet Q)
    (s : ℝ) : MeasurableSet (warmTransportCartesianCloseInCut b Q s) := by
  let f (i : Fin b.particles) (X : Configuration b) := localTorusPositionLift b.side (X i)
  have hf (i : Fin b.particles) : Measurable (f i) :=
    (measurePreserving_localTorusPositionLift b.side).measurable.comp (measurable_pi_apply i)
  simp only [warmTransportCartesianCloseInCut, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
    (MeasurableSet.const _).inter (((hf i) hQ).inter (((hf j) hQ).inter
      (measurableSet_le ((hf i).dist (hf j)) measurable_const)))

private theorem localExchangeOutputColumn_positionEffect {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {E : Set X} (hE : MeasurableSet E) (f : Lp ℂ 2 (μ.prod ν)) (g : Lp ℂ 2 ν) :
    localExchangeOutputColumn (warmTransportPositionEffect (measurable_fst hE) f) g =
      warmTransportPositionEffect hE (localExchangeOutputColumn f g) := by
  let F := warmTransportPositionEffect (μ := μ.prod ν) (measurable_fst hE) f
  apply Lp.ext
  filter_upwards [localExchangeOutputColumn_ae F g, localExchangeOutputColumn_ae f g,
    ae_warmTransportPositionEffect hE (localExchangeOutputColumn f g),
    Measure.ae_ae_of_ae_prod (ae_warmTransportPositionEffect (measurable_fst hE) f)] with x h₁ h₂ h₃ h₄
  change localExchangeOutputColumn F g x = _
  rw [h₁, h₃]
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx, h₂]
    apply integral_congr_ae
    filter_upwards [h₄] with y hy
    rw [hy, indicator_of_mem (show (x, y) ∈ Prod.fst ⁻¹' E from hx)]
  · rw [indicator_of_notMem hx]
    refine (integral_congr_ae ?_).trans (integral_zero Y ℂ)
    filter_upwards [h₄] with y hy
    rw [hy, indicator_of_notMem (show (x, y) ∉ Prod.fst ⁻¹' E from hx), mul_zero]

private theorem lift_join_mem_close {b : Box} (S : Finset (Fin b.particles)) {Q : Set Coordinate}
    (hSub : Q ⊆ localHalfOpenCube 0 b.side.val) (s : ℝ) (p : LocalCubeInside b S × LocalCubeOutside b S)
    (hQ : ∀ i, p.1 i ∈ Q)
    (hp : localCubeCutJoin b S p ∈ localCubeTorusCut b S Q) :
    localCubeCutJoin b S p ∈ warmTransportCartesianCloseInCut b Q s ↔
      ∃ i j : S, i ≠ j ∧ dist (p.1 i) (p.1 j) ≤ s := by
  have hS := (mem_localCubeTorusCut b S).mp hp
  have hLift (i : S) : localTorusPositionLift b.side (localCubeCutJoin b S p i) = p.1 i := by
    rw [localCubeCutJoin_apply, dite_eq_left i.property]
    exact localTorusPositionLift_project_of_mem _ _ (hSub (hQ i))
  constructor
  · rintro ⟨i, j, hn, hi, hj, hd⟩
    let a : S := ⟨i, (hS i).mp hi⟩
    let c : S := ⟨j, (hS j).mp hj⟩
    exact ⟨a, c, fun h ↦ hn (congrArg Subtype.val h), by rwa [← hLift a, ← hLift c]⟩
  · rintro ⟨i, j, hn, hd⟩
    exact ⟨i, j, fun h ↦ hn (Subtype.ext h), (hS i).mpr i.property,
      (hS j).mpr j.property, by rwa [hLift, hLift]⟩

section Columns

variable (b : Box) {Q : Set Coordinate} (hQ : MeasurableSet Q)
  (hSub : Q ⊆ localHalfOpenCube 0 b.side.val)
  [IsFiniteMeasure ((volume : Measure Coordinate).restrict Q)]

local notation "E[" s "]" => warmTransportCartesianCloseInCut b Q s
local notation "H[" s "]" => measurableSet_warmTransportCartesianCloseInCut b hQ s

private def insideClose (S : Finset (Fin b.particles)) (s : ℝ) : Set (LocalCubeInside b S) :=
  {p | ∃ i j, i ≠ j ∧ dist (p i) (p j) ≤ s}

private theorem measurableSet_insideClose (S : Finset (Fin b.particles)) (s : ℝ) :
    MeasurableSet (insideClose b S s) := by
  simp only [insideClose, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
    (MeasurableSet.const _).inter
      (measurableSet_le ((measurable_pi_apply i).dist (measurable_pi_apply j)) measurable_const)

omit [IsFiniteMeasure ((volume : Measure Coordinate).restrict Q)] in
private theorem localCubeCutRestrict_positionEffect (S : Finset (Fin b.particles)) (s : ℝ)
    (f : ConfigurationL2 b) :
    localCubeCutRestrict b S hQ hSub (warmTransportPositionEffect (H[s]) f) =
      warmTransportPositionEffect (measurable_fst (measurableSet_insideClose b S s))
        (localCubeCutRestrict b S hQ hSub f) := by
  let μ := localCubeCutMeasure b S Q
  let F := warmTransportPositionEffect (H[s]) f
  let J := localCubeCutJoin b S
  let A := localCubeInsideSet b S Q
  let V := localCubeTorusCut b S Q
  have hJ := measurePreserving_localCubeCutJoin b S hQ hSub
  have hA : MeasurableSet A := MeasurableSet.univ_pi fun _ ↦ hQ
  have hIn : ∀ᵐ p ∂μ, p.1 ∈ A := by
    have hLoc : ∀ᵐ x ∂cutInsideMeasure b S Q, x ∈ A := ae_restrict_mem hA
    exact (Measure.quasiMeasurePreserving_fst (μ := cutInsideMeasure b S Q)
      (ν := cutOutsideMeasure b S Q)).ae hLoc
  have hOut : ∀ᵐ p ∂μ, J p ∈ V :=
    hJ.quasiMeasurePreserving.ae (ae_restrict_mem (measurableSet_localCubeTorusCut b S hQ))
  have hEff : ∀ᵐ p ∂μ, F (J p) = (E[s]).indicator (f : Configuration b → ℂ) (J p) :=
    hJ.quasiMeasurePreserving.ae (ae_restrict_of_ae (ae_warmTransportPositionEffect (H[s]) f))
  apply Lp.ext
  filter_upwards [ae_localCubeCutRestrict b S hQ hSub F,
    ae_localCubeCutRestrict b S hQ hSub f,
    ae_warmTransportPositionEffect (measurable_fst (measurableSet_insideClose b S s))
      (localCubeCutRestrict b S hQ hSub f), hIn, hOut, hEff] with p h₁ h₂ h₃ hp hpV h₄
  have he := lift_join_mem_close S hSub s p (mem_univ_pi.mp hp) hpV
  change localCubeCutRestrict b S hQ hSub F p = _
  change _ = F (J p) at h₁
  change _ = f (J p) at h₂
  rw [h₁, h₃, h₄]
  by_cases h : p.1 ∈ insideClose b S s
  · rw [indicator_of_mem (he.mpr h), indicator_of_mem (show p ∈ Prod.fst ⁻¹' insideClose b S s from h)]
    exact h₂.symm
  · rw [indicator_of_notMem (fun hh ↦ h (he.mp hh)),
      indicator_of_notMem (show p ∉ Prod.fst ⁻¹' insideClose b S s from h)]

omit [IsFiniteMeasure ((volume : Measure Coordinate).restrict Q)] in
private theorem cutInsideReindex_positionEffect (S : Finset (Fin b.particles)) (s : ℝ)
    (f : Lp ℂ 2 (cutInsideMeasure b S Q)) :
    cutInsideReindex b S Q (warmTransportPositionEffect (measurableSet_insideClose b S s) f) =
      warmTransportPositionEffect (measurableSet_warmTransportCartesianCloseSet S.card s)
        (cutInsideReindex b S Q f) := by
  let e : Fin S.card ≃ S := ((Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))).symm
  let R := MeasurableEquiv.piCongrLeft (fun _ : S ↦ Coordinate) e
  have hR : MeasurePreserving R
      (Measure.pi fun _ : Fin S.card ↦ (volume : Measure Coordinate).restrict Q) (cutInsideMeasure b S Q) :=
    (cutInsideMeasure_eq_pi b S Q).symm ▸ measurePreserving_piCongrLeft (fun _ : S ↦ volume.restrict Q) e
  let F := warmTransportPositionEffect (measurableSet_insideClose b S s) f
  have h₁ := Lp.coeFn_compMeasurePreserving F hR
  have h₂ := Lp.coeFn_compMeasurePreserving f hR
  have h₃ := hR.quasiMeasurePreserving.ae (ae_warmTransportPositionEffect (measurableSet_insideClose b S s) f)
  have h₄ := ae_warmTransportPositionEffect (measurableSet_warmTransportCartesianCloseSet S.card s)
    (cutInsideReindex b S Q f)
  have hPos (p : Fin S.card → Coordinate) (i : S) : R p i = p (e.symm i) := by
    simpa only [R, Equiv.apply_symm_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ Coordinate) e p (e.symm i))
  have hTest (p : Fin S.card → Coordinate) : R p ∈ insideClose b S s ↔
      p ∈ warmTransportCartesianCloseSet S.card s := by
    constructor
    · rintro ⟨i, j, hn, hd⟩
      exact ⟨e.symm i, e.symm j, fun h ↦ hn (e.symm.injective h), by simpa only [hPos] using hd⟩
    · rintro ⟨i, j, hn, hd⟩
      refine ⟨e i, e j, fun h ↦ hn (e.injective h), ?_⟩
      simpa only [hPos, Equiv.symm_apply_apply] using hd
  apply Lp.ext
  filter_upwards [h₁, h₂, h₃, h₄] with p hp₁ hp₂ hp₃ hp₄
  change cutInsideReindex b S Q F p = _
  change cutInsideReindex b S Q F p = F (R p) at hp₁
  change cutInsideReindex b S Q f p = f (R p) at hp₂
  rw [hp₁, hp₄, hp₃]
  by_cases h : p ∈ warmTransportCartesianCloseSet S.card s
  · rw [indicator_of_mem h, indicator_of_mem ((hTest p).mpr h), hp₂]
  · rw [indicator_of_notMem h, indicator_of_notMem (fun h' ↦ h ((hTest p).mp h'))]

variable {I J : Finset (Fin b.particles) → Type*} [∀ S, Countable (I S)]
  (A : ∀ S, HilbertBasis (I S) ℂ (Lp ℂ 2 (cutInsideMeasure b S Q)))
  (B : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S Q)))

private theorem cutBranchColumn_positionEffect (s : ℝ) (f : ConfigurationL2 b)
    (S : Finset (Fin b.particles)) (j : J S) :
    cutBranchColumn b hQ hSub B (warmTransportPositionEffect (H[s]) f) S j =
      warmTransportPositionEffect (measurableSet_warmTransportCartesianCloseSet S.card s)
        (cutBranchColumn b hQ hSub B f S j) := by
  unfold cutBranchColumn
  rw [localCubeCutRestrict_positionEffect b hQ hSub S s f]
  have hCol := localExchangeOutputColumn_positionEffect (μ := cutInsideMeasure b S Q)
    (ν := cutOutsideMeasure b S Q) (measurableSet_insideClose b S s)
    (localCubeCutRestrict b S hQ hSub f) (B S j)
  refine (congrArg (cutInsideReindex b S Q) hCol).trans ?_
  exact cutInsideReindex_positionEffect b (Q := Q) S s _

include A in
/-- The local effect measures the same close-position event on the full wave. -/
theorem cartesianCutWaveExpectation_closeEffect (s : ℝ) (f : ConfigurationL2 b) :
    (cartesianCutWaveExpectation b hQ hSub B f (warmTransportCartesianCloseEffect Q s)).re =
      ∫ X in E[s], ‖f X‖ ^ 2 := by
  let P := warmTransportCartesianCloseEffect Q s
  let e : LocalExpectation (CartesianCutFock Q) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ P).restrictScalars ℝ)
  let F := warmTransportPositionEffect (H[s]) f
  let C (S : Finset (Fin b.particles)) (j : J S) := cutBranchColumn b hQ hSub B f S j
  change e (∑ S : Finset (Fin b.particles), ∑' j, vectorExpectation (lp.single 2 S.card (C S j))) = _
  rw [map_sum, ← norm_sq_warmTransportPositionEffect (H[s]) f, ← sum_norm_localCubeCutRestrict_sq b hQ hSub F]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [e.map_tsum (summable_cartesianCutBranchExpectation b hQ hSub A B f S),
    ← (hasSum_cutBranchColumn_norm_sq b hQ hSub A B F S).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  change (⟪(lp.single 2 S.card (C S j) : CartesianCutFock Q), P (lp.single 2 S.card (C S j))⟫_ℂ).re = _
  rw [re_inner_warmTransportCartesianCloseEffect_single, cutBranchColumn_positionEffect]

include A in
private theorem cartesianCutSpectralExpectation_closeEffect {K : Type*}
    (p : K → ℝ) (f : K → ConfigurationL2 b) (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hf : ∀ i, ‖f i‖ = 1) (s : ℝ) :
    (cartesianCutSpectralExpectation b hQ hSub B p f (warmTransportCartesianCloseEffect Q s)).re =
      (spectralSpatialMeasure p f).real (E[s]) := by
  let P := warmTransportCartesianCloseEffect Q s
  let eval : LocalExpectation (CartesianCutFock Q) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ P).restrictScalars ℝ)
  have hS : Summable (fun i ↦ (p i : ℂ) • cartesianCutWaveExpectation b hQ hSub B (f i)) := by
    refine Summable.of_norm_bounded hs (fun i ↦ ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hp i)]
    refine mul_le_of_le_one_right (hp i) ((norm_cartesianCutWaveExpectation_le b hQ hSub A B _).trans ?_)
    rw [hf i, one_pow]
  have hpw : Summable (fun i ↦ p i * ‖f i‖ ^ 2) := by simpa only [hf, one_pow, mul_one] using hs
  change eval (∑' i, (p i : ℂ) • cartesianCutWaveExpectation b hQ hSub B (f i)) = _
  rw [eval.map_tsum hS, measureReal_def, spectralSpatialMeasure_apply p f hp hpw (H[s]),
    ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ mul_nonneg (hp i) (integral_nonneg fun _ ↦ sq_nonneg _))]
  apply tsum_congr
  intro i
  change ((p i : ℂ) * cartesianCutWaveExpectation b hQ hSub B (f i) P).re = _
  rw [Complex.re_ofReal_mul, cartesianCutWaveExpectation_closeEffect b hQ hSub A B]

include A in
/-- Exact Gibbs readout of the close-pair effect on the actual position law. -/
theorem canonicalCartesianCutExpectation_closeEffect (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (s : ℝ) :
    (canonicalCartesianCutExpectation b hQ hSub B v T (warmTransportCartesianCloseEffect Q s)).re =
      (canonicalHalfPositionMeasure b v T).real (E[s]) := by
  cases v with
  | bounded w =>
    rw [canonicalHalfPositionMeasure_bounded_eq_spectralSpatialMeasure]
    exact cartesianCutSpectralExpectation_closeEffect b hQ hSub A B _ _
      (fun i ↦ div_nonneg (boltzmannWeight_pos (boundedEigenenergy b w) T i).le hZ.le)
      ((boundedBoltzmannTrace b w T).1.div_const _)
      (fun i ↦ (boundedEigenbasis b w).orthonormal.norm_eq_one i) s
  | hardSphere a =>
    rw [canonicalHalfPositionMeasure_hardSphere_eq_spectralSpatialMeasure b a T hZ]
    exact cartesianCutSpectralExpectation_closeEffect b hQ hSub A B _ _
      (fun i ↦ div_nonneg (boltzmannWeight_pos (hardSphereEigenenergy b a) T i).le hZ.le)
      ((hardSphereBoltzmannTrace b a T).1.div_const _)
      (fun i ↦ (orthonormal_hardSphereEigenvector b a).norm_eq_one i) s

end Columns

/-- The two stationary position definitions coincide on the actual Gibbs law. -/
theorem warmTransport_canonicalCutLaw_eq_halfPosition (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) :
    canonicalCutLaw b v T = canonicalHalfPositionMeasure b v T := by
  let F (p : ConfigurationPath b.particles b.side) := p (1 : Time)
  let G := canonicalLoopHalfPath b T false
  have hF : Measurable F := (continuous_eval_const _).measurable
  have hG : Measurable G := measurable_canonicalLoopHalfPath b T false
  have hEnd : F ∘ G =ᵐ[canonicalLoopMeasure b v T] canonicalPhaseZeroConfiguration b := by
    filter_upwards [canonicalLoopHalfPath_endpoints_ae b v T false] with p h
    exact congrArg (fun q : LabelledEndpoints b ↦ q.2) h
  rw [← map_canonicalHalfPathMeasure_phase_eq_cutLaw b v T hZ (1 : Time),
    ← (measurePreserving_canonicalLoopHalfPath b v T false).map_eq]
  change ((canonicalLoopMeasure b v T).map G).map F = _
  rw [Measure.map_map hF hG, Measure.map_congr hEnd, map_canonicalLoopMeasure_phaseZeroConfiguration]

end
end BoseEinstein
