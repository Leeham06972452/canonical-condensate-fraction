import BoseEinstein.WholePeriodArmQualityFromFreeze

/-! # The whole-period kernel with the actual physical freeze quality test -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OAI.HardSphere.Wiener (Time)
open scoped ENNReal

noncomputable section

namespace OpenArmPhysicalFreezeLayout

variable {I B P V : Type*} {L : SideLength} (H : OpenArmPhysicalFreezeLayout I B P V L)

/-- The actual individual freeze checks on a fixed pinned draw, together
with the exclusion of distinct equal-phase self-contacts. -/
def testedArmGood (b : B) (a x : Point) (period radius : ℝ) : Set Noise :=
  {ω | ¬ H.context.armIrregular (b, a, x, ω) ∧ ¬ H.context.armUnconfined (b, a, x, ω) ∧
    ¬ H.context.endpointFar (b, a, x, ω) (localTorusPositionProject L x) ∧
    ω ∉ deletionArmSelfContact H.duration period a x radius}

theorem measurableSet_testedArmGood (b : B) (a x : Point) (period radius : ℝ) :
    MeasurableSet (H.testedArmGood b a x period radius) := by
  let Q (J : Set ℝ) : Set Noise := {ω | MarkedSegment.RegularPiece H.u
    (fun s ↦ (WithLp.toLp 2 (openArmPinnedEval H.duration H.clock (a, x, ω) s) : Position)) J}
  let C := openArmConfined H.duration a x (10 * H.r)
  let E : Set Noise := {ω : Noise | ¬ (6 * H.r <
    torusDistance L (localTorusPositionProject L a) (localTorusPositionProject L x))}
  let S := deletionArmSelfContact H.duration period a x radius
  have hQ (J : Set ℝ) : MeasurableSet (Q J) :=
    (measurableSet_openArmPinnedRegular H.duration H.u H.clock J).preimage
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hSet : H.testedArmGood b a x period radius =
      (⋂ J ∈ (H.elementaryIntervals b : Set (Set ℝ)), Q J) ∩ C ∩ E ∩ Sᶜ := by
    ext ω
    simp only [testedArmGood, context, Q, C, E, S, openArmPhysicalAnchor, mem_ofPred_eq,
      not_not, mem_iInter, Finset.mem_coe, mem_inter_iff, mem_compl_iff]
    tauto
  rw [hSet]
  exact (((MeasurableSet.biInter (H.elementaryIntervals b).finite_toSet.countable (fun J _ ↦ hQ J)).inter
    (measurableSet_openArmConfined H.duration a x _)).inter (MeasurableSet.const _)).inter
    (measurableSet_deletionArmSelfContact H.duration period a x radius).compl

theorem deletionArmGood_subset_testedArmGood
    (b : B) (a x : Point) (period radius : ℝ)
    (hClock : H.clock = openArmElapsedClock H.duration)
    (hIntervals : ∀ J ∈ H.elementaryIntervals b, J ⊆ Icc 0 H.duration)
    (ht : 0 < H.duration) (hu : 0 < H.u) (hu₁ : H.u ≤ 1) (hr : 0 ≤ H.r)
    (hWidth : H.u ^ (1 / 4 : ℝ) ≤ H.duration)
    (hChord : openArmLiftedNorm (x - a) ≤ 6 * H.r)
    (hCoarse : 6 * H.r * H.u ^ (1 / 4 : ℝ) ≤ H.duration * (H.u ^ (1 / 16 : ℝ) / 20))
    (hFine : 6 * H.r * H.u ^ (7 / 4 : ℝ) ≤ H.duration * (H.u ^ (4 / 5 : ℝ) / 2)) :
    deletionArmGood H.duration period a x H.r H.u radius ⊆ H.testedArmGood b a x period radius := by
  intro ω hω
  obtain ⟨hR, hC, hE⟩ :=
    H.physical_quality_of_deletionArmGood b a x ω hClock hIntervals ht hu hu₁ hr hWidth hChord hCoarse hFine hω
  exact ⟨hR, hC, hE, hω.2⟩

end OpenArmPhysicalFreezeLayout

namespace OpenArmBathMesh

variable {F J : Type*} [Fintype F] (m : OpenArmBathMesh F J)

/-- A larger admissible event gives a larger retained lifted kernel. -/
theorem retainedLiftedKernel_mono_good
    (L : SideLength) (interaction : Interaction) (phaseLaw : F → Measure (Time × Time))
    (t : ℝ) (a x : Point) (frozen : F → Time → Point) {good tested : Set Noise} (h : good ⊆ tested) :
    m.retainedLiftedKernel L interaction phaseLaw t a x frozen good ≤
      m.retainedLiftedKernel L interaction phaseLaw t a x frozen tested := by
  unfold retainedLiftedKernel
  apply mul_le_mul_of_nonneg_left (lintegral_mono ?_) bot_le
  cases interaction
  · simp only [torusWeight, openArmBathSoftWeight]
    exact indicator_le_indicator_of_subset h (fun _ ↦ bot_le)
  · simp only [torusWeight]
    exact indicator_le_indicator_of_subset (fun _ hω ↦ ⟨h hω.1, hω.2⟩) (fun _ ↦ bot_le)

/-- The single retained lift is always dominated by the physical free
torus heat kernel, including under the exact tested event. -/
theorem retainedLiftedKernel_le_freeTorusHeatKernel
    (L : SideLength) (interaction : Interaction) (phaseLaw : F → Measure (Time × Time))
    (t : ℝ) (a x : Point) (frozen : F → Time → Point) (tested : Set Noise) :
    m.retainedLiftedKernel L interaction phaseLaw t a x frozen tested ≤
      freeTorusHeatKernel L t (localTorusPositionProject L a) (localTorusPositionProject L x) := by
  have hAverage : (∫⁻ ω, m.torusWeight L interaction phaseLaw
      (fun β s ↦ leg t a x β s) frozen tested ω ∂law) ≤ 1 := by
    have h := lintegral_mono (μ := law)
      (m.torusWeight_le_one L interaction phaseLaw (fun β s ↦ leg t a x β s) frozen tested)
    simpa only [lintegral_const, measure_univ, mul_one] using h
  calc
    _ ≤ deletionArmDirectGaussian t (fun j ↦ x j - a j) := by
      unfold retainedLiftedKernel
      exact (mul_le_mul_of_nonneg_left hAverage bot_le).trans_eq (mul_one _)
    _ ≤ _ := deletionArmDirectGaussian_le_freeTorusHeatKernel_of_lift L t _ _ _
      (fun j ↦ by rw [AddCircle.coe_sub]; rfl)

end OpenArmBathMesh

namespace MarkedSegment.WholePeriodBath

variable {F ι I B P V : Type*} {side : SideLength} {k : ℕ}

/-- Explicit rejection probability for the actual individual freeze
test on a whole-period pinned path with the centered lifted chord. -/
theorem exists_testedArmGood_compl_le (H : OpenArmPhysicalFreezeLayout I B P V side) (id : B) :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧
    ∀ {β T b radius : ℝ}, 0 < β → 0 < H.r → 0 < H.u → 0 < b →
      0 ≤ radius → radius ≤ H.u ^ (4 / 5 : ℝ) → ∀ k : ℕ,
      H.duration = armDuration β k → H.duration ≤ T → H.duration ≤ b * H.r ^ 2 →
      H.u < diluteThreshold β H.duration H.r →
      H.clock = openArmElapsedClock H.duration →
      (∀ J ∈ H.elementaryIntervals id, J ⊆ Icc 0 H.duration) →
      ∀ a x : Point, openArmLiftedNorm (x - a) ≤ 6 * H.r →
      law (H.testedArmGood id a x β radius)ᶜ ≤ qualityLoss c M T β b k H.u := by
  obtain ⟨c, M, hc, hM, hQuality⟩ := exists_qualityLoss_deletionArmGood
  refine ⟨c, M, hc, hM, ?_⟩
  intro β T b radius hβ hr hu hb hR₀ hR k ht hT hTime huCap hClock hIntervals a x hChord
  have hPos : 0 < H.duration := ht ▸ armDuration_pos hβ k
  have hScales := diluteTimeBounds_of_lt_threshold hβ hPos hr hu huCap
  have hHalf : β / 2 ≤ H.duration := by
    rw [ht, armDuration]
    have hN : (1 : ℝ) ≤ halfPieces k := by exact_mod_cast halfPieces_pos k
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ β / 2)
  have hWidth : H.u ^ (1 / 4 : ℝ) ≤ H.duration := by
    have hU := Real.rpow_nonneg hu.le (1 / 4 : ℝ)
    linarith only [hScales.width, hU, hHalf]
  have hSubset := H.deletionArmGood_subset_testedArmGood id a x β radius
    hClock hIntervals hPos hu hScales.u_le_one hr.le hWidth hChord hScales.coarse_drift hScales.fine_drift
  have hLoss := hQuality hβ hr hu hb hR₀ hR k (ht ▸ hT) (ht ▸ hTime) (ht ▸ huCap) a x hChord
  exact (measure_mono (compl_subset_compl.mpr hSubset)).trans (ht.symm ▸ hLoss)

/-- The quantitative kernel bound with the actual pinned freeze test.
The explicit cutoff supplies the buffers and drifts, and the quality
budget is the checked probability loss of the lifted bridge. -/
theorem exists_retainedLiftedKernel_bounds_of_freezeQuality
    [Fintype F] (L : Layout F ι k) (H : OpenArmPhysicalFreezeLayout I B P V side) (id : B) :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧
    ∀ (interaction : Interaction) {β T b gap frozenBound : ℝ}
      (hβ : 0 < β) (hr : 0 < H.r) (hu : 0 < H.u)
      (huCap : H.u < diluteThreshold β (armDuration β k) H.r),
      let t := armDuration β k
      let scales := diluteTimeBounds_of_lt_threshold hβ (armDuration_pos hβ k) hr hu huCap
      let G := L.diluteGeometry hβ hu.le scales.width
      let C := 3 * (Fintype.card F : ℝ) * (halfPieces k : ℝ)
      let loss := qualityLoss c M T β b k H.u + DeletionArmBathGeometry.bathLoss T C H.u
      ∀ (a x : Point),
      0 < b → H.duration = t → t ≤ T → t ≤ b * H.r ^ 2 →
      H.clock = openArmElapsedClock H.duration →
      (∀ J ∈ H.elementaryIntervals id, J ⊆ Icc 0 H.duration) →
      openArmLiftedNorm (x - a) ≤ 6 * H.r →
      (∀ f, RegularPiece H.u (L.frozen f) (Icc 0 (β / 2))) →
      H.u ^ (1 / 16 : ℝ) ≤ gap →
      (∀ f c, L.outerCut c ≠ L.frozenCut f (L.bathPin f c) →
        gap ≤ torusDistance side (localTorusPositionProject side (if c then x else a))
          (localTorusPositionProject side (G.lift f (G.pin f c)))) →
      confinementRange interaction ≤ H.u ^ (4 / 5 : ℝ) →
      (∀ f s v, G.overlap f s v → openArmLiftedNorm (G.lift f v - a) ≤ frozenBound) →
      10 * H.r + frozenBound ≤ side.val / 2 →
      let kernel := (G.mesh T H.u).retainedLiftedKernel side interaction (L.phaseLaw β) t a x G.lift
        (H.testedArmGood id a x β (confinementRange interaction))
      (1 - loss) * deletionArmDirectGaussian t (fun j ↦ x j - a j) ≤ kernel ∧
        kernel ≤ freeTorusHeatKernel side t (localTorusPositionProject side a) (localTorusPositionProject side x) := by
  obtain ⟨c, M, hc, hM, hQuality⟩ := exists_qualityLoss_deletionArmGood
  refine ⟨c, M, hc, hM, ?_⟩
  intro interaction β T b gap frozenBound hβ hr hu huCap t scales G C loss a x hb ht hT hTime hClock hIntervals
    hChord hFrozen hGapMin hGap hR hLift hRoom
  let R := confinementRange interaction
  have hR₀ := (confinementRange_pos interaction).le
  have hQual := hQuality hβ hr hu hb hR₀ hR k hT hTime huCap a x hChord
  have hPinGap : R + 2 * (H.u ^ (1 / 16 : ℝ) / 10) < gap / 2 :=
    (lt_of_le_of_lt (add_le_add_left hR _) scales.pin_gap).trans_le
      (div_le_div_of_nonneg_right hGapMin (by norm_num : (0 : ℝ) ≤ 2))
  have hPhysical := L.retainedLiftedKernel_bounds_of_physical side interaction hβ hu scales.u_le_one
    scales.width a x hr.le hChord (qualityLoss c M T β b k H.u) (1 - loss)
    hT scales.coarse_drift scales.fine_drift hFrozen hGap hPinGap hR hLift hRoom hQual le_rfl
  have hHalf : β / 2 ≤ t := by
    have hN : (1 : ℝ) ≤ halfPieces k := by exact_mod_cast halfPieces_pos k
    change β / 2 ≤ (halfPieces k : ℝ) * (β / 2)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ β / 2)
  have hWidth : H.u ^ (1 / 4 : ℝ) ≤ t := by
    have hU := Real.rpow_nonneg hu.le (1 / 4 : ℝ)
    linarith only [scales.width, hU, hHalf]
  have hSub : deletionArmGood t β a x H.r H.u R ⊆ H.testedArmGood id a x β R := by
    rw [← ht]
    exact H.deletionArmGood_subset_testedArmGood id a x β R hClock hIntervals
      (ht ▸ armDuration_pos hβ k) hu scales.u_le_one hr.le (ht ▸ hWidth) hChord
      (ht ▸ scales.coarse_drift) (ht ▸ scales.fine_drift)
  refine ⟨hPhysical.1.trans ((G.mesh T H.u).retainedLiftedKernel_mono_good side interaction
    (L.phaseLaw β) t a x G.lift hSub), ?_⟩
  exact (G.mesh T H.u).retainedLiftedKernel_le_freeTorusHeatKernel side interaction (L.phaseLaw β)
    t a x G.lift (H.testedArmGood id a x β R)

end MarkedSegment.WholePeriodBath
end
end BoseEinstein
