import BoseEinstein.OpenArmCanonicalSubperiodAcceptedArm
import BoseEinstein.OpenArmCanonicalSubperiodPairDeficits
import BoseEinstein.OpenArmRandomExteriorRetained

/-! # The physical endpoint model after terminal subperiod freezing -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (v : Interaction) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (S F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

/-- The two surviving arms with the same underlying mark index have
the same closed phase-zero positions. -/
def canonicalSubperiodRemainingPair (F : Finset (Fin b.particles)) (j : RemainingArm F) :
    {i : Fin b.particles // i ∉ F} :=
  ⟨j.val.1, j.property⟩

/-- The physical normalized one-arm measures and exact same-half pair
deficits at an observed frozen record. -/
def canonicalSubperiodEndpointModel (e : SubperiodFrozenMarkExterior b F) :
    OpenArmEndpointModel {i : Fin b.particles // i ∉ F} (Torus b.side) (RemainingArm F)
      (CanonicalSubperiodPair.Edge τ σ F) (fun _ ↦ CanonicalSubperiodLift b) :=
  OpenArmEndpointModel.ofIndividualKernels (canonicalSubperiodRemainingPair b F)
    (fun j ↦ (canonicalSubperiodAcceptedArmKernel b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j).comap (Prod.mk e) measurable_prodMk_left)
    (CanonicalSubperiodPair.ends τ σ F) Finset.univ (CanonicalSubperiodPair.deficit τ σ F v r)
    (CanonicalSubperiodPair.measurable_deficit τ σ F v r)
    (fun j a ↦ (CanonicalSubperiodPair.deficit_mem_Icc τ σ F v r j a).1)
    (fun j a ↦ (CanonicalSubperiodPair.deficit_mem_Icc τ σ F v r j a).2)

/-- The Markov sample of accepted arms, jointly measurable in the
outer record and the variable mark list. -/
def canonicalSubperiodJointSample :
    Kernel (SubperiodFrozenMarkExterior b F × UnfrozenMarkPositions b F)
      (RemainingArm F → CanonicalSubperiodLift b) :=
  openArmProductKernel fun j ↦ (canonicalSubperiodAcceptedArmKernel b v hr τ σ S F radius regularity
    clearance anchorCap visitorCap baseline fill j).comap (fun p ↦ (p.1, p.2 (canonicalSubperiodRemainingPair b F j)))
    (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd))

instance : IsMarkovKernel (canonicalSubperiodJointSample b v hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill) := by
  unfold canonicalSubperiodJointSample
  infer_instance

theorem canonicalSubperiodJointSample_eq (e : SubperiodFrozenMarkExterior b F) (u : UnfrozenMarkPositions b F) :
    canonicalSubperiodJointSample b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill (e, u) =
    (canonicalSubperiodEndpointModel b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill e).sample u := rfl

/-- The selection tilt of the actual normalized closed-arm endpoint
model is jointly measurable with the frozen record still random. -/
theorem measurable_canonicalSubperiodSelectionWeight (q : ℝ) (s : RemainingArm F → Bool) :
    Measurable (fun p : SubperiodFrozenMarkExterior b F × UnfrozenMarkPositions b F ↦
      (canonicalSubperiodEndpointModel b v hr τ σ S F radius regularity clearance
        anchorCap visitorCap baseline fill p.1).selectionWeight q s p.2) := by
  classical
  let κ := canonicalSubperiodJointSample b v hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill
  let d := CanonicalSubperiodPair.deficit τ σ F v r
  change Measurable (fun p ↦ cuttingLabelProbability (fun _ : RemainingArm F ↦ q) s *
    armInteractionExpansion (Finset.univ : Finset (CanonicalSubperiodPair.Edge τ σ F))
      (openArmSupport (CanonicalSubperiodPair.ends τ σ F)) q
      (fun G ↦ ∫ a, ∏ t ∈ G, d t (fun j ↦ a j.val) ∂κ p) s)
  unfold armInteractionExpansion
  refine measurable_const.mul (Finset.measurable_sum _ fun G _ ↦ ?_)
  split_ifs
  · apply measurable_const.mul
    have hWeight : Measurable (fun a : RemainingArm F → CanonicalSubperiodLift b ↦
        ∏ e ∈ G, d e (fun j ↦ a j.val)) :=
      Finset.measurable_prod _ (fun e _ ↦ (CanonicalSubperiodPair.measurable_deficit τ σ F v r e).comp
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val))
    exact ((hWeight.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  · exact measurable_const

private theorem pi_smul_finite {I X : Type*} [Fintype I] [MeasurableSpace X] (μ : I → Measure X)
    [∀ i, IsFiniteMeasure (μ i)] (c : I → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞) :
    (∏ i, c i) • Measure.pi μ = Measure.pi (fun i ↦ c i • μ i) := by
  have (i : I) : IsFiniteMeasure (c i • μ i) := (μ i).smul_finite (hc i)
  symm
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
  simp only [Measure.smul_apply, smul_eq_mul]

set_option maxHeartbeats 1200000 in
private theorem measurable_individualLiftedFactors (j : RemainingArm F)
    (e : SubperiodFrozenMarkExterior b F) :
    Measurable (fun a : CanonicalSubperiodLift b ↦
      canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inl j)) e.2 (fun _ ↦ a) *
        canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inl j)) e.2 (fun _ ↦ a)) := by
  let t (a : CanonicalSubperiodLift b) :
      (FrozenArm F → CanonicalSubperiodLift b) × (RemainingArm F → CanonicalSubperiodLift b) :=
    (e.2, fun _ ↦ a)
  have ht : Measurable t := measurable_const.prodMk (Measurable.of_eval fun _ ↦ measurable_id)
  let w (d : Fin 2) (a : CanonicalSubperiodLift b) :=
    canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inl j)) (t a).1 (t a).2
  have hD (d : Fin 2) : Measurable (w d) :=
    (measurable_canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inl j))).comp ht
  change Measurable (w 0 * w 1)
  exact (hD 0).mul (hD 1)

set_option maxHeartbeats 1400000 in
/-- The product of local endpoint densities scales the accepted
trajectory product to the exact physical product of tested arms. -/
theorem canonicalSubperiodEndpointModel_smul_sample_eq_actual
    (e : SubperiodFrozenMarkExterior b F) (u : UnfrozenMarkPositions b F) :
    let z := (splitCanonicalSubperiodFrozenMarks b F).symm (e, u)
    let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
    let G := D.dynamicGeometry baseline
    let w (j : RemainingArm F) := (G.allowedArms S F D.markPosition fill z j).indicator (fun a ↦
      canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inl j)) e.2 (fun _ ↦ a) *
        canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inl j)) e.2 (fun _ ↦ a))
    let h (j : RemainingArm F) := canonicalSubperiodArmHeat b r τ σ e.1.1 j.val
      (u (canonicalSubperiodRemainingPair b F j))
    let W (j : RemainingArm F) := canonicalSubperiodRecordedArmDensity b v hr τ σ S F radius
      regularity clearance anchorCap visitorCap baseline fill j (e, u (canonicalSubperiodRemainingPair b F j))
    (∏ j, W j) • (canonicalSubperiodEndpointModel b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill e).sample u =
      (∏ j, h j) • (Measure.pi (fun j : RemainingArm F ↦ canonicalSubperiodLiftKernel b hr τ σ j.val z.1)).withDensity
        (fun a ↦ ∏ j, w j (a j)) := by
  intro z D G w h W
  let K (j : RemainingArm F) := canonicalSubperiodLiftKernel b hr τ σ j.val z.1
  let M (j : RemainingArm F) := canonicalSubperiodAcceptedArmKernel b v hr τ σ S F radius regularity
    clearance anchorCap visitorCap baseline fill j (e, u (canonicalSubperiodRemainingPair b F j))
  have (j : RemainingArm F) : IsProbabilityMeasure (K j) := by unfold K; infer_instance
  have (j : RemainingArm F) : IsProbabilityMeasure (M j) := by unfold M; infer_instance
  have hKσ (j : RemainingArm F) : SigmaFinite (K j) := IsFiniteMeasure.toSigmaFinite (K j)
  have hB (j : RemainingArm F) (a : CanonicalSubperiodLift b) : w j a ≤ 1 := by
    let read (_ : Fin b.particles × Fin 2) (_ : Unit) (a : CanonicalSubperiodLift b) :=
      openArmPinnedSamplePath b.side r a.2
    have h₁ (d : Fin 2) :
        canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inl j)) e.2 (fun _ ↦ a) ≤ 1 :=
      (subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d) read
        (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)).factor_le_one
          subperiodArmInterval v r (.inr (.inl j)) ((), e.2) (fun _ ↦ a)
    exact (indicator_le_self' (fun _ _ ↦ bot_le) a).trans (mul_le_one' (h₁ 0) (h₁ 1))
  have (j : RemainingArm F) : IsFiniteMeasure ((K j).withDensity (w j)) := by
    refine isFiniteMeasure_of_le (K j) ?_
    calc
      _ ≤ (K j).withDensity 1 := withDensity_mono (Eventually.of_forall (hB j))
      _ = _ := withDensity_one
  have hWσ (j : RemainingArm F) : SigmaFinite ((K j).withDensity (w j)) :=
    IsFiniteMeasure.toSigmaFinite ((K j).withDensity (w j))
  have hMeas (j : RemainingArm F) : Measurable (w j) := by
    have hz : MeasurableSet (G.allowedArms S F D.markPosition fill z j) :=
      measurable_prodMk_left (G.measurableSet_recordedSectionArmAllowed S F D.markPosition
        D.measurable_markPositions fill j)
    exact (measurable_individualLiftedFactors b v τ σ F j e).indicator hz
  have hW (j : RemainingArm F) : W j ≠ ∞ :=
    canonicalSubperiodRecordedArmDensity_ne_top b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j _
  have hh (j : RemainingArm F) : h j ≠ ∞ := freeTorusHeatKernel_ne_top b.side hr _ _
  have hSingle (j : RemainingArm F) : W j • M j = h j • ((K j).withDensity (w j)) := by
    rw [show W j • M j = h j •
        ((canonicalSubperiodRecordedArmKernel b hr τ σ F j) (e, u (canonicalSubperiodRemainingPair b F j))).withDensity
          (fun a ↦ canonicalSubperiodRecordedArmWeight b v (r := r) τ σ S F radius regularity clearance
            anchorCap visitorCap baseline fill j ((e, u (canonicalSubperiodRemainingPair b F j)), a)) from
      canonicalSubperiodRecordedArmDensity_smul b v hr τ σ S F radius regularity clearance
        anchorCap visitorCap baseline fill j _]
    exact congrArg (h j • ·)
      (canonicalSubperiodRecordedArmKernel_withDensity_eq_actual b v hr τ σ S F radius regularity
        clearance anchorCap visitorCap baseline fill j e u)
  change (∏ j, W j) • Measure.pi M =
    (∏ j, h j) • (Measure.pi K).withDensity (fun a ↦ ∏ j, w j (a j))
  have hProd := @prodMeasure_withDensity_eq (RemainingArm F) (CanonicalSubperiodLift b) _ _ K hKσ w hMeas hWσ
  rw [pi_smul_finite M W hW, ← hProd,
    pi_smul_finite (fun j ↦ (K j).withDensity (w j)) h hh]
  exact congrArg Measure.pi (funext hSingle)

set_option maxHeartbeats 1900000 in
/-- Integrating the exact tested and interacting subperiod arms produces
the product of their one-arm endpoint densities times the positive
expansion's interaction weight at the observed exterior. -/
theorem canonicalSubperiodEndpointModel_terminal_moment
    (e : SubperiodFrozenMarkExterior b F) (u : UnfrozenMarkPositions b F) :
    let z := (splitCanonicalSubperiodFrozenMarks b F).symm (e, u)
    let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
    let G := D.dynamicGeometry baseline
    let L (a : RemainingArm F → CanonicalSubperiodLift b) :=
      (∏ k : Sym2 (RemainingArm F), canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inr k)) e.2 a) *
        ∏ k : Sym2 (RemainingArm F), canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inr k)) e.2 a
    let h (j : RemainingArm F) := canonicalSubperiodArmHeat b r τ σ e.1.1 j.val
      (u (canonicalSubperiodRemainingPair b F j))
    let W (j : RemainingArm F) := canonicalSubperiodRecordedArmDensity b v hr τ σ S F radius
      regularity clearance anchorCap visitorCap baseline fill j (e, u (canonicalSubperiodRemainingPair b F j))
    (∏ j, h j) *
        (∫⁻ a, (univ.pi (G.allowedArms S F D.markPosition fill z)).indicator (fun y ↦
            (∏ j : RemainingArm F, (canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inl j))
                e.2 (fun _ ↦ y j) * canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inl j))
                e.2 (fun _ ↦ y j))) * L y) a
          ∂(Measure.pi (fun j : RemainingArm F ↦ canonicalSubperiodLiftKernel b hr τ σ j.val z.1))) =
      (∏ j, W j) * ENNReal.ofReal ((canonicalSubperiodEndpointModel b v hr τ σ S F radius regularity clearance
        anchorCap visitorCap baseline fill e).interactionWeight u) := by
  intro z D G L h W
  let Ω := RemainingArm F → CanonicalSubperiodLift b
  let m := canonicalSubperiodEndpointModel b v hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill e
  let raw (j : RemainingArm F) (a : CanonicalSubperiodLift b) :=
    canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inl j)) e.2 (fun _ ↦ a) *
      canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inl j)) e.2 (fun _ ↦ a)
  let T := G.allowedArms S F D.markPosition fill z
  let g (a : Ω) : ℝ := ∏ j : CanonicalSubperiodPair.Edge τ σ F,
    (1 - CanonicalSubperiodPair.deficit τ σ F v r j (fun k ↦ a k.val))
  let w (a : Ω) := ∏ j, (T j).indicator (raw j) (a j)
  let μ := Measure.pi (fun j : RemainingArm F ↦ canonicalSubperiodLiftKernel b hr τ σ j.val z.1)
  have hL (a : Ω) : L a = ENNReal.ofReal (g a) := by
    rw [show L a =
      (∏ k : Sym2 (RemainingArm F), canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inr k)) e.2 a) *
        ∏ k : Sym2 (RemainingArm F), canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inr k)) e.2 a from rfl,
      CanonicalSubperiodPair.prod_liftedFactor_half τ σ F v r 0 e.2 a,
      CanonicalSubperiodPair.prod_liftedFactor_half τ σ F v r 1 e.2 a]
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ sub_nonneg.mpr
      (CanonicalSubperiodPair.deficit_mem_Icc τ σ F v r j _).2), Fintype.prod_sigma, Fin.prod_univ_two]
  have hMask (a : Ω) :
      (univ.pi T).indicator (fun y ↦ (∏ j, raw j (y j)) * L y) a = w a * ENNReal.ofReal (g a) := by
    rw [← hL a]
    by_cases ha : a ∈ univ.pi T
    · rw [indicator_of_mem ha]
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦ (indicator_of_mem (mem_univ_pi.mp ha j) _).symm
    · have hb : ∃ j, a j ∉ T j := not_forall.mp (ha ∘ mem_univ_pi.mpr)
      obtain ⟨j, hj⟩ := hb
      rw [indicator_of_notMem ha, show w a = 0 from Finset.prod_eq_zero (Finset.mem_univ j)
        (indicator_of_notMem hj _), zero_mul]
  have hg : Measurable g := Finset.measurable_prod _ (fun j _ ↦ measurable_const.sub
    ((CanonicalSubperiodPair.measurable_deficit τ σ F v r j).comp
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val)))
  have hg₀ (a : Ω) : 0 ≤ g a := Finset.prod_nonneg (fun j _ ↦
    sub_nonneg.mpr (CanonicalSubperiodPair.deficit_mem_Icc τ σ F v r j _).2)
  have hg₁ (a : Ω) : g a ≤ 1 := Finset.prod_le_one₀
    (fun j _ ↦ sub_nonneg.mpr (CanonicalSubperiodPair.deficit_mem_Icc τ σ F v r j _).2)
    (fun j _ ↦ sub_le_self _ (CanonicalSubperiodPair.deficit_mem_Icc τ σ F v r j _).1)
  have hw : Measurable w := by
    apply Finset.measurable_prod
    intro j _
    have hAllowed : MeasurableSet (T j) := measurable_prodMk_left
      (G.measurableSet_recordedSectionArmAllowed S F D.markPosition D.measurable_markPositions fill j)
    exact ((measurable_individualLiftedFactors b v τ σ F j e).indicator hAllowed).comp
      (measurable_pi_apply j)
  have hLaw : IsProbabilityMeasure (m.sample u) := m.markov.isProbabilityMeasure u
  have hgInt : Integrable g (m.sample u) := Integrable.of_bound hg.aestronglyMeasurable 1
    (Eventually.of_forall fun a ↦ by rw [Real.norm_of_nonneg (hg₀ a)]; exact hg₁ a)
  have hgMoment : (∫⁻ a, ENNReal.ofReal (g a) ∂m.sample u) = ENNReal.ofReal (m.interactionWeight u) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgInt (Eventually.of_forall hg₀)]
    rfl
  have hScale : (∏ j, W j) • m.sample u = (∏ j, h j) • μ.withDensity w :=
    canonicalSubperiodEndpointModel_smul_sample_eq_actual b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill e u
  change (∏ j, h j) *
    (∫⁻ a, (univ.pi T).indicator (fun y ↦ (∏ j, raw j (y j)) * L y) a ∂μ) = _
  simp_rw [hMask]
  have hWith : (∫⁻ a, ENNReal.ofReal (g a) ∂μ.withDensity w) =
      ∫⁻ a, w a * ENNReal.ofReal (g a) ∂μ :=
    lintegral_withDensity_eq_lintegral_mul μ hw hg.ennreal_ofReal
  rw [← hWith]
  calc
    _ = ∫⁻ a, ENNReal.ofReal (g a) ∂(∏ j, h j) • μ.withDensity w := by
      rw [lintegral_smul_measure, smul_eq_mul]
    _ = _ := by rw [← hScale, lintegral_smul_measure, smul_eq_mul, hgMoment]

end
end BoseEinstein
