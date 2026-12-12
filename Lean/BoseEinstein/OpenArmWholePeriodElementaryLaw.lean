import BoseEinstein.OpenArmCanonicalTwoCutChainArray
import BoseEinstein.OpenArmPinnedPathReverse
import BoseEinstein.MarkedSegmentWholePeriodRelinking

/-! # The canonical elementary paths in chronological whole-period slots -/

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal BigOperators

noncomputable section

abbrev WholePeriodPathArray (b : Box) := Bool × Fin b.particles → ConfigurationPath 1 b.side

private abbrev WholePeriodHalfArray (b : Box) := Fin b.particles → ConfigurationPath 1 b.side

private def assembleWholePeriodPaths (b : Box) (a : WholePeriodHalfArray b × WholePeriodHalfArray b) :
    WholePeriodPathArray b :=
  fun p ↦ if p.1 then a.1 p.2 else a.2 p.2

private theorem measurable_assembleWholePeriodPaths (b : Box) : Measurable (assembleWholePeriodPaths b) := by
  apply measurable_pi_iff.mpr
  rintro ⟨c, i⟩
  cases c
  · exact (measurable_pi_apply i).comp measurable_snd
  · exact (measurable_pi_apply i).comp measurable_fst

private theorem map_assembleWholePeriodPaths (b : Box)
    (μ ν : Fin b.particles → Measure (ConfigurationPath 1 b.side))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (assembleWholePeriodPaths b) =
      Measure.pi (fun p : Bool × Fin b.particles ↦ if p.1 then μ p.2 else ν p.2) := by
  have hFinite (p : Bool × Fin b.particles) :
      SigmaFinite (if p.1 then μ p.2 else ν p.2) := by
    split <;> infer_instance
  symm
  apply Measure.pi_eq
  intro s hs
  have hPre : (assembleWholePeriodPaths b) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (fun i ↦ s (true, i))) ×ˢ (Set.univ.pi (fun i ↦ s (false, i))) := by
    ext a
    change ((assembleWholePeriodPaths b) a ∈ Set.univ.pi s) ↔
      a.1 ∈ Set.univ.pi (fun i ↦ s (true, i)) ∧ a.2 ∈ Set.univ.pi (fun i ↦ s (false, i))
    simp only [Set.mem_univ_pi]
    constructor
    · intro ha
      exact ⟨fun i ↦ ha (true, i), fun i ↦ ha (false, i)⟩
    · rintro ⟨h₁, h₂⟩ ⟨c, i⟩
      cases c
      · exact h₂ i
      · exact h₁ i
  rw [Measure.map_apply (measurable_assembleWholePeriodPaths b) (MeasurableSet.univ_pi hs),
    hPre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fintype.prod_prod_type,
    Fintype.prod_bool]
  rfl

/-- The first midpoint-oriented branch has to be reversed to read the
physical half-period from phase zero to the midpoint. -/
def wholePeriodChronologicalPaths (b : Box)
    (a : WholePeriodHalfArray b × WholePeriodHalfArray b) : WholePeriodPathArray b :=
  assembleWholePeriodPaths b ((fun i ↦ reverseConfigurationPath 1 b.side (a.1 i)), a.2)

theorem measurable_wholePeriodChronologicalPaths (b : Box) : Measurable (wholePeriodChronologicalPaths b) :=
  (measurable_assembleWholePeriodPaths b).comp
    ((measurable_pi_iff.mpr fun i ↦ (reverseConfigurationPath_continuous 1 b.side).measurable.comp
      ((measurable_pi_apply i).comp measurable_fst)).prodMk measurable_snd)

/-- The phase-zero configurations use the first-cut assignment. The
midpoint configurations use the fixed physical leg labels. -/
def wholePeriodVertexPosition (b : Box) (τ : Equiv.Perm (Fin b.particles))
    (e : LabelledEndpoints b) (s : Bool × Fin b.particles) : Torus b.side :=
  if s.1 then relabelConfiguration b τ e.2 s.2 else e.1 s.2

/-- The chronological fixed endpoint pair at an elementary slot, using
the original physical edge and the relative closing permutation. -/
def wholePeriodSlotEndpoints (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (e : LabelledEndpoints b) (s : Bool × Fin b.particles) : LabelledEndpoints ⟨1, b.side⟩ :=
  let p := MarkedSegment.originalWholePeriodEdge (τ.symm * σ) s
  (fun _ ↦ wholePeriodVertexPosition b τ e p.1, fun _ ↦ wholePeriodVertexPosition b τ e p.2)

theorem wholePeriodSlotEndpoints_true (b : Box) (τ σ : Equiv.Perm (Fin b.particles)) (e : LabelledEndpoints b)
    (i : Fin b.particles) :
    wholePeriodSlotEndpoints b τ σ e (true, i) =
      (openArmSingletonEndpoints b (e.1, relabelConfiguration b τ e.2) i).swap := rfl

theorem wholePeriodSlotEndpoints_false (b : Box) (τ σ : Equiv.Perm (Fin b.particles)) (e : LabelledEndpoints b)
    (i : Fin b.particles) :
    wholePeriodSlotEndpoints b τ σ e (false, i) =
      openArmSingletonEndpoints b (e.1, relabelConfiguration b σ e.2) i := by
  apply Prod.ext
  · rfl
  · funext j
    change relabelConfiguration b τ e.2 ((τ.symm * σ) i) = relabelConfiguration b σ e.2 i
    simp only [relabelConfiguration_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]

/-- The free pinned path of one elementary piece, multiplied by the
free heat density at its two outer endpoints. -/
def wholePeriodElementaryPinnedMeasure (b : Box) (d : {t : ℝ // 0 < t}) (e : LabelledEndpoints b) :
    Measure (ConfigurationPath b.particles b.side) :=
  bridgeEndpointKernel b d.val (fun _ ↦ 1) e • freePinnedPathLaw b d.val e

instance wholePeriodElementaryPinnedMeasure_isFinite (b : Box) (d : {t : ℝ // 0 < t}) (e : LabelledEndpoints b) :
    IsFiniteMeasure (wholePeriodElementaryPinnedMeasure b d e) := by
  have := isProbabilityMeasure_freePinnedPathLaw b d.property e
  constructor
  rw [wholePeriodElementaryPinnedMeasure, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact (freeEndpointKernel_pos_ne_top b d.property e).2.lt_top

theorem openArmCutPinnedMeasure_nil (b : Box) (d : {t : ℝ // 0 < t}) (e : LabelledEndpoints b) :
    (openArmCutPinnedMeasure b d [] e : Measure (ConfigurationPath b.particles b.side)) =
      wholePeriodElementaryPinnedMeasure b d e := by
  rw [openArmCutPinnedMeasure, openArmCutPinnedKernel_apply]
  exact congrArg (fun μ ↦ bridgeEndpointKernel b d.val (fun _ ↦ 1) e • μ) Measure.map_id

private theorem map_wholePeriodElementaryPinnedMeasure_reverse (b : Box) (d : {t : ℝ // 0 < t})
    (e : LabelledEndpoints b) :
    (wholePeriodElementaryPinnedMeasure b d e).map (reverseConfigurationPath b.particles b.side) =
      wholePeriodElementaryPinnedMeasure b d e.swap := by
  have hK : bridgeEndpointKernel b d.val (fun _ ↦ 1) e =
      bridgeEndpointKernel b d.val (fun _ ↦ 1) e.swap :=
    bridgeEndpointKernel_comp_reverse b d.val e measurable_const
  rw [wholePeriodElementaryPinnedMeasure, wholePeriodElementaryPinnedMeasure, Measure.map_smul _
    (reverseConfigurationPath_continuous b.particles b.side).measurable.aemeasurable,
    map_freePinnedPathLaw_reverse, hK]

/-- The heat-scaled elementary branch measures become the product of
the chronological pinned laws at the physical slot endpoints. -/
theorem map_wholePeriodChronologicalPaths (b : Box) (d : {t : ℝ // 0 < t})
    (τ σ : Equiv.Perm (Fin b.particles)) (e : LabelledEndpoints b) :
    ((openArmBranchChainArrayMeasure b d [] (e.1, relabelConfiguration b τ e.2)).prod
      (openArmBranchChainArrayMeasure b d [] (e.1, relabelConfiguration b σ e.2))).map
      (wholePeriodChronologicalPaths b) =
    Measure.pi (fun s ↦ wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d (wholePeriodSlotEndpoints b τ σ e s)) := by
  let e₁ := (e.1, relabelConfiguration b τ e.2)
  let e₂ := (e.1, relabelConfiguration b σ e.2)
  let m₁ (i : Fin b.particles) := wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d
    (openArmSingletonEndpoints b e₁ i)
  let m₂ (i : Fin b.particles) := wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d
    (openArmSingletonEndpoints b e₂ i)
  let m₁' (i : Fin b.particles) := wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d
    ((openArmSingletonEndpoints b e₁ i).swap)
  let R := reverseConfigurationPath 1 b.side
  let A (p : WholePeriodHalfArray b) (i : Fin b.particles) := R (p i)
  have hR : Measurable R := (reverseConfigurationPath_continuous 1 b.side).measurable
  have hA : Measurable A := measurable_pi_iff.mpr fun i ↦ hR.comp (measurable_pi_apply i)
  have (i : Fin b.particles) : IsFiniteMeasure (m₁ i) :=
    wholePeriodElementaryPinnedMeasure_isFinite ⟨1, b.side⟩ d _
  have (i : Fin b.particles) : IsFiniteMeasure (m₂ i) :=
    wholePeriodElementaryPinnedMeasure_isFinite ⟨1, b.side⟩ d _
  have (i : Fin b.particles) : IsFiniteMeasure (m₁' i) :=
    wholePeriodElementaryPinnedMeasure_isFinite ⟨1, b.side⟩ d _
  have hM (i : Fin b.particles) : (m₁ i).map R = m₁' i :=
    map_wholePeriodElementaryPinnedMeasure_reverse ⟨1, b.side⟩ d (openArmSingletonEndpoints b e₁ i)
  have (i : Fin b.particles) : SigmaFinite ((m₁ i).map R) := by rw [hM i]; infer_instance
  have hArray : (Measure.pi m₁).map A = Measure.pi m₁' := by
    change (Measure.pi m₁).map (fun p i ↦ R (p i)) = _
    rw [Measure.pi_map_pi (fun _ ↦ hR.aemeasurable)]
    congr 1
    exact funext hM
  change ((Measure.pi (fun i ↦ (openArmCutPinnedMeasure ⟨1, b.side⟩ d [] (openArmSingletonEndpoints b e₁ i) :
      Measure (ConfigurationPath 1 b.side)))).prod
      (Measure.pi (fun i ↦ (openArmCutPinnedMeasure ⟨1, b.side⟩ d [] (openArmSingletonEndpoints b e₂ i) :
        Measure (ConfigurationPath 1 b.side))))).map
        (assembleWholePeriodPaths b ∘ Prod.map A id) = _
  simp_rw [openArmCutPinnedMeasure_nil]
  change ((Measure.pi m₁).prod (Measure.pi m₂)).map (assembleWholePeriodPaths b ∘ Prod.map A id) = _
  rw [← Measure.map_map (measurable_assembleWholePeriodPaths b) (hA.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hA measurable_id, Measure.map_id, hArray, map_assembleWholePeriodPaths]
  congr 1
  funext s
  rcases s with ⟨c, i⟩
  cases c
  · rw [wholePeriodSlotEndpoints_false]
    rfl
  · rw [wholePeriodSlotEndpoints_true]
    rfl

/-- The original configurations and the elementary chronological
path in each phase-and-label slot of a two-cut loop sample. -/
def fixedTwoCutChronologicalPaths (b : Box) (d : {t : ℝ // 0 < t})
    (τ σ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b) :
    LabelledEndpoints b × WholePeriodPathArray b :=
  (p.1, wholePeriodChronologicalPaths b (fixedTwoCutChainArrays b d [] τ σ p).2)

theorem measurable_fixedTwoCutChronologicalPaths (b : Box) (d : {t : ℝ // 0 < t})
    (τ σ : Equiv.Perm (Fin b.particles)) :
    Measurable (fixedTwoCutChronologicalPaths b d τ σ) :=
  measurable_fst.prodMk ((measurable_wholePeriodChronologicalPaths b).comp
    (measurable_fixedTwoCutChainArrays b d [] τ σ).snd)

/-- The physical interaction weights of the two complete chronological
halves, reconstructed from their one-particle paths. -/
def wholePeriodChronologicalInteraction (b : Box) (v : Interaction) (t : ℝ)
    (a : WholePeriodPathArray b) : ℝ≥0∞ :=
  interactionPathWeight b v t ((openArmSingletonPathEquiv b).symm (fun i ↦ a (true, i))) *
    interactionPathWeight b v t ((openArmSingletonPathEquiv b).symm (fun i ↦ a (false, i)))

theorem measurable_wholePeriodChronologicalInteraction (b : Box) (v : Interaction) (t : ℝ) :
    Measurable (wholePeriodChronologicalInteraction b v t) := by
  have hHalf (c : Bool) : Measurable (fun a : WholePeriodPathArray b ↦ fun i ↦ a (c, i)) :=
    measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (c, i))
  have hW := (measurable_interactionPathWeight b v t).comp (openArmSingletonPathEquiv b).symm.measurable
  exact (hW.comp (hHalf true)).mul (hW.comp (hHalf false))

private theorem interactionPathWeight_reverse_wholePeriod (b : Box) (v : Interaction) (t : ℝ)
    (ω : ConfigurationPath b.particles b.side) :
    interactionPathWeight b v t (reverseConfigurationPath b.particles b.side ω) =
      interactionPathWeight b v t ω := by
  cases v with
  | bounded w =>
      change ENNReal.ofReal (softPathWeight b w t (reverseConfigurationPath b.particles b.side ω)) =
        ENNReal.ofReal (softPathWeight b w t ω)
      apply congrArg (fun A : ℝ ↦ ENNReal.ofReal (Real.exp (-t * A)))
      exact unitInterval.measurePreserving_symm.integral_comp unitInterval.symmMeasurableEquiv.measurableEmbedding
        (fun s ↦ (Interaction.bounded w).pairEnergy b (ω s))
  | hardSphere a =>
      have h : reverseConfigurationPath b.particles b.side ω ∈ staysAllowed b.particles b.side a.val ↔
          ω ∈ staysAllowed b.particles b.side a.val := by
        change ω ∈ reverseConfigurationPath b.particles b.side ⁻¹' staysAllowed b.particles b.side a.val ↔ _
        rw [staysAllowed_reverse]
      change (staysAllowed b.particles b.side a.val).indicator (fun _ ↦ (1 : ℝ≥0∞))
        (reverseConfigurationPath b.particles b.side ω) = (staysAllowed b.particles b.side a.val).indicator (fun _ ↦ 1) ω
      by_cases hω : ω ∈ staysAllowed b.particles b.side a.val <;> simp [h, hω]

private theorem wholePeriodChronologicalInteraction_comp (b : Box) (v : Interaction) (d : {t : ℝ // 0 < t})
    (a : WholePeriodHalfArray b × WholePeriodHalfArray b) :
    wholePeriodChronologicalInteraction b v d.val (wholePeriodChronologicalPaths b a) =
      openArmChainArrayWeight b v d [] a.1 * openArmChainArrayWeight b v d [] a.2 := by
  let E := openArmSingletonPathEquiv b
  change interactionPathWeight b v d.val (reverseConfigurationPath b.particles b.side (E.symm a.1)) *
    interactionPathWeight b v d.val (E.symm a.2) =
      interactionPathWeight b v d.val (E.symm a.1) * interactionPathWeight b v d.val (E.symm a.2)
  rw [interactionPathWeight_reverse_wholePeriod]

set_option maxHeartbeats 550000 in
/-- Exact elementary law of the fixed two-cut canonical sample in the
original physical slots. Given the two original configurations, the
reference is the independent product of heat-scaled pinned measures at
the corresponding slot endpoints. The two half-period interactions
give the remaining common weight. -/
theorem lintegral_fixedTwoCutLoopMeasure_chronologicalPaths (b : Box) (v : Interaction)
    (d : {t : ℝ // 0 < t}) (τ σ : Equiv.Perm (Fin b.particles))
    {f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f (fixedTwoCutChronologicalPaths b d τ σ p) ∂fixedTwoCutLoopMeasure b v d.val τ σ) =
      ∫⁻ e : LabelledEndpoints b, ∫⁻ a,
        wholePeriodChronologicalInteraction b v d.val a * f (e, a)
          ∂Measure.pi (fun s ↦ wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d
            (wholePeriodSlotEndpoints b τ σ e s)) ∂EndpointVolume b := by
  let T := wholePeriodChronologicalPaths b
  let g (p : LabelledEndpoints b × (OpenArmSingletonChainArray b 0 × OpenArmSingletonChainArray b 0)) :=
    f (p.1, T p.2)
  have hT : Measurable T := measurable_wholePeriodChronologicalPaths b
  have hg : Measurable g := hf.comp (measurable_fst.prodMk (hT.comp measurable_snd))
  have h := lintegral_fixedTwoCutLoopMeasure_chainArrays b v d [] τ σ (f := g) hg
  change (∫⁻ p, g (fixedTwoCutChainArrays b d [] τ σ p) ∂fixedTwoCutLoopMeasure b v d.val τ σ) = _
  refine h.trans ?_
  apply lintegral_congr
  intro e
  let μ := (openArmBranchChainArrayMeasure b d [] (e.1, relabelConfiguration b τ e.2)).prod
    (openArmBranchChainArrayMeasure b d [] (e.1, relabelConfiguration b σ e.2))
  let F (a : WholePeriodPathArray b) := wholePeriodChronologicalInteraction b v d.val a * f (e, a)
  have hF : Measurable F := (measurable_wholePeriodChronologicalInteraction b v d.val).mul
    (hf.comp measurable_prodMk_left)
  calc
    _ = ∫⁻ a, F (T a) ∂μ := lintegral_congr (fun a ↦
      congrArg (fun z ↦ z * f (e, T a)) (wholePeriodChronologicalInteraction_comp b v d a).symm)
    _ = ∫⁻ a, F a ∂μ.map T := (lintegral_map hF hT).symm
    _ = _ := by rw [map_wholePeriodChronologicalPaths]

end
end BoseEinstein
