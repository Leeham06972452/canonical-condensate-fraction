import BoseEinstein.OpenArmConditionalPositive
import BoseEinstein.OpenArmConditionalMarginals
import BoseEinstein.DeletionTransportRetainedConditional
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Recording the marks incident to the positive expansion

At an exposed pairing, each surviving arm ends at a specified pair. The
Bernoulli augmentation recovers the original interacting position measure
on forgetting the selection. Recording the positions of the pairs incident
to the selection makes the expansion coefficient constant in the free
positions. Their conditional law then has only the one-pair factors and
the phase-zero exclusions.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators MeasureTheory

noncomputable section

variable {I X V E : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]
  [Fintype V] [DecidableEq V] [DecidableEq E]
  {A : V → Type*} [∀ v, MeasurableSpace (A v)]

/-- The finite interaction graph and the independent trajectory laws at
each configuration of closed endpoints, with the pairing already exposed. -/
structure OpenArmEndpointModel (I X V E : Type*) [DecidableEq V] [MeasurableSpace X]
    (A : V → Type*) [∀ v, MeasurableSpace (A v)] where
  pair : V → I
  ends : E → Finset V
  edges : Finset E
  deficit : (e : E) → ((v : ends e) → A v.val) → ℝ
  measurable_deficit : ∀ e, Measurable (deficit e)
  sample : Kernel (I → X) ((v : V) → A v)
  markov : IsMarkovKernel sample
  independent : ∀ u, iIndepFun (fun (v : V) (a : (i : V) → A i) ↦ a v) (sample u)
  endpoint_marginal : ∀ v u w, u (pair v) = w (pair v) →
    (sample u).map (fun a ↦ a v) = (sample w).map (fun a ↦ a v)
  deficit_nonneg : ∀ e a, 0 ≤ deficit e a
  deficit_le_one : ∀ e a, deficit e a ≤ 1

namespace OpenArmEndpointModel

variable (m : OpenArmEndpointModel I X V E A)

local instance : IsMarkovKernel m.sample := m.markov

/-- Trajectory-averaged weight of all mutual interactions. -/
def interactionWeight (u : I → X) : ℝ :=
  ∫ a, ∏ e ∈ m.edges, (1 - m.deficit e (fun v ↦ a v.val)) ∂m.sample u

/-- The term at one arm selection, including its Bernoulli weight. -/
def selectionWeight (q : ℝ) (s : V → Bool) (u : I → X) : ℝ :=
  cuttingLabelProbability (fun _ : V ↦ q) s *
    armInteractionExpansion m.edges (openArmSupport m.ends) q
      (fun F ↦ ∫ a, ∏ e ∈ F, m.deficit e (fun v ↦ a v.val) ∂m.sample u) s

/-- Free pairs have neither endpoint arm selected. -/
def freePairs (s : V → Bool) : Finset I :=
  Finset.univ.filter (fun i ↦ ∀ v, m.pair v = i → s v = false)

omit [Fintype I] [DecidableEq I] [DecidableEq E] in
theorem selectionWeight_eq_of_recorded (q : ℝ) (s : V → Bool) {u w : I → X}
    (h : ∀ v, s v = true → u (m.pair v) = w (m.pair v)) :
    m.selectionWeight q s u = m.selectionWeight q s w := by
  unfold selectionWeight
  congr 1
  exact openArmInteractionExpansion_eq_of_selected_marginals m.ends m.edges
    m.deficit m.measurable_deficit (fun v (a : (i : V) → A i) ↦ a v)
    (fun v (a : (i : V) → A i) ↦ a v)
    (fun v ↦ measurable_pi_apply v) (fun v ↦ measurable_pi_apply v)
    (m.independent u) (m.independent w) q s
    (fun v hv ↦ m.endpoint_marginal v u w (h v hv))

omit [Fintype I] [DecidableEq I] [DecidableEq E] in
theorem measurable_selectionWeight (q : ℝ) (s : V → Bool) :
    Measurable (m.selectionWeight q s) := by
  classical
  unfold selectionWeight armInteractionExpansion
  refine measurable_const.mul (Finset.measurable_sum _ fun F _ ↦ ?_)
  split_ifs
  · apply measurable_const.mul
    have hWeight : Measurable (fun a : (v : V) → A v ↦
        ∏ e ∈ F, m.deficit e (fun v ↦ a v.val)) :=
      Finset.measurable_prod _ (fun e _ ↦ (m.measurable_deficit e).comp
        (measurable_pi_iff.mpr fun v ↦ measurable_pi_apply v.val))
    exact ((hWeight.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
      (κ := m.sample)).measurable
  · exact measurable_const

omit [Fintype I] [DecidableEq I] in
theorem selectionWeight_positive_expansion (Δ : ℕ) (hEnds : ∀ e ∈ m.edges, (m.ends e).card = 2)
    (hDegree : ∀ a, (m.edges.filter fun e ↦ a ∈ m.ends e).card ≤ Δ)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (Δ + 1)))
    (hqSmall : 2 * (2 : ℝ) ^ (2 * Δ) * q ≤ 1 / 3)
    (hMean : ∀ u e, e ∈ m.edges →
      (∫ a, m.deficit e (fun v ↦ a v.val) ∂m.sample u) ≤ ε) (u : I → X) :
    (∑ s, m.selectionWeight q s u) = m.interactionWeight u ∧
      ∀ s, 0 < m.selectionWeight q s u := by
  have h := openArmInteractionExpansion_positive_and_joint_inclusion m.ends m.edges hEnds Δ
    hDegree m.deficit m.measurable_deficit (fun v (a : (i : V) → A i) ↦ a v)
    (fun v ↦ measurable_pi_apply v) (m.independent u)
    (fun e a ↦ m.deficit_nonneg e _) (fun e a ↦ m.deficit_le_one e _)
    hε hq hq₁ hScale hqSmall (hMean u)
  refine ⟨h.1, fun s ↦ mul_pos ?_ (h.2.1 s)⟩
  unfold cuttingLabelProbability
  apply Finset.prod_pos
  intro v _
  split_ifs
  · exact hq
  · linarith

omit [Fintype I] [DecidableEq I] in
/-- The endpoint law with the arm selection retained as a discrete coordinate. -/
def augmentedClosedMeasure (ν : Measure (I → X)) (q : ℝ) (base : (I → X) → ℝ≥0∞) :
    Measure ((V → Bool) × (I → X)) :=
  ∑ s : V → Bool, (ν.withDensity fun u ↦ base u * ENNReal.ofReal (m.selectionWeight q s u)).map
    (fun u ↦ (s, u))

omit [Fintype I] [DecidableEq I] in
/-- Integrating out the Bernoulli selection restores the original endpoint
density including the full averaged interaction. -/
theorem augmentedClosedMeasure_map_snd (ν : Measure (I → X))
    (base : (I → X) → ℝ≥0∞) (hBase : Measurable base)
    (Δ : ℕ) (hEnds : ∀ e ∈ m.edges, (m.ends e).card = 2)
    (hDegree : ∀ a, (m.edges.filter fun e ↦ a ∈ m.ends e).card ≤ Δ)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (Δ + 1)))
    (hqSmall : 2 * (2 : ℝ) ^ (2 * Δ) * q ≤ 1 / 3)
    (hMean : ∀ u e, e ∈ m.edges →
      (∫ a, m.deficit e (fun v ↦ a v.val) ∂m.sample u) ≤ ε) :
    (m.augmentedClosedMeasure ν q base).map Prod.snd =
      ν.withDensity (fun u ↦ base u * ENNReal.ofReal (m.interactionWeight u)) := by
  classical
  have hExpansion (u : I → X) := m.selectionWeight_positive_expansion Δ hEnds hDegree
    hε hq hq₁ hScale hqSmall hMean u
  have hDensity (u : I → X) :
      (∑ s : V → Bool, base u * ENNReal.ofReal (m.selectionWeight q s u)) =
        base u * ENNReal.ofReal (m.interactionWeight u) := by
    rw [← (hExpansion u).1, ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ ((hExpansion u).2 s).le),
      Finset.mul_sum]
  unfold augmentedClosedMeasure
  rw [Measure.map_finset_sum' measurable_snd.aemeasurable]
  have hMap (s : V → Bool) :
      ((ν.withDensity fun u ↦ base u * ENNReal.ofReal (m.selectionWeight q s u)).map
        (fun u ↦ (s, u))).map Prod.snd =
        ν.withDensity (fun u ↦ base u * ENNReal.ofReal (m.selectionWeight q s u)) := by
    have hs : Measurable (fun u : I → X ↦ (s, u)) := measurable_const.prodMk measurable_id
    rw [Measure.map_map measurable_snd hs]
    exact Measure.map_id
  simp_rw [hMap]
  have hMeas (s : V → Bool) :
      Measurable (fun u ↦ base u * ENNReal.ofReal (m.selectionWeight q s u)) :=
    hBase.mul (m.measurable_selectionWeight q s).ennreal_ofReal
  rw [← Measure.sum_fintype, ← withDensity_tsum hMeas]
  congr 1
  funext u
  simpa only [tsum_fintype, Finset.sum_apply] using hDensity u

omit [Fintype I] [DecidableEq I] [DecidableEq E] in
/-- The slice at one selected set is the underlying endpoint law tilted
by that term of the expansion. -/
theorem augmentedClosedMeasure_slice (ν : Measure (I → X))
    (q : ℝ) (base : (I → X) → ℝ≥0∞) (s : V → Bool) :
    ((m.augmentedClosedMeasure ν q base).restrict {p | p.1 = s}).map Prod.snd =
      ν.withDensity (fun u ↦ base u * ENNReal.ofReal (m.selectionWeight q s u)) := by
  classical
  ext t ht
  have hSlice : MeasurableSet {p : (V → Bool) × (I → X) | p.1 = s} :=
    measurable_fst (measurableSet_singleton s)
  rw [Measure.map_apply measurable_snd ht, Measure.restrict_apply (measurable_snd ht)]
  unfold augmentedClosedMeasure
  rw [Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single s]
  · have hs : Measurable (fun u : I → X ↦ (s, u)) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply hs ((measurable_snd ht).inter hSlice)]
    congr 1
    ext u
    simp
  · intro r _ hr
    have hrMeas : Measurable (fun u : I → X ↦ (r, u)) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply hrMeas ((measurable_snd ht).inter hSlice)]
    have hEmpty : (fun u : I → X ↦ (r, u)) ⁻¹' (Prod.snd ⁻¹' t ∩ {p | p.1 = s}) = ∅ := by
      ext u
      simp [hr]
    rw [hEmpty, measure_empty]
  · simp

omit [DecidableEq E] in
/-- At a fixed selection, the weight pulls back from the recorded
positions. Only those positions enter the expansion tilt. -/
theorem selectionWeight_split_recorded (q : ℝ) (s : V → Bool)
    (S : Finset I) (hS : S ⊆ m.freePairs s)
    (y : {i // i ∉ S} → X) (z z' : S → X) :
    let split := splitConfinedGroups (fun _ ↦ X) S
    m.selectionWeight q s (split.symm (y, z)) = m.selectionWeight q s (split.symm (y, z')) := by
  intro split
  apply m.selectionWeight_eq_of_recorded q s
  intro v hv
  have hMem : m.pair v ∉ S := by
    intro h
    have hFalse := (Finset.mem_filter.mp (hS h)).2 v rfl
    rw [hv] at hFalse
    contradiction
  simp [split, splitConfinedGroups, MeasurableEquiv.prodComm, hMem]

omit [DecidableEq E] in
/-- At a fixed pairing and fixed arm selection, the augmented law disintegrates
over the positions of all pairs incident to that selection and any other pairs
outside `S`. The conditional law on `S` includes the excluded positions in
its one-body masks. -/
theorem augmentedClosedMeasure_slice_map_split_recorded {O : Type*}
    (μ : Measure X) [IsFiniteMeasure μ] (p : I ≃ O)
    (fixed : Set X) (bad : X → X → Prop) [DecidableRel bad]
    (k : I → X → ℝ≥0∞) (l : O → X → ℝ≥0∞)
    (hFixed : MeasurableSet fixed) (hBad : MeasurableSet {q : X × X | bad q.1 q.2})
    (hk : ∀ i, Measurable (k i)) (hl : ∀ j, Measurable (l j))
    (hkFin : ∀ i x, k i x ≠ ∞) (hlFin : ∀ j x, l j x ≠ ∞)
    (hInt : ∀ i, Integrable (openArmPairedUnary p fixed k l i) μ)
    (hZ : 0 < ∫ u, deletionPositionGibbsWeight (Finset.univ.filter fun e : I × I ↦ e.1 ≠ e.2)
      (openArmPairedUnary p fixed k l) (fun x y ↦ if bad x y then 0 else 1) u
      ∂(Measure.pi fun _ : I ↦ μ)) (q : ℝ) (s : V → Bool)
    (S : Finset I) (hS : S ⊆ m.freePairs s) :
    let ν := openArmPairedPositionMeasure μ p fixed bad k l
    let η := ((m.augmentedClosedMeasure ν q (fun _ ↦ 1)).restrict {a | a.1 = s}).map Prod.snd
    let split := splitConfinedGroups (fun _ ↦ X) S
    η.map split = (η.map (Prod.fst ∘ split)) ⊗ₘ
      deletionExteriorConditional (Measure.pi (fun _ : S ↦ μ))
        (deletionRetainedPositionWeight S bad (openArmPairedUnary p fixed k l)) := by
  intro ν η split
  let f := fun u ↦ ENNReal.ofReal (m.selectionWeight q s u)
  let κ := deletionExteriorConditional (Measure.pi (fun _ : S ↦ μ))
    (deletionRetainedPositionWeight S bad (openArmPairedUnary p fixed k l))
  have hBase : ν.map split = (ν.map (Prod.fst ∘ split)) ⊗ₘ κ :=
    openArmPairedMeasure_map_split_retained μ S p fixed bad k l hFixed hBad hk hl hkFin hlFin hInt hZ
  have hSlice : η = ν.withDensity f := by
    dsimp only [η]
    rw [m.augmentedClosedMeasure_slice]
    simp only [one_mul, f]
  have hNonempty : Nonempty (I → X) := by
    by_contra h
    have : IsEmpty (I → X) := not_nonempty_iff.mp h
    rw [integral_of_isEmpty] at hZ
    exact lt_irrefl 0 hZ
  let z : S → X := fun i ↦ Classical.choice hNonempty i.val
  let g (y : {i // i ∉ S} → X) := f (split.symm (y, z))
  have hg : Measurable g := ((m.measurable_selectionWeight q s).ennreal_ofReal.comp
    split.symm.measurable).comp (measurable_id.prodMk measurable_const)
  let d (a : ({i // i ∉ S} → X) × (S → X)) : ℝ≥0∞ := g a.1
  have hd : Measurable d := hg.comp measurable_fst
  have hPull : f = d ∘ split := by
    funext u
    exact congrArg ENNReal.ofReal ((congrArg (m.selectionWeight q s)
      (split.symm_apply_apply u)).symm.trans
        (m.selectionWeight_split_recorded q s S hS (split u).1 (split u).2 z))
  have hSplitMP : MeasurePreserving split ν (ν.map split) := ⟨split.measurable, rfl⟩
  have hFstMP : MeasurePreserving (Prod.fst ∘ split) ν (ν.map (Prod.fst ∘ split)) :=
    ⟨measurable_fst.comp split.measurable, rfl⟩
  have hJoint : (ν.withDensity (d ∘ split)).map split = (ν.map split).withDensity d :=
    map_withDensity_comp_of_preserving hSplitMP (g := d) hd
  have hν : SFinite ν := by unfold ν openArmPairedPositionMeasure; infer_instance
  let ρ := ν.map (Prod.fst ∘ split)
  have hMarg : η.map (Prod.fst ∘ split) = ρ.withDensity g := by
    rw [hSlice, show f = g ∘ (Prod.fst ∘ split) from hPull]
    exact map_withDensity_comp_of_preserving hFstMP (g := g) hg
  change η.map split = _ ⊗ₘ κ
  calc
    _ = (ν.map split).withDensity d := by rw [hSlice, hPull, hJoint]
    _ = (ρ ⊗ₘ κ).withDensity d := congrArg (fun t ↦ t.withDensity d) hBase
    _ = (ρ.withDensity g) ⊗ₘ κ := (Measure.withDensity_compProd (κ := κ) hg).symm
    _ = _ := congrArg (fun t ↦ t ⊗ₘ κ) hMarg.symm

omit [DecidableEq E] in
/-- Recording the original names at the pairs incident to the selection
restricts the name law to the bijections extending that record. The
augmentation then affects only the paired-position factor. -/
theorem augmentedClosedMeasure_slice_prod_recorded_names {M O : Type*} [Fintype M]
    [MeasurableSpace (M ≃ I)] [MeasurableSingletonClass (M ≃ I)]
    (nameLaw : Measure (M ≃ I)) [IsFiniteMeasure nameLaw]
    (μ : Measure X) [IsFiniteMeasure μ] (p : I ≃ O)
    (fixed : Set X) (bad : X → X → Prop)
    (k : I → X → ℝ≥0∞) (l : O → X → ℝ≥0∞)
    (hFixed : MeasurableSet fixed) (hBad : MeasurableSet {q : X × X | bad q.1 q.2})
    (hk : ∀ i, Measurable (k i)) (hl : ∀ j, Measurable (l j))
    (q : ℝ) (s : V → Bool) (record : {i // i ∉ m.freePairs s} → M) :
    let τ := nameLaw.restrict {a | ∀ i : {i // i ∉ m.freePairs s}, a.symm i.val = record i}
    let ν := openArmPairedPositionMeasure μ p fixed bad k l
    let sep := {a : X × X | ¬ bad a.1 a.2}
    let z := ∫⁻ u, openArmPairedDensity p fixed sep k l u ∂(Measure.pi fun _ : I ↦ μ)
    let original := (τ.prod (Measure.pi fun _ : M ↦ μ)).withDensity
      (fun a : (M ≃ I) × (M → X) ↦ (openArmClosedAllowed fixed sep).indicator
        (fun w ↦ (∏ j, k (a.1 j) (w j)) * (∏ j, l ((a.1.trans p) j) (w j))) a.2 / z)
    let pairPositions := fun a : (M ≃ I) × (M → X) ↦ (a.1, openArmPairedPositions a.1 a.2)
    (original.withDensity fun a ↦
        ENNReal.ofReal (m.selectionWeight q s (openArmPairedPositions a.1 a.2))).map pairPositions =
      τ.prod (((m.augmentedClosedMeasure ν q (fun _ ↦ 1)).restrict {a | a.1 = s}).map Prod.snd) := by
  intro τ ν sep z original pairPositions
  classical
  have hτ : IsFiniteMeasure τ := by unfold τ; infer_instance
  have hPres : MeasurePreserving pairPositions original (τ.prod ν) :=
    ⟨measurable_from_prod_countable_right fun a ↦
      measurable_const.prodMk (openArmPairedPositions (X := X) a).measurable,
      openArmPairedPositionMeasure_prod_names τ μ p fixed bad k l hFixed hBad hk hl⟩
  let f (u : I → X) := ENNReal.ofReal (m.selectionWeight q s u)
  let d (a : (M ≃ I) × (I → X)) := f a.2
  have hf : Measurable f := (m.measurable_selectionWeight q s).ennreal_ofReal
  have hd : Measurable d := hf.comp measurable_snd
  have hν : SFinite ν := by unfold ν openArmPairedPositionMeasure; infer_instance
  have hProd : (τ.prod ν).withDensity d = τ.prod (ν.withDensity f) :=
    (prod_withDensity_right hf).symm
  change (original.withDensity (d ∘ pairPositions)).map pairPositions = _
  rw [map_withDensity_comp_of_preserving hPres (g := d) hd, hProd, m.augmentedClosedMeasure_slice]
  simp only [one_mul, f]

end OpenArmEndpointModel
end
end BoseEinstein
