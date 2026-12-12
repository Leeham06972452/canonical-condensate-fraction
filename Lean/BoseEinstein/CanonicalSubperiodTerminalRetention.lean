import BoseEinstein.CanonicalSubperiodTerminalProfile

/-! # Measurable retention of actual home-site assignments -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

open private splitVariableFreezeData splitVariableReference splitVariableArmWeight measurable_splitVariableArmWeight
  splitWeightedArmMass_eq_tested from BoseEinstein.OpenArmSplitSubperiodEndpointModel
open private weightedArmMass from BoseEinstein.OpenArmCanonicalSubperiodAcceptedArm
open private measurable_subperiodSplitFrozenInteraction from BoseEinstein.OpenArmSplitSubperiodCommonRemainder

noncomputable section

variable {b : Box}

/-- The actual kept assignments with the given home and with the two
anchors within one mesh width. -/
def subperiodTerminalSiteRetention {m : ℕ} (site : Fin 3 → Fin m) : SubperiodTerminalRetention b :=
  fun t p ↦ Finset.univ.filter (subperiodTerminalAssignmentAtSite t site p)

theorem mem_subperiodTerminalSiteRetention {m : ℕ} (site : Fin 3 → Fin m)
    (t : SubperiodRemainderTag b) (p : SubperiodRemainderFibre b t) (a : SubperiodTerminalAssignment t) :
    a ∈ subperiodTerminalSiteRetention site t p ↔ subperiodTerminalAssignmentAtSite t site p a := by
  simp only [subperiodTerminalSiteRetention, Finset.mem_filter, Finset.mem_univ, true_and]

theorem measurable_subperiodTerminalPairAnchor (t : SubperiodRemainderTag b) (a : SubperiodTerminalAssignment t)
    (d : Fin 2) : Measurable (fun p : SubperiodRemainderFibre b t ↦ subperiodTerminalPairAnchor t p a d) := by
  let e := splitSubperiodSplitFrozenMarks b t.1 t.frozen t.root_not_mem_frozen
  apply (measurable_pi_apply ((subperiodCanonicalAssignment a.1.val a.2.val d).symm t.1)).comp
  exact ((measurable_subperiodHalfAt d).fst.comp measurable_fst.snd).comp e.symm.measurable

theorem measurableSet_mem_subperiodTerminalSiteRetention {m : ℕ} (site : Fin 3 → Fin m)
    (t : SubperiodRemainderTag b) (a : SubperiodTerminalAssignment t) :
    MeasurableSet {p : SubperiodRemainderFibre b t | a ∈ subperiodTerminalSiteRetention site t p} := by
  simp only [mem_subperiodTerminalSiteRetention, subperiodTerminalAssignmentAtSite, Set.ofPred_and]
  have h₀ := measurable_subperiodTerminalPairAnchor t a 0
  have h₁ := measurable_subperiodTerminalPairAnchor t a 1
  have hDist : Measurable (fun p : SubperiodRemainderFibre b t ↦
      torusDistance b.side (subperiodTerminalPairAnchor t p a 0) (subperiodTerminalPairAnchor t p a 1)) := by
    change Measurable ((fun p : Torus b.side × Torus b.side ↦ torusDistance b.side p.1 p.2) ∘
      (fun p : SubperiodRemainderFibre b t ↦ (subperiodTerminalPairAnchor t p a 0, subperiodTerminalPairAnchor t p a 1)))
    exact (continuous_torusDistance b.side).measurable.comp (h₀.prodMk h₁)
  exact (h₀ (measurableSet_torusMeshCell b.side site)).inter (measurableSet_le hDist measurable_const)

variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side

section Diagonal

variable (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles))
variable (F : Finset (Fin b.particles)) (hRoot : root ∉ F)

local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "A" => SubperiodSplitArm b

private theorem measurable_splitDiagonalHeat :
    Measurable (fun p : Z × X ↦ subperiodSplitHeat b root τ σ p.2 p.2 l r p.1.1) := by
  let e := subperiodDiagonalEndpointEquiv b root
  let read (p : Z × X) := subperiodDiagonalClosedRecord b root p.2 p.1.1
  have hRead : Measurable read :=
    (e.symm.measurable.comp (measurable_snd.prodMk measurable_fst.fst.fst)).prodMk measurable_fst.fst.snd
  change Measurable (subperiodOuterHeat b l r τ σ ∘ read)
  exact (measurable_subperiodOuterHeat b l r τ σ).comp hRead

set_option maxHeartbeats 1400000 in
private theorem measurable_splitDiagonalBase :
    Measurable (fun p : Z × X ↦ subperiodSplitPositiveBranchBase b root v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hRoot p.2 p.2 p.1) := by
  let Ω := (X × X) × SubperiodSplitRecord b root
  let D := splitVariableFreezeData b root radius regularity clearance anchorCap visitorCap r
  let read (p : Z × X) : Ω × (FrozenArm F → A) := (((p.2, p.2), p.1.1), p.1.2)
  have hRead : Measurable read :=
    (((measurable_snd.prodMk measurable_snd).prodMk measurable_fst.fst).prodMk measurable_fst.snd)
  let V : Set (Z × X) := read ⁻¹' ((D.dynamicGeometry baseline).validRecords Finset.univ F D.markPosition fill)
  have hV : MeasurableSet V := hRead ((D.dynamicGeometry baseline).measurableSet_recordedSectionValid
    Finset.univ F D.markPosition D.measurable_markPositions fill)
  let H (p : Z × X) := subperiodSplitHeat b root τ σ p.2 p.2 l r p.1.1 *
    subperiodSplitFrozenInteraction b root r fill τ σ v l p.1
  have hH : Measurable H := (measurable_splitDiagonalHeat (l := l) (r := r) root τ σ F).mul
    ((measurable_subperiodSplitFrozenInteraction b root v l τ σ F fill).comp measurable_fst)
  let tested (p : Z × X) (j : RemainingArm F) :=
    subperiodSplitTestedArmMeasure b root v τ σ F hr p.2 p.2 radius regularity clearance anchorCap visitorCap
      baseline Finset.univ fill p.1 j univ
  have hTest (j : RemainingArm F) : Measurable (fun p ↦ tested p j) := by
    let K := splitVariableReference b root hr τ σ F j
    let w := splitVariableArmWeight b root v (r := r) τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill j
    have hw := measurable_splitVariableArmWeight b root v (r := r) τ σ Finset.univ F radius regularity
      clearance anchorCap visitorCap baseline fill j
    have hEq : (fun p ↦ tested p j) = fun p : Z × X ↦ weightedArmMass K w ((p.2, p.2), p.1) := by
      funext p
      exact (splitWeightedArmMass_eq_tested b root v hr τ σ Finset.univ F radius regularity clearance
        anchorCap visitorCap baseline fill j p.2 p.2 p.1).symm
    rw [hEq]
    exact (hw.lintegral_kernel_prod_right' (κ := K)).comp ((measurable_snd.prodMk measurable_snd).prodMk measurable_fst)
  have hEq : (fun p : Z × X ↦ subperiodSplitPositiveBranchBase b root v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hRoot p.2 p.2 p.1) = fun p ↦ V.indicator H p * ∏ j, tested p j := by
    funext p
    rw [subperiodSplitPositiveBranchBase_eq_actual]
    dsimp only
    by_cases h : p ∈ V
    · rw [indicator_of_mem h, indicator_of_mem (show p.1 ∈ _ from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show p.1 ∉ _ from h)]
  rw [hEq]
  exact (hH.indicator hV).mul (Finset.measurable_prod _ fun j _ ↦ hTest j)

set_option maxHeartbeats 1200000 in
private theorem measurable_splitDiagonalSelection (q : ℝ) (s : RemainingArm F → Bool) :
    Measurable (fun p : Z × X ↦
      OpenArmEndpointModel.selectionWeight
        (subperiodSplitCutoffModel b root v hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill p.1)
        q s (subperiodSplitObservedEndpoints b root F p.2 p.2 p.1)) := by
  have h := measurable_subperiodSplitCutoffSelectionWeight b root v hr τ σ Finset.univ F radius regularity
    clearance anchorCap visitorCap baseline fill q s
  let u (p : Z × X) := subperiodSplitObservedEndpoints b root F p.2 p.2 p.1
  have hu : Measurable u := by
    apply measurable_pi_iff.mpr
    intro j
    cases j with
    | inl i =>
        have hBath : Measurable (fun p : Z × X ↦ p.1.1.1.2) := measurable_fst.fst.fst.snd
        exact (measurable_pi_apply ⟨i.val, i.property.2⟩).comp hBath
    | inr i =>
        change Measurable (fun p : Z × X ↦ subperiodHalfAt (p.2, p.2) i)
        exact (measurable_subperiodHalfAt i).comp (measurable_snd.prodMk measurable_snd)
  let read (p : Z × X) := (p.1, u p)
  change Measurable ((fun p : Z × (SubperiodSplitEndpointIndex root F → X) ↦
    (subperiodSplitCutoffModel b root v hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill p.1)
      |>.selectionWeight q s p.2) ∘ read)
  exact h.comp (measurable_fst.prodMk hu)

theorem measurable_subperiodSplitPositiveBranchWeight_diagonal_joint (q : ℝ) (s : RemainingArm F → Bool) :
    Measurable (fun p : Z × X ↦ subperiodSplitPositiveBranchWeight b root v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hRoot q s p.2 p.2 p.1) :=
  (measurable_splitDiagonalBase v l hr radius regularity clearance anchorCap visitorCap baseline fill root τ σ F hRoot).mul
    ((measurable_splitDiagonalSelection v hr radius regularity clearance anchorCap visitorCap baseline fill root τ σ F q s).ennreal_ofReal)

end Diagonal

set_option maxHeartbeats 900000 in
theorem measurable_subperiodTerminalAssignmentWeight_joint (t : SubperiodRemainderTag b)
    (a : SubperiodTerminalAssignment t) (q : ℝ) :
    Measurable (fun p : SubperiodRemainderFibre b t × X ↦ subperiodTerminalAssignmentWeight v l hr radius regularity
      clearance anchorCap visitorCap baseline fill t p.1 a q p.2) := by
  let read (p : SubperiodRemainderFibre b t × X) := (subperiodTerminalSplitRecord t p.1, p.2)
  have hRead : Measurable read :=
    (((splitSubperiodSplitFrozenMarks b t.1 t.frozen t.root_not_mem_frozen).symm.measurable).comp measurable_fst).prodMk
      measurable_snd
  change Measurable ((fun p : SubperiodSplitFrozenArray b t.1 t.frozen × X ↦
    subperiodSplitPositiveBranchWeight b t.1 v l hr a.1.val a.2.val t.frozen radius regularity clearance
      anchorCap visitorCap baseline fill t.root_not_mem_frozen q t.selection p.2 p.2 p.1) ∘ read)
  exact (measurable_subperiodSplitPositiveBranchWeight_diagonal_joint v l hr radius regularity clearance anchorCap
    visitorCap baseline fill t.1 a.1.val a.2.val t.frozen t.root_not_mem_frozen q t.selection).comp hRead

private theorem measurableEmbedding_remainderTag (t : SubperiodRemainderTag b) :
    MeasurableEmbedding (Sigma.mk t : SubperiodRemainderFibre b t → SubperiodRemainder b) := by
  have ht : Function.Injective (Sigma.mk t : SubperiodRemainderFibre b t → SubperiodRemainder b) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  refine ⟨ht, Measurable.of_le_map (iInf_le _ t), fun s hs ↦ ?_⟩
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro u
  change MeasurableSet (Sigma.mk u ⁻¹' ((Sigma.mk t) '' s))
  by_cases h : u = t
  · subst u
    rwa [preimage_image_eq _ ht]
  · rw [show Sigma.mk u ⁻¹' ((Sigma.mk t) '' s) = ∅ from eq_empty_iff_forall_notMem.mpr fun _ hp ↦ by
      obtain ⟨_, _, he⟩ := hp
      exact h (congrArg Sigma.fst he).symm]
    exact MeasurableSet.empty

/-- Any measurable endpoint-independent retention yields the actual
jointly measurable real density needed in the rectangle comparison. -/
theorem measurable_canonicalSubperiodTerminalRetainedDensity (keep : SubperiodTerminalRetention b)
    (hKeep : ∀ t (a : SubperiodTerminalAssignment t), MeasurableSet {p | a ∈ keep t p}) (q : ℝ) :
    Measurable (fun p : SubperiodRemainder b × X ↦ canonicalSubperiodTerminalRetainedDensity v l hr radius regularity
      clearance anchorCap visitorCap baseline fill keep q p.1 p.2) := by
  let Y := SubperiodRemainder b × X
  let g (t : SubperiodRemainderTag b) (p : SubperiodRemainderFibre b t × X) :=
    canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance anchorCap visitorCap baseline fill
      keep q (Sigma.mk t p.1) p.2
  have hg (t : SubperiodRemainderTag b) : Measurable (g t) := by
    let w (a : SubperiodTerminalAssignment t) (p : SubperiodRemainderFibre b t × X) :=
      (subperiodTerminalAssignmentWeight v l hr radius regularity clearance anchorCap visitorCap baseline fill t p.1 a q p.2).toReal
    let E (a : SubperiodTerminalAssignment t) : Set (SubperiodRemainderFibre b t × X) :=
      Prod.fst ⁻¹' {p | a ∈ keep t p}
    have hE (a : SubperiodTerminalAssignment t) : MeasurableSet (E a) := measurable_fst (hKeep t a)
    have hEq : g t = fun p ↦ ∑ a : SubperiodTerminalAssignment t, (E a).indicator (w a) p := by
      funext p
      change (∑ a ∈ keep t p.1, w a p) = _
      rw [← Finset.filter_univ_mem (keep t p.1), Finset.sum_filter]
      simp only [E, Set.indicator, mem_preimage, mem_ofPred_eq]
    rw [hEq]
    exact Finset.measurable_sum _ fun a _ ↦
      ((measurable_subperiodTerminalAssignmentWeight_joint v l hr radius regularity clearance anchorCap visitorCap
        baseline fill t a q).ennreal_toReal).indicator (hE a)
  let lift (t : SubperiodRemainderTag b) (p : SubperiodRemainderFibre b t × X) : Y := (Sigma.mk t p.1, p.2)
  have hLift (t : SubperiodRemainderTag b) : MeasurableEmbedding (lift t) :=
    (measurableEmbedding_remainderTag t).prodMap MeasurableEmbedding.id
  let h (t : SubperiodRemainderTag b) := Function.extend (lift t) (g t) (0 : Y → ℝ)
  have hh (t : SubperiodRemainderTag b) : Measurable (h t) := (hLift t).measurable_extend (hg t) measurable_const
  have hSum : (fun p : Y ↦ canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance anchorCap visitorCap
      baseline fill keep q p.1 p.2) = fun p ↦ ∑ t, h t p := by
    funext p
    rcases p with ⟨⟨t, u⟩, x⟩
    rw [Finset.sum_eq_single t]
    · exact ((hLift t).injective.extend_apply (g t) 0 (u, x)).symm
    · intro s _ hst
      exact Function.extend_apply' (f := lift s) (g s) (fun _ : Y ↦ 0) (Sigma.mk t u, x)
        fun ⟨_, hp⟩ ↦ hst (congrArg (fun p : Y ↦ p.1.1) hp)
    · simp
  rw [hSum]
  exact Finset.measurable_sum _ fun t _ ↦ hh t

theorem measurable_canonicalSubperiodTerminalSiteDensity {m : ℕ} (site : Fin 3 → Fin m) (q : ℝ) :
    Measurable (fun p : SubperiodRemainder b × X ↦ canonicalSubperiodTerminalRetainedDensity v l hr radius regularity
      clearance anchorCap visitorCap baseline fill (subperiodTerminalSiteRetention site) q p.1 p.2) :=
  measurable_canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance anchorCap visitorCap baseline fill
    (subperiodTerminalSiteRetention site) (measurableSet_mem_subperiodTerminalSiteRetention site) q

private theorem subperiodSplitFrozenInteraction_ne_top (hl : 0 < l)
    (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (z : SubperiodSplitFrozenArray b root F) :
    subperiodSplitFrozenInteraction b root r fill τ σ v l z ≠ ∞ := by
  let pieces (d : Fin 2) := subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d)
    (subperiodSplitTrajectory b root r) (measurable_subperiodSplitTrajectory b root r)
  have hPieces (d : Fin 2) : (pieces d).factor subperiodArmInterval v r (.inl ()) z (fun _ ↦ fill) ≤ 1 :=
    (pieces d).factor_le_one subperiodArmInterval v r (.inl ()) z (fun _ ↦ fill)
  have hExterior (d : Fin 2) : interactionPathWeight b v l (subperiodOpenRootExterior b root z.1 d) ≤ 1 :=
    interactionPathWeight_le_one b v hl.le _
  exact ne_top_of_le_ne_top ENNReal.one_ne_top
    (mul_le_one' (mul_le_one' (hExterior 0) (hExterior 1)) (mul_le_one' (hPieces 0) (hPieces 1)))

theorem subperiodTerminalAssignmentWeight_ne_top (hl : 0 < l) (t : SubperiodRemainderTag b)
    (p : SubperiodRemainderFibre b t) (a : SubperiodTerminalAssignment t) (q : ℝ) (x : X) :
    subperiodTerminalAssignmentWeight v l hr radius regularity clearance anchorCap visitorCap baseline fill t p a q x ≠ ∞ := by
  let z := subperiodTerminalSplitRecord t p
  let F := t.frozen
  have hFree {s : ℝ} (hs : 0 < s) (e : LabelledEndpoints b) : bridgeEndpointKernel b s (fun _ ↦ 1) e ≠ ∞ := by
    rw [bridgeEndpointKernel_const_one_eq_prod]
    exact ENNReal.prod_ne_top fun i _ ↦ freeTorusHeatKernel_ne_top b.side hs (e.1 i) (e.2 i)
  have hHeat : subperiodSplitHeat b t.1 a.1.val a.2.val x x l r z.1 ≠ ∞ := by
    unfold subperiodSplitHeat subperiodEndpointHeat subperiodHalfHeat
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (hFree hl _) (hFree hr _))
      (ENNReal.mul_ne_top (hFree hl _) (hFree hr _))
  have hInt := subperiodSplitFrozenInteraction_ne_top v l (r := r) fill hl t.1 a.1.val a.2.val F z
  have hMass (j : RemainingArm F) : subperiodSplitTestedArmMeasure b t.1 v a.1.val a.2.val F hr x x radius regularity
      clearance anchorCap visitorCap baseline Finset.univ fill z j univ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (subperiodSplitTestedArmMeasure_univ_le_one b t.1 v a.1.val a.2.val F hr
      x x radius regularity clearance anchorCap visitorCap baseline Finset.univ fill z j)
  unfold subperiodTerminalAssignmentWeight subperiodSplitPositiveBranchWeight
  apply ENNReal.mul_ne_top _ ENNReal.ofReal_ne_top
  rw [subperiodSplitPositiveBranchBase_eq_actual]
  apply ENNReal.mul_ne_top _ (ENNReal.prod_ne_top fun j _ ↦ hMass j)
  let D := subperiodSplitFreezeData b t.1 x x r radius regularity clearance anchorCap visitorCap
  let V := (D.dynamicGeometry baseline).validRecords Finset.univ F D.markPosition fill
  change V.indicator (fun z ↦ subperiodSplitHeat b t.1 a.1.val a.2.val x x l r z.1 *
    subperiodSplitFrozenInteraction b t.1 r fill a.1.val a.2.val v l z) z ≠ ∞
  by_cases hz : z ∈ V
  · exact (indicator_of_mem hz _).trans_ne (ENNReal.mul_ne_top hHeat hInt)
  · exact (indicator_of_notMem hz _).trans_ne ENNReal.zero_ne_top

/-- For positive physical arm and exterior times the real restriction is
exactly the original sum of retained nonnegative densities. -/
theorem ofReal_canonicalSubperiodTerminalRetainedDensity_eq (hl : 0 < l) (keep : SubperiodTerminalRetention b)
    (q : ℝ) (p : SubperiodRemainder b) (x : X) :
    ENNReal.ofReal (canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance anchorCap visitorCap
      baseline fill keep q p x) =
      ∑ a ∈ keep p.1 p.2, subperiodTerminalAssignmentWeight v l hr radius regularity clearance anchorCap visitorCap
        baseline fill p.1 p.2 a q x := by
  unfold canonicalSubperiodTerminalRetainedDensity
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
  exact Finset.sum_congr rfl fun a _ ↦ ENNReal.ofReal_toReal
    (subperiodTerminalAssignmentWeight_ne_top v l hr radius regularity clearance anchorCap visitorCap baseline fill hl
      p.1 p.2 a q x)

end
end BoseEinstein
