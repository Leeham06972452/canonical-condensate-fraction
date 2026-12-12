import BoseEinstein.OpenArmCanonicalSubperiodEndpointExpansion
import BoseEinstein.OpenArmSubperiodCutoffLaw
import BoseEinstein.OpenArmSubperiodDiagonalFreezing

/-! # The physical normalized arm model with a split root -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

open private weightedArmMass normalizeWeightedArm normalizeWeightedArm_eq_smul
  normalizeWeightedArm_isMarkov normalizeWeightedArm_smul from BoseEinstein.OpenArmCanonicalSubperiodAcceptedArm
open private splitPieces splitFactor_eq_liftedFactor from BoseEinstein.OpenArmSplitSubperiodPairDeficits
open private pi_smul_finite from BoseEinstein.OpenArmCanonicalSubperiodEndpointExpansion

noncomputable section

variable (b : Box) (root : Fin b.particles)
variable (v : Interaction) {r : ℝ} (hr : 0 < r)
variable (τ σ : Equiv.Perm (Fin b.particles)) (S F : Finset (Fin b.particles))
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "Arm" => SubperiodSplitArm b
local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "Obs" => (X × X) × SubperiodSplitRecord b root
local notation "W" => (X × X) × Z

private def splitVariableMark (p : Obs) (i : Fin b.particles) (s : Fin 2) : X :=
  subperiodSplitMarkPosition b root p.1.1 p.1.2 p.2 i s

private theorem measurable_splitVariableMark (i : Fin b.particles) (s : Fin 2) :
    Measurable (fun p : Obs ↦ splitVariableMark b root p i s) :=
  (measurable_pi_apply i).comp ((splitRootConfiguration b root).symm.measurable.comp
    (((measurable_subperiodHalfAt s).comp measurable_fst).prodMk measurable_snd.fst.snd))

private def splitVariableAnchor (p : Obs) (j : Fin b.particles × Fin 2) : X :=
  (subperiodHalfAt p.2.2 j.2).1 j.1

private theorem measurable_splitVariableAnchor (j : Fin b.particles × Fin 2) :
    Measurable (fun p : Obs ↦ splitVariableAnchor b root p j) :=
  (measurable_pi_apply j.1).comp ((measurable_subperiodHalfAt j.2).fst.comp measurable_snd.snd)

private def splitVariableFreezeData (r : ℝ) :
    OpenArmSubperiodFreezeData Obs (Fin b.particles) (Fin b.particles) b.side where
  duration := r
  r := radius
  u := regularity
  clearance := clearance
  anchorCap := anchorCap
  visitorCap := visitorCap
  anchorPosition := splitVariableAnchor b root
  markPosition := splitVariableMark b root
  markVertexSide i s := if i = root then s else 0
  markPosition_eq_vertex p :=
    (subperiodSplitFreezeData b root p.1.1 p.1.2 r radius regularity clearance anchorCap visitorCap).markPosition_eq_vertex p.2
  measurable_anchorPosition := measurable_splitVariableAnchor b root
  measurable_markPosition := measurable_splitVariableMark b root

local notation "D" => splitVariableFreezeData b root radius regularity clearance anchorCap visitorCap r
local notation "G" => OpenArmSubperiodFreezeData.dynamicGeometry D baseline

private def splitVariablePins (j : RemainingArm F) (p : Obs) : LabelledEndpoints ⟨1, b.side⟩ :=
  (fun _ ↦ splitVariableAnchor b root p (subperiodCanonicalAnchorTag τ σ j.val),
    fun _ ↦ splitVariableMark b root p j.val.1 j.val.2)

private theorem measurable_splitVariablePins (j : RemainingArm F) :
    Measurable (splitVariablePins b root τ σ F j) :=
  (Measurable.of_eval fun _ ↦ measurable_splitVariableAnchor b root _).prodMk
    (Measurable.of_eval fun _ ↦ measurable_splitVariableMark b root j.val.1 j.val.2)

private def splitVariableReference (j : RemainingArm F) : Kernel W Arm :=
  (openArmTaggedLiftedPinnedKernel (subperiodCanonicalAnchorTag τ σ j.val) b.side hr).comap
    (fun p ↦ splitVariablePins b root τ σ F j (p.1, p.2.1))
    ((measurable_splitVariablePins b root τ σ F j).comp (measurable_fst.prodMk measurable_snd.fst))

private instance splitVariableReference_markov (j : RemainingArm F) :
    IsMarkovKernel (splitVariableReference b root hr τ σ F j) := by
  unfold splitVariableReference
  infer_instance

private theorem splitVariableReference_apply (j : RemainingArm F) (x y : X) (z : Z) :
    splitVariableReference b root hr τ σ F j ((x, y), z) = subperiodSplitLiftedKernel b hr root τ σ x y j.val z.1 := by
  rw [splitVariableReference, subperiodSplitLiftedKernel, Kernel.comap_apply, Kernel.comap_apply,
    subperiodSplitArmPins_eq_observed]
  rfl

private def splitAllowed (p : W) (j : RemainingArm F) : Set Arm :=
  (G).allowedArms S F (D).markPosition fill ((p.1, p.2.1), p.2.2) j

private theorem splitAllowed_eq (j : RemainingArm F) (x y : X) (z : Z) :
    splitAllowed b root (r := r) S F radius regularity clearance anchorCap visitorCap baseline fill ((x, y), z) j =
      let D' := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
      (D'.dynamicGeometry baseline).allowedArms S F D'.markPosition fill z j := rfl

private def splitVariableArmWeight (j : RemainingArm F) (p : W × Arm) : ℝ≥0∞ :=
  (splitAllowed b root (r := r) S F radius regularity clearance anchorCap visitorCap baseline fill p.1 j).indicator
    (fun a ↦ subperiodSplitArmWeight b root v (r := r) τ σ F j (p.1.2, a)) p.2

private theorem measurable_splitVariableArmWeight (j : RemainingArm F) :
    Measurable (splitVariableArmWeight b root v (r := r) τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j) := by
  let read (p : W × Arm) : (Obs × (FrozenArm F → Arm)) × Arm := (((p.1.1, p.1.2.1), p.1.2.2), p.2)
  have hRead : Measurable read :=
    ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_fst.snd.snd).prodMk measurable_snd
  have hAllowed := hRead ((G).measurableSet_recordedSectionArmAllowed S F
    (D).markPosition (D).measurable_markPositions fill j)
  have hWeight : Measurable (fun p : W × Arm ↦ subperiodSplitArmWeight b root v (r := r) τ σ F j (p.1.2, p.2)) :=
    (measurable_subperiodSplitArmWeight b root v τ σ F j).comp (measurable_fst.snd.prodMk measurable_snd)
  change Measurable (({p : W × Arm | p.2 ∈ splitAllowed b root (r := r) S F radius regularity clearance
    anchorCap visitorCap baseline fill p.1 j}).indicator
      (fun p ↦ subperiodSplitArmWeight b root v (r := r) τ σ F j (p.1.2, p.2)))
  exact hWeight.indicator hAllowed

private theorem splitVariableArmWeight_le_one (j : RemainingArm F) (p : W × Arm) :
    splitVariableArmWeight b root v (r := r) τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j p ≤ 1 :=
  (indicator_le_self' (fun _ _ ↦ bot_le) p.2).trans (subperiodSplitArmWeight_le_one b root v τ σ F j (p.1.2, p.2))

/-- The normalized tested split-arm law, with a measurable pinned fallback
on empty fibres. Its parameter contains both root endpoints and the record. -/
def subperiodSplitAcceptedArmKernel (j : RemainingArm F) : Kernel W Arm :=
  normalizeWeightedArm (splitVariableReference b root hr τ σ F j)
    (measurable_splitVariableArmWeight b root v (r := r) τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j)

local notation "accepted" => subperiodSplitAcceptedArmKernel b root v hr τ σ S F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "tested" => fun x y ↦ subperiodSplitTestedArmMeasure b root v τ σ F hr x y radius regularity clearance
  anchorCap visitorCap baseline S fill

instance (j : RemainingArm F) : IsMarkovKernel (accepted j) :=
  normalizeWeightedArm_isMarkov _ _ (splitVariableArmWeight_le_one b root v (r := r) τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill j)

private theorem splitVariableReference_withDensity_eq_tested (j : RemainingArm F) (x y : X) (z : Z) :
    (splitVariableReference b root hr τ σ F j ((x, y), z)).withDensity
      (fun a ↦ splitVariableArmWeight b root v (r := r) τ σ S F radius regularity clearance
        anchorCap visitorCap baseline fill j (((x, y), z), a)) = (tested x y) z j := by
  rw [splitVariableReference_apply]
  let D' := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
  let T := (D'.dynamicGeometry baseline).allowedArms S F D'.markPosition fill z j
  change (subperiodSplitLiftedKernel b hr root τ σ x y j.val z.1).withDensity
    (T.indicator (fun a ↦ subperiodSplitArmWeight b root v (r := r) τ σ F j (z, a))) = _
  have hT : MeasurableSet T := measurable_prodMk_left (x := z)
    ((D'.dynamicGeometry baseline).measurableSet_recordedSectionArmAllowed S F D'.markPosition
      D'.measurable_markPositions fill j)
  exact withDensity_indicator hT _

private theorem splitWeightedArmMass_eq_tested (j : RemainingArm F) (x y : X) (z : Z) :
    weightedArmMass (splitVariableReference b root hr τ σ F j)
      (splitVariableArmWeight b root v (r := r) τ σ S F radius regularity clearance
        anchorCap visitorCap baseline fill j) ((x, y), z) = (tested x y) z j univ := by
  have h := congrArg (fun μ : Measure Arm ↦ μ univ)
    (splitVariableReference_withDensity_eq_tested b root v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j x y z)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h

/-- The fallback is the original pin measure precisely on a zero tested
fibre. Every other fibre is its actual tested measure divided by its mass. -/
theorem subperiodSplitAcceptedArmKernel_apply (j : RemainingArm F) (x y : X) (z : Z) :
    accepted j ((x, y), z) = if (tested x y) z j univ = 0 then subperiodSplitLiftedKernel b hr root τ σ x y j.val z.1
      else ((tested x y) z j univ)⁻¹ • (tested x y) z j := by
  let K := splitVariableReference b root hr τ σ F j
  let w := splitVariableArmWeight b root v (r := r) τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill j
  have hw : Measurable w := measurable_splitVariableArmWeight b root v (r := r) τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill j
  let p : W := ((x, y), z)
  have hMass : weightedArmMass K w p = (tested x y) z j univ :=
    splitWeightedArmMass_eq_tested b root v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j x y z
  change normalizeWeightedArm K hw p = _
  by_cases hM : (tested x y) z j univ = 0
  · have hp : p ∉ {q | ∫⁻ a, w (q, a) ∂K q = 0}ᶜ := not_not_intro (hMass.trans hM)
    unfold normalizeWeightedArm
    rw [Kernel.piecewise_apply, ite_eq_right hp, ite_eq_left hM]
    exact splitVariableReference_apply b root hr τ σ F j x y z
  · rw [normalizeWeightedArm_eq_smul K hw p (fun h ↦ hM (hMass ▸ h)), hMass, ite_eq_right hM]
    exact congrArg (((tested x y) z j univ)⁻¹ • ·)
      (splitVariableReference_withDensity_eq_tested b root v hr τ σ S F radius regularity clearance
        anchorCap visitorCap baseline fill j x y z)

theorem subperiodSplitTestedArmMeasure_smul_accepted (j : RemainingArm F) (x y : X) (z : Z) :
    (tested x y) z j univ • accepted j ((x, y), z) = (tested x y) z j := by
  have hMass := splitWeightedArmMass_eq_tested b root v hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill j x y z
  have hBound := splitVariableArmWeight_le_one b root v (r := r) τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill j
  rw [← hMass]
  exact (normalizeWeightedArm_smul _ _ hBound ((x, y), z)).trans
    (splitVariableReference_withDensity_eq_tested b root v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j x y z)

/-- One shared endpoint index per live bath mark, and two indices for
the independently moved sides of the root. -/
abbrev SubperiodSplitEndpointIndex {I : Type*} (root : I) (F : Finset I) :=
  {i : I // i ∉ F ∧ i ≠ root} ⊕ Fin 2

local notation "Index" => SubperiodSplitEndpointIndex root F

def subperiodSplitEndpointIndex (j : RemainingArm F) : Index :=
  if hi : j.val.1 = root then .inr j.val.2 else .inl ⟨j.val.1, j.property, hi⟩

/-- Insert the new endpoints of the surviving labels while keeping each
recorded frozen pin, lift and exterior configuration fixed. -/
def subperiodSplitEndpointObservation (z : Z) (u : Index → X) : W :=
  ((u (.inr 0), u (.inr 1)),
    (((z.1.1.1, fun j ↦ if hj : j.val ∈ F then z.1.1.2 j else u (.inl ⟨j.val, hj, j.property⟩)), z.1.2), z.2))

theorem measurable_subperiodSplitEndpointObservation :
    Measurable (fun p : Z × (Index → X) ↦ subperiodSplitEndpointObservation b root F p.1 p.2) := by
  have hBath : Measurable (fun p : Z × (Index → X) ↦ fun j : {i : Fin b.particles // i ≠ root} ↦
      if hj : j.val ∈ F then p.1.1.1.2 j else p.2 (.inl ⟨j.val, hj, j.property⟩)) := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases hj : j.val ∈ F
    · simpa only [dite_eq_left hj, Function.comp_def] using ((measurable_pi_apply j).comp
        (measurable_fst.fst.fst.snd : Measurable (fun p : Z × (Index → X) ↦ p.1.1.1.2)))
    · simpa only [dite_eq_right hj, Function.comp_def] using ((measurable_pi_apply (.inl ⟨j.val, hj, j.property⟩ : Index)).comp
        (measurable_snd : Measurable (fun p : Z × (Index → X) ↦ p.2)))
  exact (((measurable_pi_apply (.inr 0 : Index)).comp measurable_snd).prodMk
    ((measurable_pi_apply (.inr 1 : Index)).comp measurable_snd)).prodMk
      (((measurable_fst.fst.fst.fst.prodMk hBath).prodMk measurable_fst.fst.snd).prodMk measurable_fst.snd)

/-- The endpoint list of the actual split record, sharing bath marks and
retaining the two prescribed root-side positions. -/
def subperiodSplitObservedEndpoints (x y : X) (z : Z) : Index → X
  | .inl i => z.1.1.2 ⟨i.val, i.property.2⟩
  | .inr d => subperiodHalfAt (x, y) d

theorem subperiodSplitEndpointObservation_observed (x y : X) (z : Z) :
    subperiodSplitEndpointObservation b root F z (subperiodSplitObservedEndpoints b root F x y z) = ((x, y), z) := by
  have h : (fun j : {i : Fin b.particles // i ≠ root} ↦
      if hj : j.val ∈ F then z.1.1.2 j else
        subperiodSplitObservedEndpoints b root F x y z (.inl ⟨j.val, hj, j.property⟩)) = z.1.1.2 := by
    funext j
    by_cases hj : j.val ∈ F <;> simp only [hj, dite_true, dite_false, subperiodSplitObservedEndpoints]
  unfold subperiodSplitEndpointObservation
  rw [h]
  rfl

/-- The normalized one-arm kernel with only the arm's own endpoint as a
live parameter. The other inserted live coordinates are arbitrary fillers. -/
def subperiodSplitRecordedArmKernel (j : RemainingArm F) : Kernel (Z × X) Arm :=
  (accepted j).comap (fun p ↦ subperiodSplitEndpointObservation b root F p.1 (fun _ ↦ p.2))
    ((measurable_subperiodSplitEndpointObservation b root F).comp
      (measurable_fst.prodMk (Measurable.of_eval fun _ ↦ measurable_snd)))

local notation "recordedKernel" => subperiodSplitRecordedArmKernel b root v hr τ σ S F radius regularity clearance
  anchorCap visitorCap baseline fill

instance (j : RemainingArm F) : IsMarkovKernel (recordedKernel j) := by
  unfold subperiodSplitRecordedArmKernel
  infer_instance

/-- Endpoint model on the physical split coordinates with the supplied
comparison edge set, using the actual normalized individual arm laws. -/
def subperiodSplitEndpointModel (E : Finset (CanonicalSubperiodPair.Edge τ σ F)) (z : Z) :
    OpenArmEndpointModel Index X (RemainingArm F) (CanonicalSubperiodPair.Edge τ σ F) (fun _ ↦ Arm) :=
  OpenArmEndpointModel.ofIndividualKernels (subperiodSplitEndpointIndex b root F)
    (fun j ↦ (recordedKernel j).comap (Prod.mk z) measurable_prodMk_left)
    (CanonicalSubperiodPair.ends τ σ F) E (CanonicalSubperiodPair.deficit τ σ F v r)
    (CanonicalSubperiodPair.measurable_deficit τ σ F v r)
    (fun e a ↦ (CanonicalSubperiodPair.deficit_mem_Icc τ σ F v r e a).1)
    (fun e a ↦ (CanonicalSubperiodPair.deficit_mem_Icc τ σ F v r e a).2)

local notation "model" => subperiodSplitEndpointModel b root v hr τ σ S F radius regularity clearance
  anchorCap visitorCap baseline fill

theorem subperiodSplitArmWeight_eq_canonical (z : Z) (j : RemainingArm F) (a : Arm) :
    subperiodSplitArmWeight b root v (r := r) τ σ F j (z, a) =
      canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inl j)) z.2 (fun _ ↦ a) *
        canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inl j)) z.2 (fun _ ↦ a) := by
  change ((splitPieces root r τ σ F 0).factor subperiodArmInterval v r (.inr (.inl j)) z (fun _ ↦ a)) *
    ((splitPieces root r τ σ F 1).factor subperiodArmInterval v r (.inr (.inl j)) z (fun _ ↦ a)) = _
  rw [splitFactor_eq_liftedFactor, splitFactor_eq_liftedFactor]

private theorem splitAccepted_congr (p q : W) (j : RemainingArm F)
    (hAnchor : ∀ a, (D).anchorPosition (p.1, p.2.1) a = (D).anchorPosition (q.1, q.2.1) a)
    (hMarks : ∀ i ∈ F, ∀ s, (D).markPosition (p.1, p.2.1) i s = (D).markPosition (q.1, q.2.1) i s)
    (hFrozen : p.2.2 = q.2.2)
    (hEnd : (D).markPosition (p.1, p.2.1) j.val.1 j.val.2 = (D).markPosition (q.1, q.2.1) j.val.1 j.val.2) :
    accepted j p = accepted j q := by
  have hRef : splitVariableReference b root hr τ σ F j p = splitVariableReference b root hr τ σ F j q := by
    simp only [splitVariableReference, Kernel.comap_apply]
    apply congrArg (openArmTaggedLiftedPinnedKernel (subperiodCanonicalAnchorTag τ σ j.val) b.side hr)
    exact Prod.ext (funext fun _ ↦ hAnchor _) (funext fun _ ↦ hEnd)
  have hAllowed : splitAllowed b root (r := r) S F radius regularity clearance anchorCap visitorCap baseline fill p j =
      splitAllowed b root (r := r) S F radius regularity clearance anchorCap visitorCap baseline fill q j := by
    unfold splitAllowed
    rw [hFrozen]
    exact (D).allowedArms_congr_other_marks baseline S F fill hAnchor hMarks q.2.2 j hEnd
  have hWeight : (fun a ↦ splitVariableArmWeight b root v (r := r) τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill j (p, a)) =
      fun a ↦ splitVariableArmWeight b root v (r := r) τ σ S F radius regularity clearance
        anchorCap visitorCap baseline fill j (q, a) := by
    funext a
    simp only [splitVariableArmWeight, hAllowed, subperiodSplitArmWeight_eq_canonical, hFrozen]
  obtain ⟨⟨x, y⟩, z⟩ := p
  obtain ⟨⟨x', y'⟩, z'⟩ := q
  have hTest : (tested x y) z j = (tested x' y') z' j := by
    rw [← splitVariableReference_withDensity_eq_tested, ← splitVariableReference_withDensity_eq_tested, hRef, hWeight]
  rw [subperiodSplitAcceptedArmKernel_apply, subperiodSplitAcceptedArmKernel_apply, hTest]
  rw [← splitVariableReference_apply b root hr τ σ F j x y z,
    ← splitVariableReference_apply b root hr τ σ F j x' y' z', hRef]

private theorem splitEndpointObservation_mark_frozen (z : Z) (u : Index → X) (hRoot : root ∉ F)
    {i : Fin b.particles} (hi : i ∈ F) (s : Fin 2) :
    let p := subperiodSplitEndpointObservation b root F z u
    splitVariableMark b root (p.1, p.2.1) i s = z.1.1.2 ⟨i, fun h ↦ hRoot (h ▸ hi)⟩ := by
  intro p
  have hne : i ≠ root := fun h ↦ hRoot (h ▸ hi)
  change subperiodSplitMarkPosition b root p.1.1 p.1.2 p.2.1 i s = _
  rw [subperiodSplitMarkPosition_bath b root p.1.1 p.1.2 p.2.1 ⟨i, hne⟩ s]
  change (if hj : i ∈ F then z.1.1.2 ⟨i, hne⟩ else u (.inl ⟨i, hj, hne⟩)) = _
  rw [dite_eq_left hi]

/-- Reinserting the endpoint list puts the coordinate selected by an arm
at that arm's actual physical endpoint. -/
theorem subperiodSplitEndpointObservation_mark_live (z : Z) (u : Index → X) (j : RemainingArm F) :
    let p := subperiodSplitEndpointObservation b root F z u
    subperiodSplitMarkPosition b root p.1.1 p.1.2 p.2.1 j.val.1 j.val.2 =
      u (subperiodSplitEndpointIndex b root F j) := by
  intro p
  have hSide (s : Fin 2) : subperiodHalfAt (u (.inr 0), u (.inr 1)) s = u (.inr s) := by
    fin_cases s <;> rfl
  by_cases h : j.val.1 = root
  · unfold subperiodSplitEndpointIndex
    rw [dite_eq_left h, h, subperiodSplitMarkPosition_root]
    exact hSide j.val.2
  · rw [subperiodSplitMarkPosition_bath b root p.1.1 p.1.2 p.2.1 ⟨j.val.1, h⟩ j.val.2]
    unfold subperiodSplitEndpointIndex
    rw [dite_eq_right h]
    change (if hi : j.val.1 ∈ F then z.1.1.2 ⟨j.val.1, h⟩ else u (.inl ⟨j.val.1, hi, h⟩)) = _
    rw [dite_eq_right j.property]

/-- The model samples the actual normalized arms at a whole list of
proposed surviving positions. Each local kernel reads only its own one. -/
theorem subperiodSplitEndpointModel_sample (E : Finset (CanonicalSubperiodPair.Edge τ σ F))
    (z : Z) (u : Index → X) (hRoot : root ∉ F) :
    (model E z).sample u =
      Measure.pi (fun j ↦ accepted j (subperiodSplitEndpointObservation b root F z u)) := by
  change Measure.pi (fun j : RemainingArm F ↦
    accepted j (subperiodSplitEndpointObservation b root F z (fun _ ↦ u (subperiodSplitEndpointIndex b root F j)))) = _
  apply congrArg Measure.pi
  funext j
  let p := subperiodSplitEndpointObservation b root F z (fun _ ↦ u (subperiodSplitEndpointIndex b root F j))
  let q := subperiodSplitEndpointObservation b root F z u
  refine splitAccepted_congr b root v hr τ σ S F radius regularity clearance anchorCap visitorCap baseline fill p q j
    (fun _ ↦ rfl) ?_ rfl ?_
  · intro i hi s
    exact (splitEndpointObservation_mark_frozen b root F z _ hRoot hi s).trans
      (splitEndpointObservation_mark_frozen b root F z u hRoot hi s).symm
  · exact (subperiodSplitEndpointObservation_mark_live b root F z (fun _ ↦ u (subperiodSplitEndpointIndex b root F j)) j).trans
      (subperiodSplitEndpointObservation_mark_live b root F z u j).symm

local notation "survivor" => fun x y ↦ subperiodSplitSurvivorKernel b root v τ σ F hr x y radius regularity clearance
  anchorCap visitorCap baseline S fill

/-- Multiplication by the product of the tested masses restores the
actual survivor kernel, including fibres whose product mass is zero. -/
theorem subperiodSplitEndpointModel_smul_sample (E : Finset (CanonicalSubperiodPair.Edge τ σ F))
    (z : Z) (x y : X) (hRoot : root ∉ F) :
    (∏ j, (tested x y) z j univ) • (model E z).sample (subperiodSplitObservedEndpoints b root F x y z) =
      (survivor x y) z := by
  rw [subperiodSplitEndpointModel_sample b root v hr τ σ S F radius regularity clearance anchorCap visitorCap
    baseline fill E z _ hRoot, subperiodSplitEndpointObservation_observed, subperiodSplitSurvivorKernel_apply]
  have hMass (j : RemainingArm F) : (tested x y) z j univ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (subperiodSplitTestedArmMeasure_univ_le_one b root v τ σ F hr x y
      radius regularity clearance anchorCap visitorCap baseline S fill z j)
  have (j : RemainingArm F) : IsFiniteMeasure (accepted j ((x, y), z)) := inferInstance
  rw [pi_smul_finite (fun j ↦ accepted j ((x, y), z)) (fun j ↦ (tested x y) z j univ) hMass]
  exact congrArg Measure.pi (funext fun j ↦ subperiodSplitTestedArmMeasure_smul_accepted b root v hr τ σ
    S F radius regularity clearance anchorCap visitorCap baseline fill j x y z)

/-- The exact moment of any finite comparison product under the physical
survivor kernel is its normalized endpoint-model moment times the mass. -/
theorem subperiodSplitEndpointModel_interaction_moment (E : Finset (CanonicalSubperiodPair.Edge τ σ F))
    (z : Z) (x y : X) (hRoot : root ∉ F) :
    (∫⁻ a, ∏ e ∈ E, ENNReal.ofReal (1 - CanonicalSubperiodPair.deficit τ σ F v r e (fun j ↦ a j.val))
      ∂(survivor x y) z) =
    (∏ j, (tested x y) z j univ) * ENNReal.ofReal
      ((model E z).interactionWeight (subperiodSplitObservedEndpoints b root F x y z)) := by
  let μ := (model E z).sample (subperiodSplitObservedEndpoints b root F x y z)
  let g (a : RemainingArm F → Arm) : ℝ := ∏ e ∈ E, (1 - CanonicalSubperiodPair.deficit τ σ F v r e (fun j ↦ a j.val))
  have hg : Measurable g := Finset.measurable_prod _ (fun e _ ↦ measurable_const.sub
    ((CanonicalSubperiodPair.measurable_deficit τ σ F v r e).comp
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val)))
  have hg₀ (a : RemainingArm F → Arm) : 0 ≤ g a := Finset.prod_nonneg fun e _ ↦
    sub_nonneg.mpr (CanonicalSubperiodPair.deficit_mem_Icc τ σ F v r e _).2
  have hg₁ (a : RemainingArm F → Arm) : g a ≤ 1 := Finset.prod_le_one₀
    (fun e _ ↦ sub_nonneg.mpr (CanonicalSubperiodPair.deficit_mem_Icc τ σ F v r e _).2)
    (fun e _ ↦ sub_le_self _ (CanonicalSubperiodPair.deficit_mem_Icc τ σ F v r e _).1)
  have : IsProbabilityMeasure μ := (model E z).markov.isProbabilityMeasure _
  have hInt : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable 1
    (Eventually.of_forall fun a ↦ by rw [Real.norm_of_nonneg (hg₀ a)]; exact hg₁ a)
  rw [← subperiodSplitEndpointModel_smul_sample b root v hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill E z x y hRoot, lintegral_smul_measure, smul_eq_mul]
  apply congrArg ((∏ j, (tested x y) z j univ) * ·)
  change _ = ENNReal.ofReal (∫ a, g a ∂μ)
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hg₀)]
  apply lintegral_congr
  intro a
  exact (ENNReal.ofReal_prod_of_nonneg fun e _ ↦
    sub_nonneg.mpr (CanonicalSubperiodPair.deficit_mem_Icc τ σ F v r e _).2).symm

/-- The model with all edges computes the exact mutual interaction in the
actual split-open terminal slice. -/
theorem subperiodSplitEndpointModel_terminal_moment (z : Z) (x y : X) (hRoot : root ∉ F) :
    (∫⁻ a, subperiodSplitMutualDensity root v r τ σ F z a ∂(survivor x y) z) =
      (∏ j, (tested x y) z j univ) * ENNReal.ofReal
        ((model Finset.univ z).interactionWeight (subperiodSplitObservedEndpoints b root F x y z)) := by
  simp only [subperiodSplitMutualDensity_eq_pairProduct]
  exact subperiodSplitEndpointModel_interaction_moment b root v hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill Finset.univ z x y hRoot

/-- The same physical terminal moment is realized on the bounded-degree
graph determined by the original anchors. -/
theorem subperiodSplitEndpointModel_cutoff_moment (z : Z) (x y : X) (hRoot : root ∉ F)
    (hRange : confinementRange v ≤ radius) :
    let D' := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
    let E := CanonicalSubperiodPair.cutoffEdges D' τ σ F z.1
    let K := subperiodSplitSurvivorKernel b root v τ σ F hr x y radius regularity clearance
      anchorCap visitorCap baseline Finset.univ fill
    let μ := subperiodSplitTestedArmMeasure b root v τ σ F hr x y radius regularity clearance
      anchorCap visitorCap baseline Finset.univ fill z
    let M := subperiodSplitEndpointModel b root v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill E z
    (∫⁻ a, subperiodSplitMutualDensity root v r τ σ F z a ∂K z) =
      (∏ j, μ j univ) * ENNReal.ofReal (M.interactionWeight (subperiodSplitObservedEndpoints b root F x y z)) := by
  intro D' E K μ M
  have hCut := CanonicalSubperiodPair.subperiodSplitMutualDensity_eq_cutoff_ae b τ σ F v hr radius regularity clearance
    anchorCap visitorCap hRange root x y baseline fill z
  exact (lintegral_congr_ae hCut).trans
    (subperiodSplitEndpointModel_interaction_moment b root v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill E z x y hRoot)

private theorem splitDiagonal_reference_eq (z : Z) (x : X) (j : RemainingArm F) :
    subperiodSplitLiftedKernel b hr root τ σ x x j.val z.1 =
      canonicalSubperiodLiftKernel b hr τ σ j.val (subperiodDiagonalClosedRecord b root x z.1) := by
  rw [canonicalSubperiodLiftKernel, subperiodSplitLiftedKernel, Kernel.comap_apply, Kernel.comap_apply]
  rfl

/-- At equal root endpoints the tested split measure is exactly the
canonical closed weighted measure in the original frozen coordinates. -/
theorem subperiodSplitTestedArmMeasure_diagonal_eq (z : Z) (x : X) (hRoot : root ∉ F) (j : RemainingArm F) :
    let cz := (subperiodDiagonalClosedRecord b root x z.1, z.2)
    let C := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
    (tested x x) z j = (canonicalSubperiodLiftKernel b hr τ σ j.val cz.1).withDensity
      (((C.dynamicGeometry baseline).allowedArms S F C.markPosition fill cz j).indicator (fun a ↦
        canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inl j)) cz.2 (fun _ ↦ a) *
          canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inl j)) cz.2 (fun _ ↦ a))) := by
  intro cz C
  let A := (C.dynamicGeometry baseline).allowedArms S F C.markPosition fill cz j
  have hA : MeasurableSet A := measurable_prodMk_left (x := cz)
    ((C.dynamicGeometry baseline).measurableSet_recordedSectionArmAllowed S F C.markPosition C.measurable_markPositions fill j)
  rw [withDensity_indicator hA]
  unfold subperiodSplitTestedArmMeasure
  dsimp only
  rw [splitDiagonal_reference_eq b root hr τ σ F z x j,
    ← canonicalSubperiodDiagonalAllowedArms_eq b root x r radius regularity clearance anchorCap visitorCap
      baseline z.1 S hRoot fill z.2 j]
  exact congrArg (Measure.withDensity _) (funext fun a ↦ subperiodSplitArmWeight_eq_canonical b root v τ σ F z j a)

private theorem canonicalRecorded_reference_eq (j : RemainingArm F)
    (e : SubperiodFrozenMarkExterior b F) (u : UnfrozenMarkPositions b F) :
    canonicalSubperiodRecordedArmKernel b hr τ σ F j (e, u (canonicalSubperiodRemainingPair b F j)) =
      canonicalSubperiodLiftKernel b hr τ σ j.val ((splitCanonicalSubperiodFrozenMarks b F).symm (e, u)).1 := by
  let k := canonicalSubperiodRemainingPair b F j
  let z := (splitCanonicalSubperiodFrozenMarks b F).symm (e, u)
  let z' := canonicalSubperiodArmRecord b F (e, u k)
  have hU (w : UnfrozenMarkPositions b F) :
      ((splitCanonicalSubperiodFrozenMarks b F).symm (e, w)).1.1.2 j.val.1 = w k := by
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side)
      (fun i ↦ i ∈ F)).symm (e.1.2, w) j.val.1 = _
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, j.property, k,
      canonicalSubperiodRemainingPair]
  have hPin : z'.1.1.2 j.val.1 = z.1.1.2 j.val.1 :=
    (hU (fun _ ↦ u k)).trans (hU u).symm
  rw [canonicalSubperiodRecordedArmKernel, Kernel.comap_apply]
  change canonicalSubperiodLiftKernel b hr τ σ j.val z'.1 = canonicalSubperiodLiftKernel b hr τ σ j.val z.1
  simp only [canonicalSubperiodLiftKernel, Kernel.comap_apply, subperiodOuterArmEndpoint_canonical, hPin]
  rfl

/-- Normalization on the diagonal agrees with the closed physical model,
including the original pinned fallback when the tested mass is zero. -/
theorem subperiodSplitAcceptedArmKernel_diagonal_eq (z : Z) (x : X) (hRoot : root ∉ F) (j : RemainingArm F) :
    let cz := (subperiodDiagonalClosedRecord b root x z.1, z.2)
    let p := splitCanonicalSubperiodFrozenMarks b F cz
    accepted j ((x, x), z) =
      canonicalSubperiodAcceptedArmKernel b v hr τ σ S F radius regularity clearance
        anchorCap visitorCap baseline fill j (p.1, p.2 (canonicalSubperiodRemainingPair b F j)) := by
  intro cz p
  let q := (p.1, p.2 (canonicalSubperiodRemainingPair b F j))
  let K := canonicalSubperiodRecordedArmKernel b hr τ σ F j
  let w := canonicalSubperiodRecordedArmWeight b v (r := r) τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill j
  have hw : Measurable w := measurable_canonicalSubperiodRecordedArmWeight b v (r := r) τ σ S F radius regularity
    clearance anchorCap visitorCap baseline fill j
  have hReassemble : (splitCanonicalSubperiodFrozenMarks b F).symm (p.1, p.2) = cz := by
    rw [Prod.eta]
    exact (splitCanonicalSubperiodFrozenMarks b F).symm_apply_apply cz
  have hK : K q = subperiodSplitLiftedKernel b hr root τ σ x x j.val z.1 := by
    unfold K q
    rw [canonicalRecorded_reference_eq b hr τ σ F j p.1 p.2, hReassemble]
    exact (splitDiagonal_reference_eq b root hr τ σ F z x j).symm
  have hTest : (K q).withDensity (fun a ↦ w (q, a)) = (tested x x) z j := by
    have h := canonicalSubperiodRecordedArmKernel_withDensity_eq_actual b v hr τ σ S F radius regularity
      clearance anchorCap visitorCap baseline fill j p.1 p.2
    dsimp only at h
    rw [hReassemble] at h
    exact h.trans (subperiodSplitTestedArmMeasure_diagonal_eq b root v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill z x hRoot j).symm
  have hMass := congrArg (fun μ : Measure Arm ↦ μ univ) hTest
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hMass
  change weightedArmMass K w q = (tested x x) z j univ at hMass
  change accepted j ((x, x), z) = normalizeWeightedArm K hw q
  rw [subperiodSplitAcceptedArmKernel_apply]
  by_cases h0 : (tested x x) z j univ = 0
  · have hq : q ∉ {p' | ∫⁻ a, w (p', a) ∂K p' = 0}ᶜ := not_not_intro (hMass.trans h0)
    unfold normalizeWeightedArm
    rw [Kernel.piecewise_apply, ite_eq_right hq, ite_eq_left h0, hK]
  · rw [normalizeWeightedArm_eq_smul K hw q (fun h ↦ h0 (hMass ▸ h)), hMass, ite_eq_right h0, hTest]

/-- The diagonal split model and the closed endpoint model have the same
normalized sample, at the same observed positions and frozen lifts. -/
theorem subperiodSplitEndpointModel_diagonal_sample_eq (E : Finset (CanonicalSubperiodPair.Edge τ σ F))
    (z : Z) (x : X) (hRoot : root ∉ F) :
    let cz := (subperiodDiagonalClosedRecord b root x z.1, z.2)
    let p := splitCanonicalSubperiodFrozenMarks b F cz
    (model E z).sample (subperiodSplitObservedEndpoints b root F x x z) =
      (canonicalSubperiodEndpointModel b v hr τ σ S F radius regularity clearance
        anchorCap visitorCap baseline fill p.1).sample p.2 := by
  intro cz p
  rw [subperiodSplitEndpointModel_sample b root v hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill E z _ hRoot, subperiodSplitEndpointObservation_observed]
  apply congrArg Measure.pi
  funext j
  exact subperiodSplitAcceptedArmKernel_diagonal_eq b root v hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill z x hRoot j

/-- At the diagonal, using the same graph gives the very same positive
selection coefficient as in the closed model. -/
theorem subperiodSplitEndpointModel_diagonal_selectionWeight_eq (E : Finset (CanonicalSubperiodPair.Edge τ σ F))
    (z : Z) (x : X) (hRoot : root ∉ F) (q : ℝ) (s : RemainingArm F → Bool) :
    let cz := (subperiodDiagonalClosedRecord b root x z.1, z.2)
    let p := splitCanonicalSubperiodFrozenMarks b F cz
    let C := canonicalSubperiodEndpointModel b v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill p.1
    (model E z).selectionWeight q s (subperiodSplitObservedEndpoints b root F x x z) =
      ({ C with edges := E } : OpenArmEndpointModel {i : Fin b.particles // i ∉ F} X (RemainingArm F)
        (CanonicalSubperiodPair.Edge τ σ F) (fun _ ↦ Arm)).selectionWeight q s p.2 := by
  intro cz p C
  have hSample := subperiodSplitEndpointModel_diagonal_sample_eq b root v hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill E z x hRoot
  change (model E z).sample (subperiodSplitObservedEndpoints b root F x x z) = C.sample p.2 at hSample
  unfold OpenArmEndpointModel.selectionWeight
  dsimp only
  rw [hSample]
  rfl

/-- The independent normalized sample is jointly measurable in the
observed frozen record and all variable surviving endpoints. -/
def subperiodSplitEndpointJointSample : Kernel (Z × (Index → X)) (RemainingArm F → Arm) :=
  openArmProductKernel fun j ↦ (recordedKernel j).comap (fun p ↦ (p.1, p.2 (subperiodSplitEndpointIndex b root F j)))
    (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd))

local notation "jointSample" => subperiodSplitEndpointJointSample b root v hr τ σ S F radius regularity clearance
  anchorCap visitorCap baseline fill

instance : IsMarkovKernel jointSample := by
  unfold subperiodSplitEndpointJointSample
  infer_instance

theorem subperiodSplitEndpointJointSample_apply (E : Finset (CanonicalSubperiodPair.Edge τ σ F))
    (z : Z) (u : Index → X) : jointSample (z, u) = (model E z).sample u := rfl

/-- A fixed set of physical comparisons gives a measurable selection
coefficient with the frozen record still random. -/
theorem measurable_subperiodSplitSelectionWeight (E : Finset (CanonicalSubperiodPair.Edge τ σ F))
    (q : ℝ) (s : RemainingArm F → Bool) :
    Measurable (fun p : Z × (Index → X) ↦ (model E p.1).selectionWeight q s p.2) := by
  let κ := jointSample
  let d := CanonicalSubperiodPair.deficit τ σ F v r
  change Measurable (fun p ↦ cuttingLabelProbability (fun _ : RemainingArm F ↦ q) s *
    armInteractionExpansion E (openArmSupport (CanonicalSubperiodPair.ends τ σ F)) q
      (fun H ↦ ∫ a, ∏ e ∈ H, d e (fun j ↦ a j.val) ∂κ p) s)
  unfold armInteractionExpansion
  refine measurable_const.mul (Finset.measurable_sum _ fun H _ ↦ ?_)
  split_ifs
  · apply measurable_const.mul
    have hProd : Measurable (fun a : RemainingArm F → Arm ↦ ∏ e ∈ H, d e (fun j ↦ a j.val)) :=
      Finset.measurable_prod _ fun e _ ↦ (CanonicalSubperiodPair.measurable_deficit τ σ F v r e).comp
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val)
    exact ((hProd.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  · exact measurable_const

/-- The random cutoff graph is measurable. Its cuts use the observed
anchors, so the graph may be computed before choosing the root endpoints. -/
theorem measurable_subperiodSplitCutoffSelectionWeight (q : ℝ) (s : RemainingArm F → Bool) :
    let D' := subperiodSplitFreezeData b root 0 0 r radius regularity clearance anchorCap visitorCap
    Measurable (fun p : Z × (Index → X) ↦
      (model (CanonicalSubperiodPair.cutoffEdges D' τ σ F p.1.1) p.1).selectionWeight q s p.2) := by
  intro D'
  let Edge := CanonicalSubperiodPair.Edge τ σ F
  let P := Z × (Index → X)
  let cut (p : P) := CanonicalSubperiodPair.cutoffEdges D' τ σ F p.1.1
  let f (E : Finset Edge) (p : P) := (model E p.1).selectionWeight q s p.2
  have hEdge (e : Edge) : MeasurableSet {p : P | e ∈ cut p} :=
    measurable_fst.fst (CanonicalSubperiodPair.measurableSet_mem_cutoffEdges D' τ σ F e)
  have hFibre (E : Finset Edge) : MeasurableSet {p : P | cut p = E} := by
    have hEq : {p : P | cut p = E} = ⋂ e : Edge, {p : P | e ∈ cut p ↔ e ∈ E} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter]
      exact Finset.ext_iff
    rw [hEq]
    apply MeasurableSet.iInter
    intro e
    by_cases he : e ∈ E
    · simpa only [he, iff_true] using hEdge e
    · simp only [he, iff_false]
      exact (hEdge e).compl
  have hSum : (fun p : P ↦ f (cut p) p) = fun p ↦ ∑ E : Finset Edge,
      ({p : P | cut p = E}).indicator (f E) p := by
    funext p
    rw [Finset.sum_eq_single (cut p)]
    · exact (indicator_of_mem (show p ∈ {q : P | cut q = cut p} from rfl) _).symm
    · exact fun E _ h ↦ indicator_of_notMem (fun hE ↦ h hE.symm) _
    · simp
  change Measurable (fun p : P ↦ f (cut p) p)
  rw [hSum]
  exact Finset.measurable_sum _ fun E _ ↦
    (measurable_subperiodSplitSelectionWeight b root v hr τ σ S F radius regularity clearance
      anchorCap visitorCap baseline fill E q s).indicator (hFibre E)

end
end BoseEinstein
