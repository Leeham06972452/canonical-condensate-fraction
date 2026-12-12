import BoseEinstein.OpenArmWholePeriodCanonicalFreezeTests

/-! Exact replay of the frozen history on the common physical whole-period prior. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory MarkedSegment OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

open private rootRemovedFrozenKernel from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates
open private openRootRecordedSample from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality
open private canonicalFibreRecordedSample_freezeArm_eq from BoseEinstein.OpenArmWholePeriodCanonicalFreezeGeometry
open private canonicalFibrePhysicalArmEquiv_eq_of_frozen from BoseEinstein.OpenArmWholePeriodCanonicalFrozenInteraction

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (D : Finset (Fin b.particles)) (t : s.FreeRootTag)
variable (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)
variable (hFrozen : ∀ i ∈ t.frozen, s.first i.val ∈ D)
variable (hSelected : ∀ j : RemainingArm t.frozen, t.selection j = true → s.first j.val.1.val ∈ D)
variable (a : CanonicalAssignmentFibre D s.first) (c : CanonicalAssignmentFibre D s.second)

local notation "s'" => s.canonicalFibreStitch D a c hFree
local notation "t'" => s.canonicalFibreFreeRootTag D t hFree hFrozen hSelected a c
local notation "eI" => s.canonicalFibreMarkEquiv D a c hFree
local notation "eA" => s.canonicalFibrePhysicalArmEquiv D a c hFree
local notation "L" => s.canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree t.root t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen

/-- Each physical frozen bridge keeps the tag at which it was sampled. -/
def FrozenArmTagsFit (z : Z) : Prop := ∀ j : FrozenArm F, (z.2 j).1 = s.freezeArmIndex j.val

variable [Fintype s.Exposed] [Fintype s.Exterior]

set_option synthInstance.maxHeartbeats 160000 in
theorem ae_frozenArmTagsFit : ∀ᵐ z ∂s.rootRemovedFreezeRecordMeasure F t.root, s.FrozenArmTagsFit t z := by
  let ν := s.rootRemovedExteriorMeasure t.root
  let K := rootRemovedFrozenKernel s F t.root
  have : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite _
  have hMeas : MeasurableSet {z : Z | s.FrozenArmTagsFit t z} := by
    unfold FrozenArmTagsFit
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_eq_fun
      (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)) measurable_const
  change ∀ᵐ z ∂ν ⊗ₘ K, s.FrozenArmTagsFit t z
  apply Measure.ae_compProd_of_ae_ae hMeas
  filter_upwards with z
  change ∀ᵐ p ∂K z, ∀ j : FrozenArm F, (p j).1 = s.freezeArmIndex j.val
  rw [ae_all_iff]
  intro j
  let q := (s.splitRootLiftedExterior t.root).symm (z, 0)
  change ∀ᵐ p ∂Measure.pi (fun i : FrozenArm F ↦ s.liftedFreezeArmKernel i.val q), (p j).1 = s.freezeArmIndex j.val
  exact (Measure.quasiMeasurePreserving_eval (fun i : FrozenArm F ↦ s.liftedFreezeArmKernel i.val q) j).ae
    ((s.freezeArmKernel_pins_ae j.val (s.projectLiftedExterior q)).mono fun _ h ↦ h.1)

variable (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "H" => s.physicalFreezeSampledLayout r reg clearance cap visitors
local notation "J" => physicalFreezeSampledLayout (s.canonicalFibreStitch D a c hFree) r reg clearance cap visitors
local notation "obs" => fun x y z ↦ openRootRecordedSample s t x y fill z
local notation "obs'" => fun x y z ↦ openRootRecordedSample (s') (t') x y fill (L z)
local notation "retag" => s.canonicalFibreRetagArm D hFree a c

omit [Fintype s.Exposed] in
set_option maxHeartbeats 1600000 in
/-- Every round of the actual frozen-only history agrees across the
canonical assignment fibre on records with their physical frozen tags. -/
theorem canonicalFibreFrozenAt_eq (x y : Torus b.side) (z : Z) (hFit : s.FrozenArmTagsFit t z) (n : ℕ) :
    ((J).context (obs' x y z)).rules.frozenAt F (obs' x y z).2 n =
      ((H).context (obs x y z)).rules.frozenAt F (obs x y z).2 n := by
  let p := obs x y z
  let p' := obs' x y z
  let C := (H).context p
  let C' := (J).context p'
  have hName (i : s.Active) (hi : i ∈ F) : eI i = i := Subtype.ext (s.fibreOutgoingLegPerm_eq_of_recorded D a _ (hFrozen i hi))
  have hRec (i : s.Active) (hi : i ∈ F) (d : Fin 2) : p'.2 i d = p.2 i d := by
    apply Prod.ext
    · exact canonicalFibreRecordedSample_freezeArm_eq s D t hFree hFrozen hSelected a c fill x y z i hi d
    · change (s').openRootPhysicalFreezeEnds (t').root x y (L z).1 i d = s.openRootPhysicalFreezeEnds t.root x y z.1 i d
      have h := s.canonicalFibreOpenRootPhysicalFreezeEnds_eq D t hFree hFrozen hSelected a c x y z i d
      rw [hName i hi] at h
      exact h
  have hRetag (i : s.Active) (hi : i ∈ F) (d : Fin 2) : retag (p.2 i d).1 = (p.2 i d).1 := by
    have ht : (p.2 i d).1.1 = s.freezeArmIndex (i, d) := by
      simp only [p, openRootRecordedSample, splitArmRecord, dite_eq_left hi]
      exact hFit ⟨(i, d), hi⟩
    change (eA (p.2 i d).1.1, (p.2 i d).1.2) = ((p.2 i d).1.1, (p.2 i d).1.2)
    rw [ht]
    rw [canonicalFibrePhysicalArmEquiv_eq_of_frozen s D t hFree hFrozen a c (s.freezeArmIndex (i, d)) hi]
    rfl
  change C'.rules.frozenAt F p'.2 n = C.rules.frozenAt F p.2 n
  induction n with
  | zero =>
    ext i
    change i ∈ C'.rules.initial F p'.2 ↔ i ∈ C.rules.initial F p.2
    erw [OpenArmFreezeRules.mem_initial, OpenArmFreezeRules.mem_initial]
    apply and_congr_right
    intro hi
    apply or_congr
    · change (∃ d, C'.initialArmBad (p'.2 i d)) ↔ (∃ d, C.initialArmBad (p.2 i d))
      apply exists_congr
      intro d
      rw [hRec i hi d]
      have h := s.canonicalFibreInitialArmBad_iff D t hFree hFrozen hSelected a c r reg clearance cap visitors fill x y z (p.2 i d).1 (p.2 i d).2
      rw [hRetag i hi d, Prod.eta] at h
      exact h
    · apply exists_congr
      intro j
      apply and_congr_right
      intro hj
      apply and_congr_right
      intro _
      change (∃ d e, C'.markClose (p'.2 i d).2 (p'.2 j e).2) ↔ (∃ d e, C.markClose (p.2 i d).2 (p.2 j e).2)
      simp only [hRec i hi, hRec j hj]
      rfl
  | succ n ih =>
    let G := C.rules.frozenAt F p.2 n
    have hG : G ⊆ F := C.rules.frozenAt_subset F p.2 n
    ext i
    change i ∈ C'.rules.step F p'.2 _ ↔ i ∈ C.rules.step F p.2 G
    erw [ih, OpenArmFreezeRules.mem_step, OpenArmFreezeRules.mem_step]
    apply or_congr Iff.rfl
    apply and_congr_right
    intro hi
    change (∃ d, C'.laterArmBad (openArmFrozenPieceIds (J).layout G p'.2)
      (openArmFrozenVertexIds (J).layout G p'.2) i d (p'.2 i d)) ↔
      (∃ d, C.laterArmBad (openArmFrozenPieceIds (H).layout G p.2)
        (openArmFrozenVertexIds (H).layout G p.2) i d (p.2 i d))
    apply exists_congr
    intro d
    rw [hRec i hi d]
    have h := s.canonicalFibreLaterArmBad_iff D t hFree hFrozen hSelected a c r reg clearance cap visitors fill x y z G hG i d (p.2 i d).1 (p.2 i d).2
    rw [hName i hi, hRetag i hi d, Prod.eta] at h
    exact h

/-- The replayed terminal frozen history is the same almost everywhere
on the common physical prior. -/
theorem ae_canonicalFibreOpenRootFrozenHistoryValid_iff :
    ∀ᵐ z ∂s.rootRemovedFreezeRecordMeasure F t.root,
      (s').openRootFrozenHistoryValid (t') r reg clearance cap visitors fill (L z) ↔
        s.openRootFrozenHistoryValid t r reg clearance cap visitors fill z := by
  filter_upwards [s.ae_frozenArmTagsFit t] with z hFit
  have h := s.canonicalFibreFrozenAt_eq D t hFree hFrozen hSelected a c r reg clearance cap visitors fill 0 0 z hFit (F).card
  exact iff_of_eq (congrArg (· = F) h)

end
end BoseEinstein.OpenArmWholePeriodStitch
