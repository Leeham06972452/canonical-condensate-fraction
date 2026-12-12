import BoseEinstein.OpenArmWholePeriodOpenRootCutoff
import BoseEinstein.OpenArmWholePeriodTaggedDeletionMeasure

/-! The open and closed branches use one retained whole-period reference. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

open private openRootBathReference from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private openRootExteriorLiftKernel from BoseEinstein.OpenArmWholePeriodOpenRootLiftedLaw
open private rootRemovedExteriorKernel exteriorLiftKernel_insertRootExposed rootRemovedFrozenKernel rootSurvivorIndex
  from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates
open private bathSurvivorKernel from BoseEinstein.OpenArmWholePeriodTaggedDeletionMeasure
open private openRootSurvivorWeight measurable_openRootSurvivorWeight from BoseEinstein.OpenArmWholePeriodOpenRootCutoff

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (x y : Torus b.side)

local notation "Record" => s.OpenRootFreezeRecord t.root t.frozen
local notation "Sample" => s.OpenRootFreezeBranch t.root t.frozen
local notation "Bath" => s.RootRemovedFreezeSample t.frozen t.root
local notation "RootArms" => Fin 2 → s.FreezeArm
local notation "κ" => s.openRootFreezeArmKernel t.root x y

/-- Separate the two lifted root arms from the other survivors. The
exposed root position is already fixed on each side. -/
def splitOpenRootSurvivors : Sample ≃ᵐ Bath × RootArms :=
  ((MeasurableEquiv.refl Record).prodCongr (s.splitRootSurvivors t.frozen t.root t.root_unfrozen)).trans
    MeasurableEquiv.prodAssoc.symm

private theorem openRootFreezeArmKernel_eq_closed_nonroot (z : s.RootRemovedExterior t.root) (j : s.Active × Fin 2)
    (hj : j.1 ≠ t.root) : κ j z = s.liftedFreezeArmKernel j ((s.splitRootLiftedExterior t.root).symm (z, 0)) := by
  let w := if (s.freezeArmIndex j).2 then y else x
  have h : κ j z = s.liftedFreezeArmKernel j ((s.splitRootLiftedExterior t.root).symm (z, w)) := rfl
  rw [h, splitRootLiftedExterior_symm_apply, splitRootLiftedExterior_symm_apply]
  exact s.liftedFreezeArmKernel_insertRootExposed t.root w 0 z.1 z.2 j hj

variable [Fintype s.Exposed] [Fintype s.Exterior]

private theorem openRootBathReference_eq_removed : openRootBathReference s t.root x = s.rootRemovedExteriorMeasure t.root := by
  have h : openRootExteriorLiftKernel s t.root x = rootRemovedExteriorKernel s t.root := by
    ext z : 1
    rw [openRootExteriorLiftKernel, rootRemovedExteriorKernel, Kernel.comap_apply, Kernel.comap_apply]
    exact exteriorLiftKernel_insertRootExposed s t.root x 0 z
  rw [openRootBathReference, rootRemovedExteriorMeasure, h]

private theorem openRootFrozenReference_eq_removed :
    openRootBathReference s t.root x ⊗ₘ (openArmProductKernel fun j : FrozenArm t.frozen ↦ κ j.val) =
      s.rootRemovedFreezeRecordMeasure t.frozen t.root := by
  rw [s.openRootBathReference_eq_removed t x, rootRemovedFreezeRecordMeasure]
  congr 1
  ext z : 1
  change Measure.pi _ = Measure.pi _
  apply congrArg Measure.pi
  funext j
  exact s.openRootFreezeArmKernel_eq_closed_nonroot t x y z j.val (fun h ↦ t.root_unfrozen (h ▸ j.property))

/-- The unweighted open cutoff branch on the original paths. -/
def openRootTaggedBranchReference : Measure Sample :=
  (openRootBathReference s t.root x ⊗ₘ (openArmProductKernel fun j : FrozenArm t.frozen ↦ κ j.val)) ⊗ₘ
    (openArmProductKernel (fun j : RemainingArm t.frozen ↦ κ j.val)).comap Prod.fst measurable_fst

/-- The reopened root pins retain the same bath as closed deletion, with
`x` and `y` chosen independently on the two sides. -/
def reopenedRootArmKernel : Kernel Bath RootArms :=
  (openArmProductKernel (fun d : Fin 2 ↦ κ (t.root, d))).comap (fun p ↦ p.1.1) measurable_fst.fst

instance : IsMarkovKernel (s.reopenedRootArmKernel t x y) := by
  unfold reopenedRootArmKernel
  infer_instance

omit [Fintype s.Exposed] [Fintype s.Exterior] in
private theorem measurePreserving_splitOpenRootArms (p : Record) :
    MeasurePreserving (s.splitRootSurvivors t.frozen t.root t.root_unfrozen)
      (Measure.pi (fun j : RemainingArm t.frozen ↦ κ j.val p.1))
      ((bathSurvivorKernel s t p).prod (Measure.pi fun d : Fin 2 ↦ κ (t.root, d) p.1)) := by
  let K (j : RemainingArm t.frozen) := κ j.val p.1
  let J := s.RootRemovedSurvivor t.frozen t.root
  let R := {j : RemainingArm t.frozen // ¬j.val.1 ≠ t.root}
  let e := (rootSurvivorIndex s t.frozen t.root t.root_unfrozen).symm
  let _ (j : RemainingArm t.frozen) : IsProbabilityMeasure (K j) := inferInstanceAs (IsProbabilityMeasure (κ j.val p.1))
  let _ (d : Fin 2) : SigmaFinite (K (e.symm d).val) := IsFiniteMeasure.toSigmaFinite _
  have h₁ := measurePreserving_piEquivPiSubtypeProd K (fun j ↦ j.val.1 ≠ t.root)
  have h₂ : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ s.FreezeArm) e)
      (Measure.pi (fun j : R ↦ K j.val)) (Measure.pi (fun d : Fin 2 ↦ κ (t.root, d) p.1)) := by
    have h (d : Fin 2) : (e.symm d).val.val = (t.root, d) := rfl
    simpa only [Equiv.symm_apply_apply, K, h] using
      measurePreserving_piCongrLeft (fun d : Fin 2 ↦ K (e.symm d).val) e
  have h₃ : bathSurvivorKernel s t p = Measure.pi (fun j : J ↦ K j.val) := by
    unfold bathSurvivorKernel
    rw [Kernel.comap_apply]
    apply congrArg Measure.pi
    funext j
    exact (s.openRootFreezeArmKernel_eq_closed_nonroot t x y p.1 j.val.val j.property).symm
  rw [h₃]
  exact ((MeasurePreserving.id (Measure.pi (fun j : J ↦ K j.val))).prod h₂).comp h₁

/-- Fubini over the two independently reopened root arms uses the same
tagged exterior and survivor measure as closed root deletion. -/
theorem lintegral_openRootTaggedBranchReference {f : Sample → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂s.openRootTaggedBranchReference t x y) =
      ∫⁻ p, ∫⁻ a, f ((s.splitOpenRootSurvivors t).symm (p, a))
        ∂s.reopenedRootArmKernel t x y p ∂s.taggedDeletionReference t := by
  let E := s.splitOpenRootSurvivors t
  let g := f ∘ E.symm
  let _ : SigmaFinite (s.rootRemovedFreezeRecordMeasure t.frozen t.root) := IsFiniteMeasure.toSigmaFinite _
  have hg : Measurable g := hf.comp E.symm.measurable
  have hInner : Measurable (fun p : Bath ↦ ∫⁻ a, g (p, a) ∂s.reopenedRootArmKernel t x y p) :=
    hg.lintegral_kernel_prod_right'
  rw [openRootTaggedBranchReference, s.openRootFrozenReference_eq_removed t x y, Measure.lintegral_compProd hf]
  change _ = ∫⁻ p, (fun q : Bath ↦ ∫⁻ a, g (q, a) ∂s.reopenedRootArmKernel t x y q) p ∂s.taggedDeletionReference t
  rw [taggedDeletionReference, Measure.lintegral_compProd hInner]
  apply lintegral_congr
  intro p
  let H (q : (s.RootRemovedSurvivor t.frozen t.root → s.FreezeArm) × RootArms) := g ((p, q.1), q.2)
  have hH : Measurable H := hg.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  let Q := s.splitRootSurvivors t.frozen t.root t.root_unfrozen
  calc
    _ = ∫⁻ u, H (Q u) ∂Measure.pi (fun j : RemainingArm t.frozen ↦ κ j.val p.1) := by
      apply lintegral_congr
      intro u
      change f (p, u) = f (p, Q.symm (Q u))
      rw [Q.symm_apply_apply]
    _ = ∫⁻ q, H q ∂(bathSurvivorKernel s t p).prod (Measure.pi fun d : Fin 2 ↦ κ (t.root, d) p.1) :=
      (s.measurePreserving_splitOpenRootArms t x y p).lintegral_comp hH
    _ = _ := lintegral_prod _ hH.aemeasurable

def reopenedRootWeight (f : Sample → ℝ≥0∞) (p : Bath) : ℝ≥0∞ :=
  ∫⁻ u, f ((s.splitOpenRootSurvivors t).symm (p, u)) ∂s.reopenedRootArmKernel t x y p

omit [Fintype s.Exposed] [Fintype s.Exterior] in
theorem measurable_reopenedRootWeight {f : Sample → ℝ≥0∞} (hf : Measurable f) :
    Measurable (s.reopenedRootWeight t x y f) :=
  (hf.comp (s.splitOpenRootSurvivors t).symm.measurable).lintegral_kernel_prod_right'

/-- The exact reopened root deletion keeps its original bath reference
and integrates only the two distinguished root arms. -/
theorem map_openRootTaggedBranchReference_withDensity {f : Sample → ℝ≥0∞} (hf : Measurable f) :
    ((s.openRootTaggedBranchReference t x y).withDensity f).map (Prod.fst ∘ s.splitOpenRootSurvivors t) =
      (s.taggedDeletionReference t).withDensity (s.reopenedRootWeight t x y f) := by
  apply Measure.ext_of_lintegral _
  intro g hg
  let E := s.splitOpenRootSurvivors t
  let G := g ∘ Prod.fst ∘ E
  have hErase : Measurable (Prod.fst ∘ E) := E.measurable.fst
  have hG : Measurable G := hg.comp hErase
  change (∫⁻ p, g p ∂((s.openRootTaggedBranchReference t x y).withDensity f).map (Prod.fst ∘ E)) = _
  rw [lintegral_map hg hErase]
  change (∫⁻ p, G p ∂(s.openRootTaggedBranchReference t x y).withDensity f) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hG, s.lintegral_openRootTaggedBranchReference t x y (hf.mul hG),
    lintegral_withDensity_eq_lintegral_mul _ (s.measurable_reopenedRootWeight t x y hf) hg]
  apply lintegral_congr
  intro p
  change (∫⁻ u, f (E.symm (p, u)) * g (E (E.symm (p, u))).1 ∂s.reopenedRootArmKernel t x y p) = _
  simp_rw [E.apply_symm_apply]
  exact lintegral_mul_const (g p) (hf.comp (E.symm.measurable.comp measurable_prodMk_left))

variable [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Geom" => s.openRootPhysicalFreezeGeometry t.root x r reg clearance cap visitors fill
local notation "ends" => s.openRootPhysicalFreezeEnds t.root x y
local notation "Valid" => OpenArmLocalVertexFreezeGeometry.validRecords Geom Finset.univ t.frozen ends fill
local notation "RecordDensity" => s.openRootFreezeRecordDensity t.root v x y t.frozen fill
local notation "SurvivorWeight" => openRootSurvivorWeight s t.root v x y r reg clearance cap visitors t.frozen fill
local notation "CutoffWeight" => s.openRootFreezeCutoffDensity t.root v x r cap t.frozen

/-- The exact open frozen branch density on the unweighted physical
record and survivor reference. -/
def openRootTaggedBranchWeight (p : Sample) : ℝ≥0∞ :=
  (Set.indicator Valid RecordDensity p.1 * SurvivorWeight p) * CutoffWeight p

theorem measurable_openRootTaggedBranchWeight : Measurable (s.openRootTaggedBranchWeight t x y v r reg clearance cap visitors fill) := by
  have hValid : MeasurableSet Valid := (Geom).measurableSet_recordedSectionValid Finset.univ t.frozen ends
    (s.measurable_openRootPhysicalFreezeEnds t.root x y) fill
  have hRecord := (s.measurable_openRootFreezeRecordDensity t.root v x y t.frozen fill).indicator hValid
  exact ((hRecord.comp measurable_fst).mul (measurable_openRootSurvivorWeight s t.root v x y r reg clearance cap visitors t.frozen fill)).mul
    (s.measurable_openRootFreezeCutoffDensity t.root v x r cap t.frozen)

set_option synthInstance.maxHeartbeats 150000 in
theorem openRootFreezeBranchLaw_eq_taggedBranchReference (hRange : confinementRange v ≤ r) :
    s.openRootFreezeBranchLaw t.root v x y r reg clearance cap visitors t.frozen fill =
      (s.openRootTaggedBranchReference t x y).withDensity (s.openRootTaggedBranchWeight t x y v r reg clearance cap visitors fill) := by
  have hValid : MeasurableSet Valid := (Geom).measurableSet_recordedSectionValid Finset.univ t.frozen ends
    (s.measurable_openRootPhysicalFreezeEnds t.root x y) fill
  have hRecord := (s.measurable_openRootFreezeRecordDensity t.root v x y t.frozen fill).indicator hValid
  have hS := measurable_openRootSurvivorWeight s t.root v x y r reg clearance cap visitors t.frozen fill
  have hCut := s.measurable_openRootFreezeCutoffDensity t.root v x r cap t.frozen
  let K : Kernel (s.OpenRootFreezeRecord t.root t.frozen) (RemainingArm t.frozen → s.FreezeArm) :=
    (openArmProductKernel (fun j : RemainingArm t.frozen ↦ κ j.val)).comap Prod.fst measurable_fst
  let w := Function.curry SurvivorWeight
  let μ := openRootBathReference s t.root x ⊗ₘ openArmProductKernel (fun j : FrozenArm t.frozen ↦ κ j.val)
  have hK : K.withDensity w = s.openRootFreezeSurvivorKernel t.root v x y r reg clearance cap visitors t.frozen fill := rfl
  let _ : IsSFiniteKernel (K.withDensity w) := hK.symm ▸ inferInstanceAs
    (IsSFiniteKernel (s.openRootFreezeSurvivorKernel t.root v x y r reg clearance cap visitors t.frozen fill))
  rw [s.openRootFreezeBranchLaw_eq_cutoff t.root v x y r reg clearance cap visitors t.frozen fill hRange]
  change (((μ.restrict Valid).withDensity RecordDensity) ⊗ₘ
    s.openRootFreezeSurvivorKernel t.root v x y r reg clearance cap visitors t.frozen fill).withDensity CutoffWeight = _
  rw [← withDensity_indicator hValid, ← hK]
  calc
    _ = ((s.openRootTaggedBranchReference t x y).withDensity
      (fun p : Sample ↦ Set.indicator Valid RecordDensity p.1 * SurvivorWeight p)).withDensity CutoffWeight := by
      exact congrArg (fun ν : Measure Sample ↦ ν.withDensity CutoffWeight) (Measure.withDensity_compProd_withDensity hRecord hS)
    _ = _ := (withDensity_mul _ ((hRecord.comp measurable_fst).mul hS) hCut).symm

/-- The actual reopened selected branch projects onto the same tagged
remainder reference as the closed selected branch. -/
theorem map_openRootFreezeBranchLaw_eraseSelectedRoot (hRange : confinementRange v ≤ r)
    {f : Sample → ℝ≥0∞} (hf : Measurable f) :
    (((s.openRootFreezeBranchLaw t.root v x y r reg clearance cap visitors t.frozen fill).withDensity f).map
      (fun p ↦ (⟨t, (s.splitOpenRootSurvivors t p).1⟩ : s.TaggedRootRemainder))) =
    ((s.taggedDeletionReference t).withDensity (s.reopenedRootWeight t x y
      (s.openRootTaggedBranchWeight t x y v r reg clearance cap visitors fill * f))).map
        (fun p : Bath ↦ (⟨t, p⟩ : s.TaggedRootRemainder)) := by
  let A (p : Bath) : s.TaggedRootRemainder := ⟨t, p⟩
  let E := s.splitOpenRootSurvivors t
  have hA : Measurable A := Measurable.of_le_map (iInf_le _ t)
  have hE : Measurable (Prod.fst ∘ E) := E.measurable.fst
  have hD := s.measurable_openRootTaggedBranchWeight t x y v r reg clearance cap visitors fill
  change (((s.openRootFreezeBranchLaw t.root v x y r reg clearance cap visitors t.frozen fill).withDensity f).map
    (A ∘ (Prod.fst ∘ E))) = _
  rw [s.openRootFreezeBranchLaw_eq_taggedBranchReference t x y v r reg clearance cap visitors fill hRange,
    ← withDensity_mul _ hD hf, ← Measure.map_map hA hE,
    s.map_openRootTaggedBranchReference_withDensity t x y (hD.mul hf)]

end
end BoseEinstein.OpenArmWholePeriodStitch
