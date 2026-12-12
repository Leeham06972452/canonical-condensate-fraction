import BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates

/-! # Exact integration over the erased whole-period root -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

open private rootSurvivorIndex from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates
open private measurable_survivorWeight from BoseEinstein.OpenArmWholePeriodCutoffLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exposed] [Fintype s.Exterior]

local notation "Record" => s.PhysicalFreezeBranchRecord t.frozen
local notation "Sample" => s.PhysicalFreezeBranchSample t.frozen
local notation "BathRecord" => s.RootRemovedFreezeRecord t.frozen t.root
local notation "BathArms" => s.RootRemovedSurvivor t.frozen t.root → s.FreezeArm
local notation "Bath" => s.RootRemovedFreezeSample t.frozen t.root
local notation "RootArms" => Fin 2 → s.FreezeArm
local notation "Position" => Torus b.side
local notation "splitRecord" => s.splitRootFreezeRecord t.frozen t.root
local notation "splitSample" => s.splitRootFreezeSample t.frozen t.root t.root_unfrozen

private def freezeRecordReference : Measure Record :=
  s.liftedExteriorMeasure ⊗ₘ openArmProductKernel (fun j : FrozenArm t.frozen ↦ s.liftedFreezeArmKernel j.val)

private instance : IsFiniteMeasure (s.freezeRecordReference t) := by
  unfold freezeRecordReference
  infer_instance

private def survivorReferenceKernel : Kernel Record (RemainingArm t.frozen → s.FreezeArm) :=
  (openArmProductKernel (fun j : RemainingArm t.frozen ↦ s.liftedFreezeArmKernel j.val)).comap
    Prod.fst measurable_fst

private instance : IsMarkovKernel (s.survivorReferenceKernel t) := by
  unfold survivorReferenceKernel
  infer_instance

/-- The unweighted physical reference at the fixed freeze and selection tag. -/
def freezeBranchReference : Measure Sample :=
  s.freezeRecordReference t ⊗ₘ s.survivorReferenceKernel t

private def bathSurvivorKernel : Kernel BathRecord BathArms :=
  (openArmProductKernel (fun j : s.RootRemovedSurvivor t.frozen t.root ↦ s.liftedFreezeArmKernel j.val.val)).comap
    (fun p ↦ ((splitRecord).symm (p, 0)).1)
    (measurable_fst.comp ((splitRecord).symm.measurable.comp (measurable_id.prodMk measurable_const)))

private instance : IsMarkovKernel (s.bathSurvivorKernel t) := by
  unfold bathSurvivorKernel
  infer_instance

/-- The retained survivor lifts use only the bath pins. -/
def taggedDeletionReference : Measure Bath :=
  s.rootRemovedFreezeRecordMeasure t.frozen t.root ⊗ₘ s.bathSurvivorKernel t

instance : IsFiniteMeasure (s.taggedDeletionReference t) := by
  unfold taggedDeletionReference
  infer_instance

/-- The two lifted root paths pinned at the reinserted closed position. -/
def deletedRootArmKernel : Kernel (BathRecord × Position) RootArms :=
  (openArmProductKernel (fun d : Fin 2 ↦ s.liftedFreezeArmKernel (t.root, d))).comap
    (fun p ↦ ((splitRecord).symm p).1) (measurable_fst.comp (splitRecord).symm.measurable)

instance : IsMarkovKernel (s.deletedRootArmKernel t) := by
  unfold deletedRootArmKernel
  infer_instance

omit [Fintype s.Exposed] [Fintype s.Exterior] in
private theorem bathSurvivorKernel_spec (p : BathRecord) (x : Position) :
    s.bathSurvivorKernel t p =
      Measure.pi (fun j : s.RootRemovedSurvivor t.frozen t.root ↦ s.liftedFreezeArmKernel j.val.val
        ((splitRecord).symm (p, x)).1) := by
  change Measure.pi (fun j : s.RootRemovedSurvivor t.frozen t.root ↦ s.liftedFreezeArmKernel j.val.val
    ((splitRecord).symm (p, 0)).1) = _
  apply congrArg Measure.pi
  funext j
  exact s.liftedFreezeArmKernel_insertRootExposed t.root 0 x p.1.1 p.1.2 j.val.val j.property

omit [Fintype s.Exposed] [Fintype s.Exterior] in
private theorem measurePreserving_splitRootSurvivorReference (p : BathRecord) (x : Position) :
    MeasurePreserving (s.splitRootSurvivors t.frozen t.root t.root_unfrozen)
      (s.survivorReferenceKernel t ((splitRecord).symm (p, x)))
      ((s.bathSurvivorKernel t p).prod (s.deletedRootArmKernel t (p, x))) := by
  let z := (splitRecord).symm (p, x)
  let κ (j : RemainingArm t.frozen) := s.liftedFreezeArmKernel j.val z.1
  let J := s.RootRemovedSurvivor t.frozen t.root
  let R := {j : RemainingArm t.frozen // ¬j.val.1 ≠ t.root}
  let equiv := (rootSurvivorIndex s t.frozen t.root t.root_unfrozen).symm
  have (j : RemainingArm t.frozen) : IsProbabilityMeasure (κ j) := inferInstanceAs
    (IsProbabilityMeasure (s.liftedFreezeArmKernel j.val z.1))
  have (d : Fin 2) : SigmaFinite (κ (equiv.symm d).val) := IsFiniteMeasure.toSigmaFinite _
  have h₁ := measurePreserving_piEquivPiSubtypeProd κ (fun j ↦ j.val.1 ≠ t.root)
  have h₂ : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ s.FreezeArm) equiv)
      (Measure.pi (fun j : R ↦ κ j.val))
      (s.deletedRootArmKernel t (p, x)) := by
    rw [deletedRootArmKernel, Kernel.comap_apply]
    change MeasurePreserving _ _ (Measure.pi (fun d : Fin 2 ↦ s.liftedFreezeArmKernel (t.root, d) z.1))
    have hInv (d : Fin 2) : (equiv.symm d).val.val = (t.root, d) := rfl
    simpa only [Equiv.symm_apply_apply, κ, hInv] using
      measurePreserving_piCongrLeft (fun d : Fin 2 ↦ κ (equiv.symm d).val) equiv
  rw [s.bathSurvivorKernel_spec t p x]
  exact ((MeasurePreserving.id (Measure.pi (fun j : J ↦ κ j.val))).prod h₂).comp h₁

omit [Fintype s.Exposed] [Fintype s.Exterior] in
set_option synthInstance.maxHeartbeats 100000 in
private theorem measurable_innerRootIntegral {f : Sample → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p : Bath × Position ↦
      ∫⁻ u, f ((splitSample).symm (p.1, (p.2, u))) ∂s.deletedRootArmKernel t (p.1.1, p.2)) := by
  have hParam : Measurable (fun p : Bath × Position ↦ (p.1.1, p.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  let K : Kernel (Bath × Position) RootArms := (s.deletedRootArmKernel t).comap
    (fun p : Bath × Position ↦ (p.1.1, p.2)) hParam
  have hW : Measurable (fun q : (Bath × Position) × RootArms ↦
      f ((splitSample).symm (q.1.1, (q.1.2, q.2)))) :=
    hf.comp ((splitSample).symm.measurable.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  exact hW.lintegral_kernel_prod_right' (κ := K)

set_option synthInstance.maxHeartbeats 100000 in
/-- Fubini over the closed root coordinate and its two actual lifted arms,
against the retained exterior and other surviving arm reference. -/
theorem lintegral_freezeBranchReference_deleteRoot {f : Sample → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂s.freezeBranchReference t) =
      ∫⁻ p, ∫⁻ x, ∫⁻ u, f ((splitSample).symm (p, (x, u)))
        ∂s.deletedRootArmKernel t (p.1, x) ∂(volume : Measure Position) ∂s.taggedDeletionReference t := by
  let μ := (volume : Measure Position)
  let ν := s.freezeRecordReference t
  let η := s.rootRemovedFreezeRecordMeasure t.frozen t.root
  let obs (z : Record) := ∫⁻ u, f (z, u) ∂s.survivorReferenceKernel t z
  have hObs : Measurable obs := hf.lintegral_kernel_prod_right'
  let I (p : Bath × Position) := ∫⁻ u, f ((splitSample).symm (p.1, (p.2, u)))
    ∂s.deletedRootArmKernel t (p.1.1, p.2)
  have hI : Measurable I := s.measurable_innerRootIntegral t hf
  have hPres : MeasurePreserving splitRecord ν (η.prod μ) :=
    s.measurePreserving_splitRootFreezeRecord t.frozen t.root t.root_unfrozen
  rw [freezeBranchReference, Measure.lintegral_compProd hf]
  change (∫⁻ z, obs z ∂ν) = ∫⁻ p, ∫⁻ x, I (p, x) ∂μ ∂s.taggedDeletionReference t
  have hObs' : Measurable (fun a : BathRecord × Position ↦ obs ((splitRecord).symm a)) :=
    hObs.comp (splitRecord).symm.measurable
  rw [← (hPres.symm splitRecord).lintegral_comp hObs,
    lintegral_prod _ hObs'.aemeasurable,
    taggedDeletionReference, Measure.lintegral_compProd hI.lintegral_prod_right']
  apply lintegral_congr
  intro p
  let A := s.bathSurvivorKernel t p
  let G (a : Position × BathArms) := I ((p, a.2), a.1)
  have hG : Measurable G := hI.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  calc
    _ = ∫⁻ x, ∫⁻ a, G (x, a) ∂A ∂μ := by
      apply lintegral_congr
      intro x
      let z := (splitRecord).symm (p, x)
      let e := s.splitRootSurvivors t.frozen t.root t.root_unfrozen
      let g (a : BathArms × RootArms) := f ((splitSample).symm ((p, a.1), (x, a.2)))
      have hg : Measurable g := hf.comp ((splitSample).symm.measurable.comp
        ((measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)))
      have hE := s.measurePreserving_splitRootSurvivorReference t p x
      calc
        obs z = ∫⁻ a, g (e a) ∂s.survivorReferenceKernel t z := by
          apply lintegral_congr
          intro a
          change f (z, a) = f (z, e.symm (e a))
          rw [MeasurableEquiv.symm_apply_apply]
        _ = ∫⁻ a, g a ∂A.prod (s.deletedRootArmKernel t (p, x)) := hE.lintegral_comp hg
        _ = _ := lintegral_prod _ hg.aemeasurable
    _ = ∫⁻ a, ∫⁻ x, G (x, a) ∂μ ∂A :=
      (lintegral_prod _ hG.aemeasurable).symm.trans (lintegral_prod_symm' _ hG)
    _ = _ := rfl

/-- The density after integrating the root position over a physical region
and both attached arm samples over their original pinned kernels. -/
def deletedRootWeight (Q : Set Position) (f : Sample → ℝ≥0∞) (p : Bath) : ℝ≥0∞ :=
  ∫⁻ x in Q, ∫⁻ u, f ((splitSample).symm (p, (x, u))) ∂s.deletedRootArmKernel t (p.1, x)

omit [Fintype s.Exposed] [Fintype s.Exterior] in
theorem measurable_deletedRootWeight (Q : Set Position) {f : Sample → ℝ≥0∞} (hf : Measurable f) :
    Measurable (s.deletedRootWeight t Q f) :=
  (s.measurable_innerRootIntegral t hf).lintegral_prod_right'

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Deleting an actual root whose position lies in a specified region
retains the other coordinates with the exact integrated density. -/
theorem map_restrict_freezeBranchReference_withDensity_deleteRoot (Q : Set Position) (hQ : MeasurableSet Q)
    {f : Sample → ℝ≥0∞} (hf : Measurable f) :
    (((s.freezeBranchReference t).withDensity f).restrict
      {p | p.1.1.1 (s.rootExposedVertex t.root) ∈ Q}).map (Prod.fst ∘ splitSample) =
      (s.taggedDeletionReference t).withDensity (s.deletedRootWeight t Q f) := by
  let E := splitSample
  let C : Set Sample := {p | p.1.1.1 (s.rootExposedVertex t.root) ∈ Q}
  have hC : MeasurableSet C := ((measurable_pi_apply (s.rootExposedVertex t.root)).comp measurable_fst.fst.fst) hQ
  let F := C.indicator f
  have hF : Measurable F := hf.indicator hC
  have hWeight := s.measurable_deletedRootWeight t Q hf
  change (((s.freezeBranchReference t).withDensity f).restrict C).map (Prod.fst ∘ E) = _
  rw [restrict_withDensity hC, ← withDensity_indicator hC]
  apply Measure.ext_of_lintegral _
  intro g hg
  let G (p : Sample) := g (E p).1
  have hG : Measurable G := hg.comp E.measurable.fst
  have hErase : Measurable (Prod.fst ∘ E) := E.measurable.fst
  rw [lintegral_map hg hErase]
  change (∫⁻ p, G p ∂(s.freezeBranchReference t).withDensity F) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hF hG]
  have hFubini := s.lintegral_freezeBranchReference_deleteRoot t (hF.mul hG)
  rw [hFubini, lintegral_withDensity_eq_lintegral_mul _ hWeight hg]
  apply lintegral_congr
  intro p
  let L (q : Bath × Position) := ∫⁻ u, f (E.symm (q.1, (q.2, u))) ∂s.deletedRootArmKernel t (q.1.1, q.2)
  have hL : Measurable L := s.measurable_innerRootIntegral t hf
  let param (x : Position) : Bath × Position := (p, x)
  have hParam : Measurable param := measurable_const.prodMk measurable_id
  let J := L ∘ param
  have hJ : Measurable J := hL.comp hParam
  change (∫⁻ x, ∫⁻ u, F (E.symm (p, (x, u))) * G (E.symm (p, (x, u)))
    ∂s.deletedRootArmKernel t (p.1, x)) = (∫⁻ x in Q, J x) * g p
  calc
    _ = ∫⁻ x, Q.indicator (fun x ↦ J x * g p) x := by
      apply lintegral_congr
      intro x
      have hPos (u : RootArms) : (E.symm (p, (x, u))).1.1.1 (s.rootExposedVertex t.root) = x :=
        congrArg (fun q : Bath × (Position × RootArms) ↦ q.2.1) (E.apply_symm_apply (p, (x, u)))
      have hRead (u : RootArms) : G (E.symm (p, (x, u))) = g p :=
        congrArg (fun q : Bath × (Position × RootArms) ↦ g q.1) (E.apply_symm_apply (p, (x, u)))
      simp only [hRead]
      by_cases hx : x ∈ Q
      · rw [indicator_of_mem hx]
        have hSection : Measurable (fun u : RootArms ↦ f (E.symm (p, (x, u)))) :=
          hf.comp (E.symm.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        refine (lintegral_congr fun u ↦ ?_).trans (lintegral_mul_const (g p) hSection)
        have hMem : E.symm (p, (x, u)) ∈ C := by
          change _ ∈ Q
          rwa [hPos]
        exact congrArg (fun a : ℝ≥0∞ ↦ a * g p) (indicator_of_mem hMem f)
      · rw [indicator_of_notMem hx]
        have hZero (u : RootArms) : F (E.symm (p, (x, u))) = 0 :=
          indicator_of_notMem (show E.symm (p, (x, u)) ∉ C by change _ ∉ Q; rwa [hPos]) _
        simp only [hZero, zero_mul, lintegral_zero]
    _ = ∫⁻ x in Q, J x * g p := lintegral_indicator hQ (fun x ↦ J x * g p)
    _ = _ := lintegral_mul_const (g p) hJ

section Cutoff

variable [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "geom" => s.physicalFreezeGeometry r reg clearance cap visitors fill
local notation "valid" => OpenArmLocalVertexFreezeGeometry.validRecords
  geom Finset.univ t.frozen s.physicalFreezeEnds fill
local notation "allowed" => OpenArmLocalVertexFreezeGeometry.allowedArms geom Finset.univ t.frozen s.physicalFreezeEnds fill

/-- The exact cutoff branch density over the unweighted reference,
including the original record and individual arm tests. -/
def freezeBranchCutoffWeight (p : Sample) : ℝ≥0∞ :=
  (valid).indicator (s.physicalFreezeRecordDensity t.frozen v fill) p.1 *
    (univ.pi (allowed p.1)).indicator
      (fun a ↦ ∏ j, s.physicalFreezeUnaryDensity t.frozen v j (p.1, a j)) p.2 *
    s.physicalFreezeCutoffDensity t.frozen v r cap p

theorem measurable_freezeBranchCutoffWeight :
    Measurable (s.freezeBranchCutoffWeight t v r reg clearance cap visitors fill) := by
  have hValid : MeasurableSet valid := (geom).measurableSet_recordedSectionValid
    Finset.univ t.frozen s.physicalFreezeEnds s.measurable_physicalFreezeEnds fill
  have hR := (s.measurable_physicalFreezeRecordDensity t.frozen v fill).indicator hValid
  have hS := measurable_survivorWeight s t.frozen v r reg clearance cap visitors fill
  exact ((hR.comp measurable_fst).mul hS).mul (s.measurable_physicalFreezeCutoffDensity t.frozen v r cap)

set_option synthInstance.maxHeartbeats 100000 in
/-- The lifted closed freeze branch uses the same cutoff density as the
measure-level cutoff construction. -/
theorem physicalFreezeBranchLaw_eq_withDensity_cutoffReference (hRange : confinementRange v ≤ r) :
    s.physicalFreezeBranchLaw v r reg clearance cap visitors t.frozen fill =
      (s.freezeBranchReference t).withDensity (s.freezeBranchCutoffWeight t v r reg clearance cap visitors fill) := by
  have hValid : MeasurableSet valid := (geom).measurableSet_recordedSectionValid
    Finset.univ t.frozen s.physicalFreezeEnds s.measurable_physicalFreezeEnds fill
  have hR := (s.measurable_physicalFreezeRecordDensity t.frozen v fill).indicator hValid
  have hS := measurable_survivorWeight s t.frozen v r reg clearance cap visitors fill
  let κ := s.survivorReferenceKernel t
  let w (z : Record) (u : RemainingArm t.frozen → s.FreezeArm) :=
    (univ.pi (allowed z)).indicator (fun a ↦ ∏ j, s.physicalFreezeUnaryDensity t.frozen v j (z, a j)) u
  have hκ : κ.withDensity w = s.physicalFreezeSurvivorKernel t.frozen v r reg clearance cap visitors fill := rfl
  let _ : IsSFiniteKernel (κ.withDensity w) := hκ.symm ▸
    (inferInstanceAs (IsSFiniteKernel (s.physicalFreezeSurvivorKernel t.frozen v r reg clearance cap visitors fill)))
  rw [s.physicalFreezeBranchLaw_eq_cutoff t.frozen v r reg clearance cap visitors fill hRange]
  change ((((s.freezeRecordReference t).restrict valid).withDensity
      (s.physicalFreezeRecordDensity t.frozen v fill)) ⊗ₘ
    (s.physicalFreezeSurvivorKernel t.frozen v r reg clearance cap visitors fill)).withDensity _ = _
  rw [← withDensity_indicator hValid, ← hκ]
  have hD := s.measurable_physicalFreezeCutoffDensity t.frozen v r cap
  calc
    _ = ((s.freezeBranchReference t).withDensity
        (fun p : Sample ↦ (valid).indicator (s.physicalFreezeRecordDensity t.frozen v fill) p.1 * w p.1 p.2)
      ).withDensity (s.physicalFreezeCutoffDensity t.frozen v r cap) := by
      exact congrArg (fun μ : Measure Sample ↦ μ.withDensity _) (Measure.withDensity_compProd_withDensity hR hS)
    _ = _ := (withDensity_mul _ ((hR.comp measurable_fst).mul hS) hD).symm

set_option synthInstance.maxHeartbeats 100000 in
/-- Exact tagged deletion of a closed cutoff branch. The measurable
multiplier can restrict or weight a fixed selection before erasing the root. -/
theorem map_restrict_physicalFreezeBranchLaw_eraseFreeRoot (hRange : confinementRange v ≤ r)
    (Q : Set Position) (hQ : MeasurableSet Q) {W : Sample → ℝ≥0∞} (hW : Measurable W) :
    ((((s.physicalFreezeBranchLaw v r reg clearance cap visitors t.frozen fill).withDensity W).restrict
      {p | p.1.1.1 (s.rootExposedVertex t.root) ∈ Q}).map (s.eraseFreeRoot t)) =
    ((s.taggedDeletionReference t).withDensity (s.deletedRootWeight t Q
      (s.freezeBranchCutoffWeight t v r reg clearance cap visitors fill * W))).map
      (fun p : Bath ↦ (⟨t, p⟩ : s.TaggedRootRemainder)) := by
  let attach (p : Bath) : s.TaggedRootRemainder := ⟨t, p⟩
  have hT : Measurable attach := Measurable.of_le_map (iInf_le _ t)
  have hE : Measurable (Prod.fst ∘ splitSample) := (splitSample).measurable.fst
  have hD := s.measurable_freezeBranchCutoffWeight t v r reg clearance cap visitors fill
  rw [s.physicalFreezeBranchLaw_eq_withDensity_cutoffReference t v r reg clearance cap visitors fill hRange,
    ← withDensity_mul _ hD hW,
    show s.eraseFreeRoot t = attach ∘ (Prod.fst ∘ splitSample) from rfl,
    ← Measure.map_map hT hE, s.map_restrict_freezeBranchReference_withDensity_deleteRoot t Q hQ (hD.mul hW)]

end Cutoff

end
end BoseEinstein.OpenArmWholePeriodStitch
