import BoseEinstein.OpenArmWholePeriodCanonicalAnchorFibre

/-! The common physical exterior prior through whole-period assignment fibres. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set MarkedSegment OAI.HardSphere
open scoped Classical ENNReal

open private wholePeriodPieceSlot_phaseZero_outside_of_ne_center wholePeriodPieceSlot_mem_armRange
  from BoseEinstein.MarkedSegmentWholePeriodExtraction
open private exteriorStart exteriorEnd from BoseEinstein.OpenArmWholePeriodStitchFibres
open private exteriorHeat exteriorLiftOne exteriorLiftOne_apply from BoseEinstein.OpenArmWholePeriodExteriorLifts

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (D : Finset (Fin b.particles))
variable (a : CanonicalAssignmentFibre D s.first) (c : CanonicalAssignmentFibre D s.second)
variable (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)

local notation "s'" => s.canonicalFibreStitch D a c hFree
local notation "out" => s.fibreOutgoingLegPerm D a
local notation "ρ" => s.fibreClosingRelink D a c
local notation "E" => Set.range (wholePeriodArmJointAddress s.closure k s.Active)

include hFree in
theorem fibreOutgoingLegPerm_eq_of_inactive (i : Fin b.particles) (hi : i ∉ s.active) : out i = i := by
  apply s.fibreOutgoingLegPerm_eq_of_recorded D a i
  by_contra hn
  exact hi (by simpa only [Equiv.symm_apply_apply] using hFree (s.first i) hn)

/-- The same phase-zero mark name is read at its new leg index. Other
vertices retain their original physical labels. -/
def canonicalFibreVertexRename : Equiv.Perm (Bool × Fin b.particles) := wholePeriodPhaseZeroRename (out).symm

local notation "rename" => s.canonicalFibreVertexRename D a

include hFree in
private theorem canonicalFibreVertexRename_eq_of_nonMark (p : Bool × Fin b.particles)
    (h : p.1 = true → p.2 ∉ s.active) : rename p = p := by
  rcases p with ⟨d, i⟩
  cases d
  · rfl
  · change (true, out i) = (true, i)
    rw [s.fibreOutgoingLegPerm_eq_of_inactive D a hFree i (h rfl)]

include hFree in
private theorem canonicalFibreVertexRename_fixes_joint (p : Bool × Fin b.particles) (hp : p ∈ E) : rename p = p := by
  apply s.canonicalFibreVertexRename_eq_of_nonMark D a hFree p
  obtain ⟨⟨i, d, j⟩, rfl⟩ := hp
  have hj := j.isLt
  simp only [wholePeriodArmJointAddress]
  split <;> exact wholePeriodPieceSlot_phaseZero_outside_of_ne_center s.eligible (s.eligible _ i.property) (by omega) (by omega)

/-- The exposed array is indexed by physical bath vertices and stable
original mark names. -/
def canonicalFibreExposedEquiv : s.Exposed ≃ (s').Exposed := by
  refine Equiv.subtypeEquiv rename fun p ↦ ?_
  change p ∈ s.Exposed ↔ rename p ∈ (s').Exposed
  rw [s.canonicalFibreStitch_exposed D a c hFree]
  change p ∉ E ↔ rename p ∉ E
  constructor
  · intro hp hn
    exact hp ((rename).injective (s.canonicalFibreVertexRename_fixes_joint D a hFree (rename p) hn) ▸ hn)
  · intro hp hn
    exact hp ((s.canonicalFibreVertexRename_fixes_joint D a hFree p hn).symm ▸ hn)

local notation "eV" => s.canonicalFibreExposedEquiv D a c hFree

/-- The original elementary exterior path labels are unchanged. -/
def canonicalFibreExteriorEquiv : s.Exterior ≃ (s').Exterior :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun p ↦ by rw [s.canonicalFibreStitch_exterior D a c hFree]; rfl)

local notation "eP" => s.canonicalFibreExteriorEquiv D a c hFree

private theorem phaseZero_exterior_source_outside (q : s.Exterior) : q.val.1 = true → q.val.2 ∉ s.active := by
  rcases q with ⟨⟨d, i⟩, hi⟩
  cases d
  · intro h; contradiction
  · intro _ h
    have hCenter : halfPieces k < 2 * halfPieces k := by unfold halfPieces; omega
    exact hi (by simpa only [wholePeriodPieceSlot_center] using wholePeriodPieceSlot_mem_armRange s.closure k h hCenter)

private theorem phaseZero_exterior_target_outside (q : s.Exterior) :
    (originalWholePeriodEdge s.closure q.val).2.1 = true → (originalWholePeriodEdge s.closure q.val).2.2 ∉ s.active := by
  rcases q with ⟨⟨d, i⟩, hi⟩
  cases d
  · intro _ h
    change s.closure i ∈ s.active at h
    have hn : halfPieces k - 1 < 2 * halfPieces k := by unfold halfPieces; omega
    exact hi (by simpa only [wholePeriodPieceSlot_before_center, Equiv.symm_apply_apply] using
      wholePeriodPieceSlot_mem_armRange s.closure k h hn)
  · intro h; contradiction

private theorem canonicalFibreExteriorEnd_val (q : s.Exterior) :
    (exteriorEnd (s') (eP q)).val = (exteriorEnd s q).val := by
  rcases q with ⟨⟨d, i⟩, hi⟩
  cases d
  · change (true, (a.val.symm * c.val) i) = (true, s.closure i)
    rw [← s.fibreClosingRelink_mul_closure D a c]
    exact congrArg (Prod.mk true) (s.fibreClosingRelink_eq_of_inactive D a c hFree (s.closure i)
      (s.phaseZero_exterior_target_outside ⟨(false, i), hi⟩ rfl))
  · rfl

/-- Each physical exterior path retains both pins under the actual
assignment-fibre transport. -/
theorem canonicalFibreExteriorEndpoints_eq (z : s.ExposedArray) (q : s.Exterior) :
    (s').exteriorEndpoints (MeasurableEquiv.piCongrLeft (fun _ : (s').Exposed ↦ Torus b.side) eV z) (eP q) =
      s.exteriorEndpoints z q := by
  let V := MeasurableEquiv.piCongrLeft (fun _ : (s').Exposed ↦ Torus b.side) eV
  have hStart : eV (exteriorStart s q) = exteriorStart (s') (eP q) := by
    apply Subtype.ext
    exact s.canonicalFibreVertexRename_eq_of_nonMark D a hFree q.val (s.phaseZero_exterior_source_outside q)
  have hEnd : eV (exteriorEnd s q) = exteriorEnd (s') (eP q) := by
    apply Subtype.ext
    exact (s.canonicalFibreVertexRename_eq_of_nonMark D a hFree _ (s.phaseZero_exterior_target_outside q)).trans
      (s.canonicalFibreExteriorEnd_val D a c hFree q).symm
  have hV (p : s.Exposed) : V z (eV p) = z p := by simp [V, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  change (fun _ ↦ V z (exteriorStart (s') (eP q)), fun _ ↦ V z (exteriorEnd (s') (eP q))) = _
  simp only [← hStart, ← hEnd, hV]
  rfl

variable [Fintype s.Exposed] [Fintype s.Exterior]

/-- Reindex the outer positions and the lifted exterior trajectory array
by the common physical record. -/
def canonicalFibreLiftedExteriorEquiv : s.LiftedExterior ≃ᵐ (s').LiftedExterior :=
  (MeasurableEquiv.piCongrLeft (fun _ : (s').Exposed ↦ Torus b.side) eV).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ : (s').Exterior ↦ OpenArmPinnedSample) eP)

set_option synthInstance.maxHeartbeats 200000 in
/-- The exterior prior with its physical heat and lifts is transported
exactly across a canonical assignment fibre. -/
theorem measurePreserving_canonicalFibreLiftedExteriorEquiv :
    MeasurePreserving (s.canonicalFibreLiftedExteriorEquiv D a c hFree) s.liftedExteriorMeasure (s').liftedExteriorMeasure := by
  let V := MeasurableEquiv.piCongrLeft (fun _ : (s').Exposed ↦ Torus b.side) eV
  let L := MeasurableEquiv.piCongrLeft (fun _ : (s').Exterior ↦ OpenArmPinnedSample) eP
  let K := s.exteriorLiftKernel
  let K' := (s').exteriorLiftKernel
  have hVol : MeasurePreserving V s.exposedVolume (s').exposedVolume := by
    exact measurePreserving_piCongrLeft (fun _ : (s').Exposed ↦ (volume : Measure (Torus b.side))) eV
  have hLift (z : s.ExposedArray) : MeasurePreserving L (K z) (K' (V z)) := by
    let m (p : (s').Exterior) := exteriorLiftOne (s') p (V z)
    let _ (p : (s').Exterior) : SigmaFinite (m p) := IsFiniteMeasure.toSigmaFinite _
    have hMeasure : (fun p : s.Exterior ↦ exteriorLiftOne s p z) = fun p ↦ m (eP p) := by
      funext p
      have hPins : (s').exteriorEndpoints (V z) (eP p) = s.exteriorEndpoints z p :=
        s.canonicalFibreExteriorEndpoints_eq D a c hFree z p
      simp only [m, exteriorLiftOne_apply, exteriorHeat]
      rw [hPins]
      rfl
    change MeasurePreserving L (Measure.pi fun p ↦ exteriorLiftOne s p z) (Measure.pi m)
    rw [hMeasure]
    exact measurePreserving_piCongrLeft m eP
  let T := s.canonicalFibreLiftedExteriorEquiv D a c hFree
  refine ⟨T.measurable, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  let g := f ∘ T
  have hg : Measurable g := hf.comp T.measurable
  rw [lintegral_map hf T.measurable]
  change (∫⁻ p, g p ∂s.exposedVolume ⊗ₘ K) = ∫⁻ p, f p ∂(s').exposedVolume ⊗ₘ K'
  rw [Measure.lintegral_compProd hg, Measure.lintegral_compProd hf,
    ← hVol.lintegral_comp (hf.lintegral_kernel_prod_right' (κ := K'))]
  apply lintegral_congr
  intro z
  exact (hLift z).lintegral_comp (hf.comp measurable_prodMk_left)

end
end BoseEinstein.OpenArmWholePeriodStitch
