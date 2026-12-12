import BoseEinstein.OpenArmWholePeriodCanonicalAnchorPrior

/-! The common whole-period frozen reference with the physical root removed. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory MarkedSegment OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

open private rootRemovedExteriorKernel rootRemovedFrozenKernel freezeMark_eq_rootExposed
  from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates
open private armStart armEnd armVertex armOffset from BoseEinstein.OpenArmWholePeriodStitchFibres
open private canonicalFibreVertexRename_eq_of_nonMark from BoseEinstein.OpenArmWholePeriodCanonicalAnchorPrior
open private wholePeriodPieceSlot_phaseZero_outside_of_ne_center from BoseEinstein.MarkedSegmentWholePeriodExtraction
open private mem_active_relink_iff from BoseEinstein.MarkedSegmentWholePeriodAnchorFibre
open private exteriorHeat exteriorLiftOne exteriorLiftOne_apply from BoseEinstein.OpenArmWholePeriodExteriorLifts

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (D : Finset (Fin b.particles))
variable (a : CanonicalAssignmentFibre D s.first) (c : CanonicalAssignmentFibre D s.second)
variable (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)

local notation "s'" => s.canonicalFibreStitch D a c hFree
local notation "out" => s.fibreOutgoingLegPerm D a
local notation "ρ" => s.fibreClosingRelink D a c
local notation "eV" => s.canonicalFibreExposedEquiv D a c hFree
local notation "eP" => s.canonicalFibreExteriorEquiv D a c hFree
local notation "V" => MeasurableEquiv.piCongrLeft (fun _ : (s').Exposed ↦ Torus b.side) eV
local notation "L" => MeasurableEquiv.piCongrLeft (fun _ : (s').Exterior ↦ OpenArmPinnedSample) eP

/-- Reindex the distinguished and bath marks by their original names. -/
def canonicalFibreMarkEquiv : s.Active ≃ (s').Active :=
  Equiv.subtypeEquiv out (fun i ↦ (mem_active_relink_iff out (s.fibreOutgoingLegPerm_eq_of_inactive D a hFree) i).symm)

local notation "eI" => s.canonicalFibreMarkEquiv D a c hFree

theorem canonicalFibreMarkEquiv_name (i : s.Active) : (s').RootName (eI i) = s.RootName i := by
  change a.val (a.val.symm (s.first i.val)) = s.first i.val
  exact a.val.apply_symm_apply _

theorem canonicalFibreExposedEquiv_root (root : s.Active) :
    eV (s.rootExposedVertex root) = (s').rootExposedVertex (eI root) := rfl

variable (root : s.Active)

/-- The common exposed array excludes the same original phase-zero root. -/
def canonicalFibreRootRemovedExposedEquiv : s.RootRemovedExposed root ≃ (s').RootRemovedExposed (eI root) :=
  Equiv.subtypeEquiv eV (fun i ↦ by
    rw [← s.canonicalFibreExposedEquiv_root D a c hFree root]
    exact ⟨fun h e ↦ h ((eV).injective e), fun h e ↦ h (congrArg eV e)⟩)

local notation "E₀" => s.canonicalFibreRootRemovedExposedEquiv D a c hFree root
local notation "V₀" => MeasurableEquiv.piCongrLeft (fun _ : (s').RootRemovedExposed (eI root) ↦ Torus b.side) E₀

/-- The physical retained exterior trajectories and all the other exposed
positions use the same root-deleted coordinates in a crossed fibre. -/
def canonicalFibreRootRemovedExteriorEquiv : s.RootRemovedExterior root ≃ᵐ (s').RootRemovedExterior (eI root) :=
  (V₀).prodCongr L

theorem canonicalFibreExposed_insertRoot (x : Torus b.side) (z : s.RootRemovedExposed root → Torus b.side) :
    V ((s.splitRootExposed root).symm (x, z)) = ((s').splitRootExposed (eI root)).symm (x, V₀ z) := by
  funext j
  obtain ⟨i, rfl⟩ := (eV).surjective j
  have hV (p : s.Exposed) (y : s.ExposedArray) : V y (eV p) = y p := by
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [hV]
  by_cases hi : i = s.rootExposedVertex root
  · subst i
    rw [s.canonicalFibreExposedEquiv_root D a c hFree root, s.insertRootExposed_root, (s').insertRootExposed_root]
  · let p : s.RootRemovedExposed root := ⟨i, hi⟩
    have hV₀ : V₀ z (E₀ p) = z p := by
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    have hp : (E₀ p).val = eV i := rfl
    rw [← hp, (s').insertRootExposed_other, hV₀]
    exact s.insertRootExposed_other root x z p

variable [Fintype s.Exposed] [Fintype s.Exterior]

set_option synthInstance.maxHeartbeats 200000 in
/-- The true root-removed exterior prior is preserved under crossed
canonical assignments, including the pinned lifted path heat. -/
theorem measurePreserving_canonicalFibreRootRemovedExteriorEquiv :
    MeasurePreserving (s.canonicalFibreRootRemovedExteriorEquiv D a c hFree root)
      (s.rootRemovedExteriorMeasure root) ((s').rootRemovedExteriorMeasure (eI root)) := by
  let K := rootRemovedExteriorKernel s root
  let K' := rootRemovedExteriorKernel (s') (eI root)
  let μ := s.rootRemovedExposedVolume root
  let μ' := (s').rootRemovedExposedVolume (eI root)
  have hVol : MeasurePreserving V₀ μ μ' :=
    measurePreserving_piCongrLeft (fun _ : (s').RootRemovedExposed (eI root) ↦ (volume : Measure (Torus b.side))) E₀
  have hK (z : s.RootRemovedExposed root → Torus b.side) : MeasurePreserving L (K z) (K' (V₀ z)) := by
    let old := (s.splitRootExposed root).symm (0, z)
    let new := ((s').splitRootExposed (eI root)).symm (0, V₀ z)
    let m (p : (s').Exterior) := exteriorLiftOne (s') p new
    let _ (p : (s').Exterior) : SigmaFinite (m p) := IsFiniteMeasure.toSigmaFinite _
    have hMeasure : (fun p : s.Exterior ↦ exteriorLiftOne s p old) = fun p ↦ m (eP p) := by
      funext p
      have hPins := s.canonicalFibreExteriorEndpoints_eq D a c hFree old p
      change (s').exteriorEndpoints (V old) (eP p) = _ at hPins
      rw [show V old = new from s.canonicalFibreExposed_insertRoot D a c hFree root 0 z] at hPins
      simp only [m, exteriorLiftOne_apply, exteriorHeat, hPins]
      rfl
    change MeasurePreserving L (Measure.pi fun p ↦ exteriorLiftOne s p old) (Measure.pi m)
    rw [hMeasure]
    exact measurePreserving_piCongrLeft m eP
  let T := s.canonicalFibreRootRemovedExteriorEquiv D a c hFree root
  refine ⟨T.measurable, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  let g := f ∘ T
  have hg : Measurable g := hf.comp T.measurable
  rw [lintegral_map hf T.measurable]
  change (∫⁻ p, g p ∂μ ⊗ₘ K) = ∫⁻ p, f p ∂μ' ⊗ₘ K'
  rw [Measure.lintegral_compProd hg, Measure.lintegral_compProd hf,
    ← hVol.lintegral_comp (hf.lintegral_kernel_prod_right' (κ := K'))]
  apply lintegral_congr
  intro z
  exact (hK z).lintegral_comp (hf.comp measurable_prodMk_left)

omit [Fintype s.Exposed] [Fintype s.Exterior] in
private theorem canonicalFibreAnchor_eq_recorded (j : s.Arm) (hj : s.first j.1.val ∈ D) :
    eV (if j.2 then armStart s j else armEnd s j) =
      if j.2 then armStart (s') j else armEnd (s') j := by
  have hρ : ρ j.1.val = j.1.val := by
    change out (s.fibreIncomingLegPerm D c j.1.val) = j.1.val
    rw [s.fibreIncomingLegPerm_eq_of_recorded D c _ hj, s.fibreOutgoingLegPerm_eq_of_recorded D a _ hj]
  rcases j with ⟨i, d⟩
  have hP : 0 < halfPieces k := by unfold halfPieces; omega
  cases d
  · change eV (armEnd s (i, false)) = armEnd (s') (i, false)
    apply Subtype.ext
    change s.canonicalFibreVertexRename D a (wholePeriodPieceSlot s.closure k i.val (halfPieces k + halfPieces k)) =
      wholePeriodPieceSlot (a.val.symm * c.val) k i.val (halfPieces k + halfPieces k)
    rw [← two_mul, ← s.fibreClosingRelink_mul_closure D a c]
    rw [wholePeriodPieceSlot_relinkOutgoing s.eligible ρ (s.fibreClosingRelink_eq_of_inactive D a c hFree) i (by omega) le_rfl]
    exact canonicalFibreVertexRename_eq_of_nonMark s D a hFree _
      (wholePeriodPieceSlot_phaseZero_outside_of_ne_center s.eligible (s.eligible _ i.property) le_rfl (by omega))
  · change eV (armStart s (i, true)) = armStart (s') (i, true)
    apply Subtype.ext
    change s.canonicalFibreVertexRename D a (wholePeriodPieceSlot s.closure k i.val 0) =
      wholePeriodPieceSlot (a.val.symm * c.val) k i.val 0
    rw [← s.fibreClosingRelink_mul_closure D a c]
    have hSlot : wholePeriodPieceSlot (ρ * s.closure) k i.val 0 = wholePeriodPieceSlot s.closure k i.val 0 := by
      simpa only [hρ] using wholePeriodPieceSlot_relinkIncoming s.eligible ρ (s.fibreClosingRelink_eq_of_inactive D a c hFree) i hP
    rw [hSlot]
    exact canonicalFibreVertexRename_eq_of_nonMark s D a hFree _
      (wholePeriodPieceSlot_phaseZero_outside_of_ne_center s.eligible (s.eligible _ i.property) (n := 0) (by omega) (by omega))

omit [Fintype s.Exposed] [Fintype s.Exterior] in
/-- The frozen arms of each recorded mark keep both of their true pins. -/
theorem canonicalFibreFreezePins_eq_recorded (j : s.Arm) (hj : s.first j.1.val ∈ D) (z : s.ExposedArray) :
    (s').freezePins j (V z) = s.freezePins j z := by
  have hOut : eI j.1 = j.1 := Subtype.ext (s.fibreOutgoingLegPerm_eq_of_recorded D a _ hj)
  have hMark : eV (s.rootExposedVertex j.1) = (s').rootExposedVertex j.1 := by
    rw [s.canonicalFibreExposedEquiv_root D a c hFree j.1, hOut]
  have hAnchor := s.canonicalFibreAnchor_eq_recorded D a c hFree j hj
  have hV (p : s.Exposed) : V z (eV p) = z p := by simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  erw [(s').freezePins_eq_exposed j (V z), s.freezePins_eq_exposed j z, ← hMark, ← hAnchor]
  simp only [hV]

variable (F : Finset s.Active)

/-- The physical frozen lift coordinates keep their tags, while the
positions and original exterior arrays use the transported bath. -/
def canonicalFibreRootRemovedFreezeRecordEquiv :
    s.RootRemovedFreezeRecord F root ≃ᵐ (s').RootRemovedFreezeRecord F (eI root) :=
  (s.canonicalFibreRootRemovedExteriorEquiv D a c hFree root).prodCongr
    (MeasurableEquiv.refl (FrozenArm F → s.FreezeArm))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The same exterior and frozen lifts, with the same physical root
removed, have exactly the same prior across the crossed assignments. -/
theorem measurePreserving_canonicalFibreRootRemovedFreezeRecordEquiv
    (hRecorded : ∀ i ∈ F, s.first i.val ∈ D) :
    MeasurePreserving (s.canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree root F)
      (s.rootRemovedFreezeRecordMeasure F root) ((s').rootRemovedFreezeRecordMeasure F (eI root)) := by
  let B := s.canonicalFibreRootRemovedExteriorEquiv D a c hFree root
  let K := rootRemovedFrozenKernel s F root
  let K' := rootRemovedFrozenKernel (s') F (eI root)
  let μ := s.rootRemovedExteriorMeasure root
  have hB := s.measurePreserving_canonicalFibreRootRemovedExteriorEquiv D a c hFree root
  have hK : K.comap B.symm B.symm.measurable = K' := by
    ext p : 1
    obtain ⟨z, rfl⟩ := B.surjective p
    simp only [Kernel.comap_apply, MeasurableEquiv.symm_apply_apply]
    change Measure.pi (fun j : FrozenArm F ↦ s.liftedFreezeArmKernel j.val ((s.splitRootLiftedExterior root).symm (z, 0))) =
      Measure.pi (fun j : FrozenArm F ↦ (s').liftedFreezeArmKernel j.val (((s').splitRootLiftedExterior (eI root)).symm (B z, 0)))
    congr 1
    funext j
    simp only [liftedFreezeArmKernel, freezeArmKernel, Kernel.comap_apply, projectLiftedExterior, splitRootLiftedExterior_symm_apply]
    change (openArmTaggedLiftedPinnedKernel (s.freezeArmIndex j.val) b.side s.armDuration.property)
      (s.freezePins (s.freezeArmIndex j.val) ((s.splitRootExposed root).symm (0, z.1))) =
        (openArmTaggedLiftedPinnedKernel ((s').freezeArmIndex j.val) b.side (s').armDuration.property)
          ((s').freezePins ((s').freezeArmIndex j.val) (((s').splitRootExposed (eI root)).symm (0, V₀ z.1)))
    rw [← s.canonicalFibreExposed_insertRoot D a c hFree root 0 z.1]
    have hName : s.first (s.freezeArmIndex j.val).1.val ∈ D := hRecorded j.val.1 j.property
    have hPins := s.canonicalFibreFreezePins_eq_recorded D a c hFree (s.freezeArmIndex j.val) hName
      ((s.splitRootExposed root).symm (0, z.1))
    rw [show (s').freezeArmIndex j.val = s.freezeArmIndex j.val from rfl, hPins]
    rfl
  let T := s.canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree root F
  refine ⟨T.measurable, ?_⟩
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (s.rootRemovedExteriorMeasure root))
  have : SFinite μ := instSFiniteOfSigmaFinite
  change (μ ⊗ₘ K).map (B.prodCongr (MeasurableEquiv.refl _)) = _
  rw [map_compProd_baseEquiv, hB.map_eq, hK]
  rfl

end
end BoseEinstein.OpenArmWholePeriodStitch
