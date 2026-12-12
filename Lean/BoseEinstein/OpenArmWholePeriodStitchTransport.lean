import BoseEinstein.OpenArmWholePeriodStitchCoordinates
import BoseEinstein.OpenArmFlatPieceEndpoints
import BoseEinstein.OpenArmIndependentFiniteChains

/-! # Product coordinates for the stitched whole-period canonical law -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere
open scoped ENNReal BigOperators

noncomputable section

private def stitchProdCurry (A I X : Type*) [MeasurableSpace X] :
    (A × I → X) ≃ᵐ (A → I → X) where
  toFun f a i := f (a, i)
  invFun f p := f p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (a, i)
  measurable_invFun := measurable_pi_iff.mpr fun p ↦
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

private theorem measurePreserving_stitchProdCurry {A I X : Type*} [Fintype A] [Fintype I] [MeasurableSpace X]
    (μ : A × I → Measure X) [∀ p, SigmaFinite (μ p)] :
    MeasurePreserving (stitchProdCurry A I X) (Measure.pi μ) (Measure.pi (fun a ↦ Measure.pi fun i ↦ μ (a, i))) := by
  let E := stitchProdCurry A I X
  have h : MeasurePreserving E.symm (Measure.pi (fun a ↦ Measure.pi fun i ↦ μ (a, i))) (Measure.pi μ) := by
    refine ⟨E.symm.measurable, (Measure.pi_eq (μ := μ) (fun s _ ↦ ?_)).symm⟩
    have hPre : E.symm ⁻¹' Set.univ.pi s = Set.univ.pi (fun a ↦ Set.univ.pi (fun i ↦ s (a, i))) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      exact ⟨fun h a i ↦ h (a, i), fun h p ↦ h p.1 p.2⟩
    rw [MeasurableEquiv.map_apply, hPre, Measure.pi_pi, Fintype.prod_prod_type]
    simp only [Measure.pi_pi]
  exact h.symm

private theorem measurePreserving_stitchSplitPi {A J I X : Type*} [Fintype A] [Fintype J] [Fintype I]
    [MeasurableSpace X] (E : A ⊕ J ≃ I) (μ : I → Measure X) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (splitPi E) (Measure.pi μ)
      ((Measure.pi (fun i ↦ μ (E (.inl i)))).prod (Measure.pi (fun j ↦ μ (E (.inr j))))) := by
  have h := measurePreserving_piCongrLeft (fun s : A ⊕ J ↦ μ (E s)) E.symm
  simp only [Equiv.apply_symm_apply] at h
  exact (measurePreserving_sumPiEquivProdPi (fun s : A ⊕ J ↦ μ (E s))).comp h

/-- Fixed original assignments and eligible marks for the whole-period
cut. Each elementary path has the same positive half-period duration. -/
structure OpenArmWholePeriodStitch (b : Box) (k : ℕ) where
  first : Equiv.Perm (Fin b.particles)
  second : Equiv.Perm (Fin b.particles)
  mark : Fin b.particles → Bool
  active : Finset (Fin b.particles)
  eligible : ∀ x ∈ active, MarkedSegment.Eligible (first.symm * second) (MarkedSegment.halfPieces k) mark x
  halfTime : {t : ℝ // 0 < t}

namespace OpenArmWholePeriodStitch

open MarkedSegment

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

abbrev closure := s.first.symm * s.second
abbrev Active := (↑s.active : Set (Fin b.particles))
abbrev Arm := s.Active × Bool
abbrev Exposed := wholePeriodArmJointComplement s.closure k s.Active
abbrev Exterior := wholePeriodExteriorSlots s.closure k s.Active

def lengths : List {t : ℝ // 0 < t} := List.replicate (halfPieces k - 1) s.halfTime

theorem lengths_length : s.lengths.length = halfPieces k - 1 := by simp [lengths]

theorem pieceCount : s.lengths.length + 1 = halfPieces k := by
  rw [s.lengths_length]
  unfold halfPieces
  omega

abbrev JointArray := s.Arm → OpenArmFinJoints ⟨1, b.side⟩ s.lengths.length
abbrev PieceArray := s.Arm → OpenArmFinPieces ⟨1, b.side⟩ s.lengths.length
abbrev ExteriorArray := s.Exterior → ConfigurationPath 1 b.side

/-- The original internal joint index of a numbered vertex of one arm. -/
def jointIndex : s.Arm × Fin s.lengths.length ≃ s.Active × (Bool × Fin (halfPieces k - 1)) :=
  ((Equiv.refl s.Arm).prodCongr (finCongr s.lengths_length)).trans
    (Equiv.prodAssoc s.Active Bool (Fin (halfPieces k - 1)))

private def jointArrayEquiv :
    (s.Active × (Bool × Fin (halfPieces k - 1)) → Torus b.side) ≃ᵐ s.JointArray :=
  (MeasurableEquiv.piCongrLeft (fun _ : s.Arm × Fin s.lengths.length ↦ Torus b.side) s.jointIndex.symm).trans
    ((MeasurableEquiv.piCongrRight (fun _ : s.Arm × Fin s.lengths.length ↦
      (MeasurableEquiv.funUnique (Fin 1) (Torus b.side)).symm)).trans
      (stitchProdCurry s.Arm (Fin s.lengths.length) (Configuration ⟨1, b.side⟩)))

private theorem jointArrayEquiv_apply (y : s.Active × (Bool × Fin (halfPieces k - 1)) → Torus b.side)
    (a : s.Arm) (j : Fin s.lengths.length) : s.jointArrayEquiv y a j 0 = y (s.jointIndex (a, j)) := by
  simp [jointArrayEquiv, stitchProdCurry, MeasurableEquiv.piCongrRight, MeasurableEquiv.funUnique,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

private theorem measurePreserving_jointArrayEquiv :
    MeasurePreserving s.jointArrayEquiv (Measure.pi fun _ ↦ (volume : Measure (Torus b.side)))
      (Measure.pi fun _ : s.Arm ↦ Measure.pi fun _ : Fin s.lengths.length ↦
        (volume : Measure (Configuration ⟨1, b.side⟩))) := by
  let F := (MeasurableEquiv.funUnique (Fin 1) (Torus b.side)).symm
  have hF : MeasurePreserving F (volume : Measure (Torus b.side)) (volume : Measure (Configuration ⟨1, b.side⟩)) :=
    (volume_preserving_funUnique (Fin 1) (Torus b.side)).symm _
  have hPi : MeasurePreserving (MeasurableEquiv.piCongrRight (fun _ : s.Arm × Fin s.lengths.length ↦ F))
      (Measure.pi fun _ ↦ (volume : Measure (Torus b.side)))
      (Measure.pi fun _ ↦ (volume : Measure (Configuration ⟨1, b.side⟩))) := by
    refine ⟨(MeasurableEquiv.piCongrRight _).measurable, ?_⟩
    change (Measure.pi (fun _ : s.Arm × Fin s.lengths.length ↦ (volume : Measure (Torus b.side)))).map
      (fun y p ↦ F (y p)) = _
    rw [Measure.pi_map_pi (fun _ ↦ hF.measurable.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ ↦ hF.map_eq)
  exact ((measurePreserving_stitchProdCurry (fun _ : s.Arm × Fin s.lengths.length ↦
    (volume : Measure (Configuration ⟨1, b.side⟩)))).comp hPi).comp
      (measurePreserving_piCongrLeft (fun _ : s.Arm × Fin s.lengths.length ↦
        (volume : Measure (Torus b.side))) s.jointIndex.symm)

/-- Retain the exposed endpoints separately from the independent strict
internal joint coordinates. -/
def vertexRecords : LabelledEndpoints b ≃ᵐ s.JointArray × (s.Exposed → Torus b.side) :=
  (wholePeriodVertexEquiv b s.first).trans
    ((splitPi (wholePeriodArmJointVertices s.eligible)).trans
      (s.jointArrayEquiv.prodCongr (MeasurableEquiv.refl _)))

theorem vertexRecords_joint (e : LabelledEndpoints b) (a : s.Arm) (i : Fin s.lengths.length) :
    (s.vertexRecords e).1 a i 0 =
      wholePeriodVertexPosition b s.first e (wholePeriodArmJointAddress s.closure k s.Active (s.jointIndex (a, i))) := by
  change s.jointArrayEquiv (splitPi (wholePeriodArmJointVertices s.eligible) (wholePeriodVertexEquiv b s.first e)).1 a i 0 = _
  rw [s.jointArrayEquiv_apply, splitPi_fst_apply, wholePeriodArmJointVertices_inl, wholePeriodVertexEquiv_apply]

theorem vertexRecords_exposed (e : LabelledEndpoints b) (q : s.Exposed) :
    (s.vertexRecords e).2 q = wholePeriodVertexPosition b s.first e q.val := by
  change (splitPi (wholePeriodArmJointVertices s.eligible) (wholePeriodVertexEquiv b s.first e)).2 q = _
  rw [splitPi_snd_apply, wholePeriodArmJointVertices_inr, wholePeriodVertexEquiv_apply]

theorem measurePreserving_vertexRecords [Fintype s.Exposed] :
    MeasurePreserving s.vertexRecords (EndpointVolume b)
      ((Measure.pi (fun _ : s.Arm ↦ Measure.pi fun _ : Fin s.lengths.length ↦
        (volume : Measure (Configuration ⟨1, b.side⟩)))).prod
        (Measure.pi fun _ : s.Exposed ↦ (volume : Measure (Torus b.side)))) :=
  (s.measurePreserving_jointArrayEquiv.prod (MeasurePreserving.id _)).comp
    (measurePreserving_wholePeriodArmJointVolumes b s.first s.second s.eligible)

/-- Allocate each physical edge to its numbered arm piece or its
unchanged exterior slot. -/
def edgeIndex : (s.Arm × Fin (s.lengths.length + 1)) ⊕ s.Exterior ≃ Bool × Fin b.particles :=
  (((Equiv.refl s.Arm).prodCongr (finCongr s.pieceCount)).sumCongr (Equiv.refl _)).trans
    (wholePeriodChronologicalEdges s.eligible)

@[simp] theorem edgeIndex_arm (a : s.Arm) (i : Fin (s.lengths.length + 1)) :
    s.edgeIndex (.inl (a, i)) = wholePeriodChronologicalArmSlot s.closure k s.Active a (i.cast s.pieceCount) :=
  wholePeriodChronologicalEdges_arm s.eligible a (i.cast s.pieceCount)

@[simp] theorem edgeIndex_exterior (p : s.Exterior) : s.edgeIndex (.inr p) = p.val := rfl

/-- Numbered arm paths and their exterior records in separate arrays. -/
def pathRecords : WholePeriodPathArray b ≃ᵐ s.PieceArray × s.ExteriorArray :=
  (splitPi s.edgeIndex).trans
    ((stitchProdCurry s.Arm (Fin (s.lengths.length + 1)) (ConfigurationPath 1 b.side)).prodCongr
      (MeasurableEquiv.refl _))

theorem measurePreserving_pathRecords [Fintype s.Exterior] (μ : Bool × Fin b.particles → Measure (ConfigurationPath 1 b.side))
    [∀ p, SigmaFinite (μ p)] :
    MeasurePreserving s.pathRecords (Measure.pi μ)
      ((Measure.pi (fun a : s.Arm ↦ Measure.pi (fun i : Fin (s.lengths.length + 1) ↦ μ (s.edgeIndex (.inl (a, i)))))).prod
        (Measure.pi (fun p : s.Exterior ↦ μ p.val))) :=
  ((measurePreserving_stitchProdCurry (fun p : s.Arm × Fin (s.lengths.length + 1) ↦ μ (s.edgeIndex (.inl p)))).prod
    (MeasurePreserving.id _)).comp (measurePreserving_stitchSplitPi s.edgeIndex μ)

end OpenArmWholePeriodStitch
end
end BoseEinstein
