import BoseEinstein.WarmTransportCrossedOrbitPrior

/-! Every physical leg path is unchanged by counting new names at one warm crossing. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory MarkedSegment Set OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private physicalLift from BoseEinstein.OpenArmWholePeriodPhysicalFreezeGeometry
open private freezePieceOwner readFreezePiece from BoseEinstein.OpenArmWholePeriodFreezeSlices
open private dropExteriorLifts from BoseEinstein.OpenArmWholePeriodPhysicalFreezeLaw
open private warmTransportCrossedOrbitFreezePins from BoseEinstein.WarmTransportCrossedOrbitPrior

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ}
  (p : WholePeriodCanonicalRawBranch b T k) (a a' : p.Left) (c c' : p.Right)

local notation "s" => p.crossedStitch a c
local notation "s'" => p.crossedStitch a' c'
local notation "eV[" h "]" => p.warmTransportCrossedOrbitExposedEquiv a a' c c' h
local notation "eL[" h "]" => p.warmTransportCrossedOrbitExteriorEquiv a a' c c' h
local notation "E[" h "]" => p.warmTransportCrossedOrbitLiftedEquiv a a' c c' h
local notation "Z[" h "," F "]" => p.warmTransportCrossedOrbitFreezeEquiv a a' c c' h F

/-- Every physical path coordinate has the same elementary leg address
throughout the fixed crossing. -/
def warmTransportCrossedOrbitPieceEquiv (h : (s).closure = (s').closure) :
    (s).PhysicalFreezePiece ≃ (s').PhysicalFreezePiece :=
  (Equiv.refl ((s).Arm × Fin ((s).lengths.length + 1))).sumCongr eL[h]

local notation "piece[" h "]" => p.warmTransportCrossedOrbitPieceEquiv a a' c c' h

theorem warmTransportCrossedOrbit_edgeIndex (h : (s).closure = (s').closure)
    (j : (s).PhysicalFreezePiece) :
    (s').edgeIndex (piece[h] j) = (s).edgeIndex j := by
  rcases j with ⟨j, i⟩ | q
  · change (s').edgeIndex (.inl (j, i)) = (s).edgeIndex (.inl (j, i))
    erw [(s').edgeIndex_arm j i, (s).edgeIndex_arm j i]
    unfold wholePeriodChronologicalArmSlot
    rw [h]
    rfl
  · rfl

theorem warmTransportCrossedOrbit_edgeIndex_symm (h : (s).closure = (s').closure)
    (j : Bool × Fin b.particles) :
    piece[h] ((s).edgeIndex.symm j) = (s').edgeIndex.symm j := by
  apply (s').edgeIndex.injective
  rw [p.warmTransportCrossedOrbit_edgeIndex a a' c c' h,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem warmTransportCrossedOrbit_exteriorLift (h : (s).closure = (s').closure)
    (z : (s).LiftedExterior) (j : (s).Exterior) :
    (E[h] z).2 (eL[h] j) = z.2 j := by
  change (MeasurableEquiv.piCongrLeft (fun _ : (s').Exterior ↦ OpenArmPinnedSample) eL[h]) z.2 (eL[h] j) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _

theorem warmTransportCrossedOrbit_exposed (h : (s).closure = (s').closure)
    (z : (s).LiftedExterior) (j : (s).Exposed) :
    (E[h] z).1 (eV[h] j) = z.1 j := by
  change (MeasurableEquiv.piCongrLeft (fun _ : (s').Exposed ↦ Torus b.side) eV[h]) z.1 (eV[h] j) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _

theorem warmTransportCrossedOrbit_physFreezePath (h : (s).closure = (s').closure)
    (z : (s).LiftedExterior) (d : (s).PhysicalFreezeRecords) (j : (s).PhysicalFreezePiece) :
    (s').physicalFreezePath (E[h] z, d) (piece[h] j) = (s).physicalFreezePath (z, d) j := by
  rcases j with ⟨j, i⟩ | q
  · rfl
  · change physicalLift (s).halfTime.val ((E[h] z).2 (eL[h] q)) = physicalLift (s).halfTime.val (z.2 q)
    exact congrArg (physicalLift (s).halfTime.val) (p.warmTransportCrossedOrbit_exteriorLift a a' c c' h z q)

set_option maxHeartbeats 1150000 in
/-- Every physical half-leg has the same owner and the same path when
the frozen record and the trial arm are read in their physical slots. -/
theorem warmTransportCrossedOrbit_halfPieces (h : (s).closure = (s').closure)
    (F : Finset (p.stitch).Active) (phase : Bool) (i : Fin b.particles)
    (z : (s).PhysicalFreezeBranchRecord F) (trial : Unit ⊕ (s).FreezeArm) :
    ((s').physicalFreezeHalfPieces F phase).owner i () =
      ((s).physicalFreezeHalfPieces F phase).owner i () ∧
    ((s').physicalFreezeHalfPieces F phase).read i () (dropExteriorLifts (s') F (Z[h,F] z), trial) =
      ((s).physicalFreezeHalfPieces F phase).read i () (dropExteriorLifts (s) F z, trial) := by
  let j := (s).edgeIndex.symm (phase, i)
  have he := p.warmTransportCrossedOrbit_edgeIndex_symm a a' c c' h (phase, i)
  change piece[h] j = (s').edgeIndex.symm (phase, i) at he
  change freezePieceOwner (s') F ((s').edgeIndex.symm (phase, i)) = freezePieceOwner s F j ∧
    readFreezePiece (s') F ((s').edgeIndex.symm (phase, i)) (dropExteriorLifts (s') F (Z[h,F] z), trial) =
    readFreezePiece s F j (dropExteriorLifts s F z, trial)
  rw [← he]
  rcases j with ⟨j, l⟩ | q
  · exact ⟨rfl, rfl⟩
  · refine ⟨rfl, ?_⟩
    change openArmPinnedSamplePath b.side (s).halfTime.val ((E[h] z.1).2 (eL[h] q)) =
      openArmPinnedSamplePath b.side (s).halfTime.val (z.1.2 q)
    exact congrArg (openArmPinnedSamplePath b.side (s).halfTime.val)
      (p.warmTransportCrossedOrbit_exteriorLift a a' c c' h z.1 q)

set_option maxHeartbeats 1400000 in
/-- Each interaction factor agrees on the same physical paths: frozen,
one surviving arm, and two surviving arms. -/
theorem warmTransportCrossedOrbit_freezeHalfFactor (h : (s).closure = (s').closure)
    (F : Finset (p.stitch).Active) (phase : Bool) (v : Interaction)
    (j : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F)))
    (z : (s).PhysicalFreezeBranchRecord F) (y : RemainingArm F → (s).FreezeArm) :
    (s').freezeHalfFactor F phase v j (dropExteriorLifts (s') F (Z[h,F] z)) y =
      (s).freezeHalfFactor F phase v j (dropExteriorLifts (s) F z) y := by
  let H := (s).physicalFreezeHalfPieces F phase
  let H' := (s').physicalFreezeHalfPieces F phase
  let q := dropExteriorLifts (s) F z
  let q' := dropExteriorLifts (s') F (Z[h,F] z)
  have hOwner (i : Fin b.particles) (u : Unit) : H'.owner i u = H.owner i u := by
    cases u
    exact (p.warmTransportCrossedOrbit_halfPieces a a' c c' h F phase i z (.inl ())).1
  have hPath (i : Fin b.particles) (u : Unit) : H'.path i u q' y = H.path i u q y := by
    cases u
    unfold PhysicalPieces.path
    rw [hOwner]
    exact (p.warmTransportCrossedOrbit_halfPieces a a' c c' h F phase i z _).2
  change H'.factor subperiodArmInterval v (s).halfTime.val j q' y =
    H.factor subperiodArmInterval v (s).halfTime.val j q y
  unfold PhysicalPieces.factor
  apply Finset.prod_congr rfl
  intro e _
  simp only [PhysicalPieces.comparisonOwner, PhysicalPieces.comparison, hOwner, hPath]
  have hIte {P : Prop} (d d' : Decidable P) (x y : ℝ≥0∞) :
      @ite _ P d x y = @ite _ P d' x y :=
    congrArg (fun d₀ ↦ @ite _ P d₀ x y) (Subsingleton.elim d d')
  exact hIte _ _ _ _

/-- In particular the unary interaction density of an actual lifted arm
is exactly the same throughout the fixed crossing. -/
theorem warmTransportCrossedOrbit_physicalFreezeUnaryDensity (h : (s).closure = (s').closure)
    (F : Finset (p.stitch).Active) (v : Interaction) (j : RemainingArm F)
    (z : (s).PhysicalFreezeBranchRecord F) (u : (s).FreezeArm) :
    (s').physicalFreezeUnaryDensity F v j (Z[h,F] z, u) = (s).physicalFreezeUnaryDensity F v j (z, u) :=
  congrArg₂ (· * ·)
    (p.warmTransportCrossedOrbit_freezeHalfFactor a a' c c' h F true v (.inr (.inl j)) z (fun _ ↦ u))
    (p.warmTransportCrossedOrbit_freezeHalfFactor a a' c c' h F false v (.inr (.inl j)) z (fun _ ↦ u))

/-- Both outer pins of every chronological arm agree in physical coordinates. -/
theorem warmTransportCrossedOrbit_armEndpoints (h : (s).closure = (s').closure)
    (z : (s).LiftedExterior) (j : (s).Arm) :
    (s').armEndpoints (E[h] z).1 j = (s).armEndpoints z.1 j := by
  have hp := warmTransportCrossedOrbitFreezePins p a a' c c' h z.1 j
  change (s').freezePins j (E[h] z).1 = (s).freezePins j z.1 at hp
  rcases j with ⟨i, d⟩
  cases d
  · exact Prod.swap_injective hp
  · exact hp

set_option maxHeartbeats 1300000 in
theorem warmTransportCrossedOrbit_physicalFreezeRecordDensity (h : (s).closure = (s').closure)
    (F : Finset (p.stitch).Active) (v : Interaction) (z : (s).PhysicalFreezeBranchRecord F)
    (fill : (s).FreezeArm) :
    (s').physicalFreezeRecordDensity F v fill (Z[h,F] z) = (s).physicalFreezeRecordDensity F v fill z := by
  have hHeat : (s').armHeat (E[h] z.1).1 = (s).armHeat z.1.1 := by
    unfold OpenArmWholePeriodStitch.armHeat
    apply Finset.prod_congr rfl
    intro j _
    exact congrArg (bridgeEndpointKernel ⟨1, b.side⟩ (s).armDuration.val (fun _ ↦ 1))
      (p.warmTransportCrossedOrbit_armEndpoints a a' c c' h z.1 j)
  exact congrArg₂ (· * ·) hHeat (congrArg₂ (· * ·)
    (p.warmTransportCrossedOrbit_freezeHalfFactor a a' c c' h F true v (.inl ()) z (fun _ ↦ fill))
    (p.warmTransportCrossedOrbit_freezeHalfFactor a a' c c' h F false v (.inl ()) z (fun _ ↦ fill)))

set_option maxHeartbeats 1300000 in
/-- The actual lifted pair deficits agree pointwise on a fixed physical crossing. -/
theorem warmTransportCrossedOrbit_freezeMutualDeficit (h : (s).closure = (s').closure)
    (F : Finset (p.stitch).Active) (v : Interaction) (z : (s).PhysicalFreezeBranchRecord F)
    (e : Sym2 (RemainingArm F)) (u : RemainingArm F → (s).FreezeArm) :
    (s').freezeMutualDeficit F v e (fun j ↦ u j.val) = (s).freezeMutualDeficit F v e (fun j ↦ u j.val) := by
  have hLeft := (s').freezeHalfFactors_mutual_eq_complement F v e (dropExteriorLifts (s') F (Z[h,F] z)) u
  have hRight := (s).freezeHalfFactors_mutual_eq_complement F v e (dropExteriorLifts (s) F z) u
  have hEqual := congrArg₂ (· * ·)
    (p.warmTransportCrossedOrbit_freezeHalfFactor a a' c c' h F true v (.inr (.inr e)) z u)
    (p.warmTransportCrossedOrbit_freezeHalfFactor a a' c c' h F false v (.inr (.inr e)) z u)
  have h := hLeft.symm.trans (hEqual.trans hRight)
  have h₁ := ((s').freezeMutualDeficit_mem_Icc F v e (fun j ↦ u j.val)).2
  have h₂ := ((s).freezeMutualDeficit_mem_Icc F v e (fun j ↦ u j.val)).2
  have hh := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr h₁), ENNReal.toReal_ofReal (sub_nonneg.mpr h₂)] at hh
  exact sub_right_inj.mp hh

end
end BoseEinstein.WholePeriodCanonicalRawBranch
