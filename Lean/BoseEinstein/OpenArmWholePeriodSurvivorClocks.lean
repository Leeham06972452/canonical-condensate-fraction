import BoseEinstein.OpenArmWholePeriodFreezeSlices
import BoseEinstein.OpenArmWholePeriodPhysicalPieces

/-! # Clocks on the actual surviving whole-period lifts -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

theorem openArmNumberedChain_piece (b : Box) (n : ℕ) (p : OpenArmChainSample b n) (i : Fin (n + 1)) :
    (openArmNumberedChain b n p).2 i = openArmChainPiece b n p i := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let R := openArmNumberedChain b n p.2.2
      let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ConfigurationPath b.particles b.side) 0
      have hE := E.apply_symm_apply (p.2.1, R.2)
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact congrArg Prod.fst hE
      · have h := congrArg (fun q ↦ q.2 j) hE
        change E.symm (p.2.1, R.2) ((0 : Fin (n + 2)).succAbove j) = R.2 j at h
        change E.symm (p.2.1, R.2) j.succ = openArmChainPiece b n p.2.2 j
        simpa only [Fin.succAbove_zero] using h.trans (ih p.2.2 j)

namespace OpenArmWholePeriodStitch

open OpenArmFreezeContext
open private freezeHalfPiece freezePieceOwner readFreezePiece from BoseEinstein.OpenArmWholePeriodFreezeSlices
open private continuous_openArmChainPieceTime from BoseEinstein.OpenArmWholePeriodPhysicalPieces

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The local half-leg parameter, expressed on the actual anchor-to-mark
lift sampled by the canonical kernel. -/
def freezePieceClock (a : s.Arm × Fin (s.lengths.length + 1)) : C(Time, Time) :=
  let c : C(Time, Time) := ⟨openArmChainPieceTime s.halfTime s.lengths a.2,
    continuous_openArmChainPieceTime s.halfTime s.lengths a.2⟩
  if a.1.2 then c else reverseTime.comp c

theorem freezeHalfPiece_eq_clock (a : s.Arm × Fin (s.lengths.length + 1)) (u : s.FreezeArm) :
    freezeHalfPiece s a u = (openArmPinnedSamplePath b.side s.armDuration.val u.2).comp (s.freezePieceClock a) := by
  apply ContinuousMap.ext
  intro t
  unfold freezeHalfPiece cutArm
  rw [openArmNumberedChain_piece, openArmChainPiece_apply_cut]
  cases ha : a.1.2 <;> simp [chronologicalFreezeArm, freezePieceClock, ha]

/-- The clock of an original physical slot whenever it belongs to an
arm. Exterior slots receive the local half-leg clock. -/
def freezeSlotClock (slot : Bool × Fin b.particles) : C(Time, Time) :=
  (s.edgeIndex.symm slot).elim (s.freezePieceClock) (fun _ ↦ ContinuousMap.id Time)

/-- A comparison assigned to a surviving arm reads that exact full lift
at its physical clock, independent of the frozen and exterior record. -/
theorem physicalFreezeHalfPieces_path_of_owner (F : Finset s.Active) (phase : Bool) (i : Fin b.particles)
    (j : RemainingArm F) (h : (s.physicalFreezeHalfPieces F phase).owner i () = some j)
    (z : s.FreezeExterior × (FrozenArm F → s.FreezeArm)) (u : RemainingArm F → s.FreezeArm) :
    (s.physicalFreezeHalfPieces F phase).path i () z u =
      (openArmPinnedSamplePath b.side s.armDuration.val (u j).2).comp (s.freezeSlotClock (phase, i)) := by
  have hOwner : freezePieceOwner s F (s.edgeIndex.symm (phase, i)) = some j := h
  unfold PhysicalPieces.path
  rw [h]
  change readFreezePiece s F (s.edgeIndex.symm (phase, i)) (z, .inr (u j)) = _
  unfold freezeSlotClock
  cases hSlot : s.edgeIndex.symm (phase, i) with
  | inr e =>
      simp only [hSlot, freezePieceOwner] at hOwner
      cases hOwner
  | inl e =>
      let k := s.freezeArmIndex.symm e.1
      by_cases hf : k.1 ∈ F
      · simp only [hSlot, freezePieceOwner, ← show k = s.freezeArmIndex.symm e.1 from rfl, hf, dite_true] at hOwner
        cases hOwner
      · simp only [readFreezePiece, ← show k = s.freezeArmIndex.symm e.1 from rfl, hf, dite_false, Sum.elim_inr,
          Sum.elim_inl]
        exact s.freezeHalfPiece_eq_clock e (u j)

end OpenArmWholePeriodStitch
end
end BoseEinstein
