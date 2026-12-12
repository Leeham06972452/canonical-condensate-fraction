import BoseEinstein.OpenArmWholePeriodOpenContactCover
import BoseEinstein.OpenArmWholePeriodCanonicalRemainder

/-! The dilute-scale bound for each actual whole-period crossed edge. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (v : Interaction) (x y : Torus b.side) (r u clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "tested" => s.openRootTestedArmKernel t.root v x y r u clearance cap visitors F fill
local notation "normalized" => s.openRootNormalizedProductKernel t.root v x y r u clearance cap visitors F fill
local notation "edges" => s.openRootObservedCutoff t.root x r cap F

/-- The explicit mean bound depends on the physical arm duration and
number of pieces, uniformly in the number of particles and records. -/
def wholePeriodDiluteEdgeMean : ℝ :=
  (2 * s.wholePeriodMutualMeshCoefficient * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * u ^ (11 / 40 : ℝ)

set_option maxHeartbeats 1100000 in
/-- The original split-root normalized edge has the dilute exponent
under a half-free-mass estimate and simultaneous physical pin separation. -/
theorem integral_openRootFreezeMutualDeficit_le_dilute (z : Z) (e : s.MutualEdge F) (he : e ∈ edges z)
    (hSide : 2 * (31 * r) ≤ b.side.val / 2)
    (hu : 0 < u) (hu₁ : u ≤ 1) (hBuffer : u ^ (1 / 4 : ℝ) < s.halfTime.val)
    (hCap : u ^ (1 / 4 : ℝ) ≤ s.armDuration.val / 4)
    (hFine : u ^ (7 / 4 : ℝ) ≤ u ^ (1 / 4 : ℝ) / 4)
    (hRange : confinementRange v ≤ u ^ (4 / 5 : ℝ))
    (hHalf : ∀ j ∈ e.toFinset, (2 : ℝ≥0∞)⁻¹ ≤ tested j z univ)
    {gap : ℝ} (hGap : confinementRange v + 2 * (u ^ (1 / 16 : ℝ) / 10) < gap)
    (hPins : s.WholePeriodMutualPinGap F e (s.openRootAcceptedPins t x y z e.out.1) (s.openRootAcceptedPins t x y z e.out.2)
      (u ^ (1 / 4 : ℝ)) gap) :
    (∫ a, s.freezeMutualDeficit F v e (fun j ↦ a j.val) ∂normalized z) ≤ s.wholePeriodDiluteEdgeMean u := by
  let pin₁ := s.openRootAcceptedPins t x y z e.out.1
  let pin₂ := s.openRootAcceptedPins t x y z e.out.2
  obtain ⟨J, hJ, mesh, hCount, hVar, hCover⟩ := s.exists_wholePeriodMutualContactCover F e pin₁ pin₂
    hu hu₁ hBuffer hCap hFine hGap hPins
  let _ : Fintype J := hJ
  let δ := confinementRange v + 2 * u ^ (4 / 5 : ℝ)
  have hδ : 0 ≤ δ := add_nonneg (confinementRange_pos v).le (by positivity)
  have hδ' : δ ≤ 3 * u ^ (4 / 5 : ℝ) := by dsimp only [δ]; linarith only [hRange]
  have hA₁ := hHalf e.out.1 (Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e))
  have hA₂ := hHalf e.out.2 (Sym2.mem_toFinset.mpr (Sym2.out_snd_mem e))
  exact s.integral_openRootFreezeMutualDeficit_le_dilute_of_mesh t v x y r u clearance cap visitors fill z e he hSide hHalf
    (s.wholePeriodPinnedRegularPath u pin₁) (s.wholePeriodPinnedRegularPath u pin₂)
    (s.measurableSet_wholePeriodPinnedRegularPath u pin₁) (s.measurableSet_wholePeriodPinnedRegularPath u pin₂)
    (s.openRootNormalizedPath_regular_ae t v x y r u clearance cap visitors fill z e.out.1 hA₁)
    (s.openRootNormalizedPath_regular_ae t v x y r u clearance cap visitors fill z e.out.2 hA₂)
    mesh hu hδ hδ' hCount hVar hCover

variable [Fintype s.Exposed]

/-- The quantitative bound supplies the exact supported mean hypothesis of
the positive expansion, with the remaining record conditions restricted
to where the original crossed base carries mass. -/
theorem openRootSupportedMeanBound_of_dilute_geometry
    (hSide : 2 * (31 * r) ≤ b.side.val / 2)
    (hu : 0 < u) (hu₁ : u ≤ 1) (hBuffer : u ^ (1 / 4 : ℝ) < s.halfTime.val)
    (hCap : u ^ (1 / 4 : ℝ) ≤ s.armDuration.val / 4)
    (hFine : u ^ (7 / 4 : ℝ) ≤ u ^ (1 / 4 : ℝ) / 4)
    (hRange : confinementRange v ≤ u ^ (4 / 5 : ℝ)) {gap ε : ℝ}
    (hGap : confinementRange v + 2 * (u ^ (1 / 16 : ℝ) / 10) < gap)
    (hε : s.wholePeriodDiluteEdgeMean u ≤ ε)
    (hGeometry : ∀ᵐ z ∂s.rootRemovedFreezeRecordMeasure F t.root,
      s.openRootPositiveFrozenBase t v x y r u clearance cap visitors fill z ≠ 0 →
      ∀ e ∈ edges z, (∀ j ∈ e.toFinset, (2 : ℝ≥0∞)⁻¹ ≤ tested j z univ) ∧
        s.WholePeriodMutualPinGap F e (s.openRootAcceptedPins t x y z e.out.1) (s.openRootAcceptedPins t x y z e.out.2)
          (u ^ (1 / 4 : ℝ)) gap) :
    s.OpenRootSupportedMeanBound t v x y r u clearance cap visitors fill ε := by
  filter_upwards [hGeometry] with z hG hz e he
  obtain ⟨hHalf, hPins⟩ := hG hz e he
  exact (s.integral_openRootFreezeMutualDeficit_le_dilute t v x y r u clearance cap visitors fill z e he hSide
    hu hu₁ hBuffer hCap hFine hRange hHalf hGap hPins).trans hε

end
end BoseEinstein.OpenArmWholePeriodStitch
