import BoseEinstein.OpenArmWholePeriodOpenEdgeMean
import BoseEinstein.OpenArmWholePeriodCutoffMesh
import BoseEinstein.DeletionTransportSubperiodPairDilute

/-! Finite mesh bounds for the genuine crossed whole-period edge means. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.Bridge (legVariance)
open scoped ENNReal Classical

open private attachFreezeRecord from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (v : Interaction) (x y : Torus b.side) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "Path" => ConfigurationPath 1 b.side
local notation "tested" => s.openRootTestedArmKernel t.root v x y r reg clearance cap visitors F fill
local notation "projected" => s.openRootNormalizedPath t v x y r reg clearance cap visitors fill
local notation "normalized" => s.openRootNormalizedProductKernel t.root v x y r reg clearance cap visitors F fill
local notation "edges" => s.openRootObservedCutoff t.root x r cap F

set_option maxHeartbeats 900000 in
/-- The actual crossed edge lives in the physical 31r common chart.
The probability estimate uses the two true split pins and the original
aggregated comparison times. -/
theorem integral_openRootFreezeMutualDeficit_le_of_mesh {J : Type*} [Fintype J]
    (z : Z) (e : s.MutualEdge F) (he : e ∈ edges z)
    (hSide : 2 * (31 * r) ≤ b.side.val / 2)
    (hHalf : ∀ j ∈ e.toFinset, (2 : ℝ≥0∞)⁻¹ ≤ tested j z univ)
    (good₁ good₂ : Set Path) (hg₁ : MeasurableSet good₁) (hg₂ : MeasurableSet good₂)
    (ha₁ : ∀ᵐ γ ∂projected z e.out.1, γ ∈ good₁) (ha₂ : ∀ᵐ γ ∂projected z e.out.2, γ ∈ good₂)
    (mesh : J → Time × Time) {δ variance : ℝ} (hδ : 0 ≤ δ) (hb : 0 < variance)
    (hVar : ∀ j, variance ≤ (legVariance s.armDuration.val (mesh j).1 : ℝ) ∨
      variance ≤ (legVariance s.armDuration.val (mesh j).2 : ℝ))
    (hCover : (good₁ ×ˢ good₂) ∩ openArmCanonicalContact b.side (s.freezeMutualTimes F e).overlap
      (confinementRange v) ⊆ ⋃ j, deletionArmPairBall b.side (mesh j) δ) :
    (∫ a, s.freezeMutualDeficit F v e (fun j ↦ a j.val) ∂normalized z) ≤
      (Fintype.card J : ℝ) * (2 * (2 * δ * (Real.sqrt (2 * Real.pi * variance))⁻¹) ^ 3) := by
  let l := e.out.1
  let j := e.out.2
  let z' := attachFreezeRecord s t.root x F z
  let anchor (i : RemainingArm F) := s.observedFreezeAnchor F z'.1.1 i
  let pin (i : RemainingArm F) := s.openRootAcceptedPins t x y z i
  let C := deletionArmConfined b.side (anchor l) (31 * r)
  let T := s.freezeMutualTimes F e
  obtain ⟨hDiag, hDist, _, _⟩ := (s.mem_freezeCutoffEdges F r cap z'.1.1 e).mp he
  have hDistance : 0 ≤ torusDistance b.side (anchor l) (anchor j) := Real.sqrt_nonneg _
  have hr : 0 ≤ r := by
    change torusDistance b.side (anchor l) (anchor j) ≤ 21 * r at hDist
    linarith only [hDist, hDistance]
  have hl := hHalf l (Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e))
  have hj := hHalf j (Sym2.mem_toFinset.mpr (Sym2.out_snd_mem e))
  have hMass (i : RemainingArm F) (hi : (2 : ℝ≥0∞)⁻¹ ≤ tested i z univ) : tested i z univ ≠ 0 :=
    ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 2⁻¹).trans_le hi)
  have hC₁ : ∀ᵐ γ ∂projected z l, γ ∈ C :=
    (s.openRootNormalizedPath_confined_ae t v x y r reg clearance cap visitors fill z l (hMass l hl)).mono
      (fun _ h τ ↦ (h τ).trans (by linarith only [hr]))
  have hC₂ : ∀ᵐ γ ∂projected z j, γ ∈ C :=
    (s.openRootNormalizedPath_confined_ae t v x y r reg clearance cap visitors fill z j (hMass j hj)).mono
      (fun γ h τ ↦ by linarith only [torusDistance_triangle b.side (anchor l) (anchor j) (γ τ 0), hDist, h τ])
  rw [s.integral_openRootFreezeMutualDeficit_eq_projected_pair t v x y r reg clearance cap visitors fill z e hDiag]
  exact integral_mutualDeficit_le_of_pinned_domination s.armDuration.property s.armDuration.property (pin l) (pin j)
    (projected z l) (projected z j)
    (s.openRootNormalizedPath_le_two_smul t v x y r reg clearance cap visitors fill z l hl)
    (s.openRootNormalizedPath_le_two_smul t v x y r reg clearance cap visitors fill z j hj)
    (anchor l) hSide (good₁ ∩ C) (good₂ ∩ C)
    (hg₁.inter (measurableSet_deletionArmConfined ..)) (hg₂.inter (measurableSet_deletionArmConfined ..))
    inter_subset_right inter_subset_right (ha₁.and hC₁) (ha₂.and hC₂) v T
    ((s.freezeMutualTimes_phase_ae_overlap_zero F e).mono (fun _ hp ↦ ⟨0, hp⟩)) mesh hδ hb hVar
    (fun _ h ↦ hCover ⟨⟨h.1.1.1, h.1.2.1⟩, h.2⟩)

/-- A synchronized physical contact cover with the dilute time and
radius scales gives the actual reopened deficit bound of order u^(11/40). -/
theorem integral_openRootFreezeMutualDeficit_le_dilute_of_mesh {J : Type*} [Fintype J]
    (z : Z) (e : s.MutualEdge F) (he : e ∈ edges z)
    (hSide : 2 * (31 * r) ≤ b.side.val / 2)
    (hHalf : ∀ j ∈ e.toFinset, (2 : ℝ≥0∞)⁻¹ ≤ tested j z univ)
    (good₁ good₂ : Set Path) (hg₁ : MeasurableSet good₁) (hg₂ : MeasurableSet good₂)
    (ha₁ : ∀ᵐ γ ∂projected z e.out.1, γ ∈ good₁) (ha₂ : ∀ᵐ γ ∂projected z e.out.2, γ ∈ good₂)
    (mesh : J → Time × Time) {u δ B : ℝ} (hu : 0 < u) (hδ : 0 ≤ δ) (hR : δ ≤ 3 * u ^ (4 / 5 : ℝ))
    (hCount : (Fintype.card J : ℝ) ≤ B * u ^ (-(7 / 4) : ℝ))
    (hVar : ∀ j, u ^ (1 / 4 : ℝ) ≤ (legVariance s.armDuration.val (mesh j).1 : ℝ) ∨
      u ^ (1 / 4 : ℝ) ≤ (legVariance s.armDuration.val (mesh j).2 : ℝ))
    (hCover : (good₁ ×ˢ good₂) ∩ openArmCanonicalContact b.side (s.freezeMutualTimes F e).overlap
      (confinementRange v) ⊆ ⋃ j, deletionArmPairBall b.side (mesh j) δ) :
    (∫ a, s.freezeMutualDeficit F v e (fun j ↦ a j.val) ∂normalized z) ≤
      (2 * B * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * u ^ (11 / 40 : ℝ) := by
  refine (s.integral_openRootFreezeMutualDeficit_le_of_mesh t v x y r reg clearance cap visitors fill z e he hSide hHalf
    good₁ good₂ hg₁ hg₂ ha₁ ha₂ mesh hδ (Real.rpow_pos_of_pos hu _) hVar hCover).trans ?_
  simpa only [show (2 : ℝ) * 3 = 6 by norm_num] using
    deletionMutualArmMeshCost_le_dilute hu hδ (Nat.cast_nonneg (Fintype.card J)) hR hCount

end
end BoseEinstein.OpenArmWholePeriodStitch
