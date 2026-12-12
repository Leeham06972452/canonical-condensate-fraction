import BoseEinstein.OpenArmWholePeriodCutoffEdgeMean
import BoseEinstein.DeletionTransportPinnedPairMesh

/-! # The finite mesh estimate at an actual whole-period cutoff edge -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.Bridge (legVariance)
open scoped ENNReal Classical

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)
variable [Fintype s.Exterior] [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Z" => s.PhysicalFreezeBranchRecord F
local notation "Path" => ConfigurationPath 1 b.side
local notation "tested" => s.physicalFreezeTestedArmMeasure F v r reg clearance cap visitors fill
local notation "projected" => s.physicalFreezeNormalizedPath F v r reg clearance cap visitors fill
local notation "normalized" => s.physicalFreezeNormalizedProduct F v r reg clearance cap visitors fill

set_option maxHeartbeats 1000000 in
/-- A retained edge of the actual whole-period graph has the Brownian
pair mesh bound. Its 31r common chart comes from the actual cutoff and
survivor confinement. The cover uses the exact aggregated physical times. -/
theorem integral_freezeMutualDeficit_le_of_mesh {J : Type*} [Fintype J]
    (z : Z) (e : s.MutualEdge F) (he : e ∈ s.freezeCutoffEdges F r cap z.1.1)
    (hSide : 2 * (31 * r) ≤ b.side.val / 2)
    (hHalf : ∀ j ∈ e.toFinset, (2 : ℝ≥0∞)⁻¹ ≤ tested z j univ)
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
  let anchor (i : RemainingArm F) := s.observedFreezeAnchor F z.1.1 i
  let pin (i : RemainingArm F) := s.freezePins (s.freezeArmIndex i.val) z.1.1
  let C := deletionArmConfined b.side (anchor l) (31 * r)
  let T := s.freezeMutualTimes F e
  obtain ⟨hDiag, hDist, _, _⟩ := (s.mem_freezeCutoffEdges F r cap z.1.1 e).mp he
  have hr : 0 ≤ r := by
    have h : 0 ≤ torusDistance b.side (anchor l) (anchor j) := Real.sqrt_nonneg _
    linarith only [hDist, h]
  have hl := hHalf l (Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e))
  have hj := hHalf j (Sym2.mem_toFinset.mpr (Sym2.out_snd_mem e))
  have hMass (i : RemainingArm F) (hi : (2 : ℝ≥0∞)⁻¹ ≤ tested z i univ) : tested z i univ ≠ 0 :=
    ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 2⁻¹).trans_le hi)
  have hC₁ : ∀ᵐ γ ∂projected z l, γ ∈ C :=
    (s.physicalFreezeNormalizedPath_confined_ae F v r reg clearance cap visitors fill z l (hMass l hl)).mono
      (fun _ h t ↦ (h t).trans (by linarith only [hr]))
  have hC₂ : ∀ᵐ γ ∂projected z j, γ ∈ C :=
    (s.physicalFreezeNormalizedPath_confined_ae F v r reg clearance cap visitors fill z j (hMass j hj)).mono
      (fun γ h t ↦ by linarith only [torusDistance_triangle b.side (anchor l) (anchor j) (γ t 0), hDist, h t])
  rw [s.integral_freezeMutualDeficit_eq_projected_pair F v r reg clearance cap visitors fill z e hDiag]
  exact integral_mutualDeficit_le_of_pinned_domination s.armDuration.property s.armDuration.property (pin l) (pin j)
    (projected z l) (projected z j)
    (s.physicalFreezeNormalizedPath_le_two_smul F v r reg clearance cap visitors fill z l hl)
    (s.physicalFreezeNormalizedPath_le_two_smul F v r reg clearance cap visitors fill z j hj)
    (anchor l) hSide (good₁ ∩ C) (good₂ ∩ C)
    (hg₁.inter (measurableSet_deletionArmConfined ..)) (hg₂.inter (measurableSet_deletionArmConfined ..))
    inter_subset_right inter_subset_right (ha₁.and hC₁) (ha₂.and hC₂) v T
    ((s.freezeMutualTimes_phase_ae_overlap_zero F e).mono (fun _ hp ↦ ⟨0, hp⟩)) mesh hδ hb hVar
    (fun _ h ↦ hCover ⟨⟨h.1.1.1, h.1.2.1⟩, h.2⟩)

end
end BoseEinstein.OpenArmWholePeriodStitch
