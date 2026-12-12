import BoseEinstein.WarmTransportPhysicalTiltSurvivingPartition
import BoseEinstein.DeletionTransportTerminalExclusions

/-! The geometric positive-volume condition for the physical route site. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
attribute [local irreducible] torusDistance warmTransportHeldPosition

variable {b : Box} {k m N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (route : Fin (m + 1) ↪ s.Active) (hRoute : t.root ∉ deletionOrderedRouteSupport route)
  (clearance : ℝ)

local notation "X" => Torus b.side
local notation "Held" => s.WarmTransportOrderedHeld t route hRoute
local notation "I" => {i : s.Active // i ∉ deletionOrderedRouteSupport route}
local notation "μ" => (volume : Measure X)
local notation "allow" => s.warmTransportHeldFixedAllowed t route hRoute clearance
local notation "center" => fun (a : Held) (i : I) ↦ s.warmTransportHeldPosition t route hRoute a i.val

theorem warmTransportHeldFixedAllowed_eq_fixed (a : Held) :
    allow a = deletionRetainedFixedAllowed b.side (Finset.univ : Finset I) (center a) clearance := by
  ext x
  simp only [warmTransportHeldFixedAllowed, deletionRetainedFixedAllowed, deletionTorusExclusionBall,
    mem_ofPred_eq, mem_compl_iff, mem_iUnion, Finset.mem_univ, exists_true_left, not_exists, not_le]
  constructor
  · intro h i
    rw [torusDistance_comm]
    exact h i.val i.property
  · intro h i hi
    rw [torusDistance_comm]
    exact h ⟨i, hi⟩

/-- A local count of actual fixed phase-zero positions gives positive
permitted mass in the trimmed source cell. -/
theorem warmTransportHeldAllowed_trimmedCell_pos
    (a : Held) (hN : 0 < N) (site : Child N) (anchor : X)
    {r : ℝ} {d : ℕ} (hs : 0 ≤ clearance) (hsr : clearance ≤ r)
    (hNear : ∀ x ∈ torusTrimmedMeshCell b.side site (1 / 4), torusDistance b.side anchor x ≤ 6 * r)
    (hCount : ((Finset.univ : Finset I).filter fun i ↦
      torusDistance b.side anchor (center a i) ≤ 7 * r).card ≤ d)
    (hSmall : (d : ℝ) * (4 * Real.pi * clearance ^ 3) < (torusMeshWidth b.side N / 2) ^ 3) :
    0 < μ (torusTrimmedMeshCell b.side site (1 / 4) ∩ allow a) := by
  let T := torusTrimmedMeshCell b.side site (1 / 4)
  have hVolume : μ T = ENNReal.ofReal ((torusMeshWidth b.side N / 2) ^ 3) := by
    rw [volume_torusTrimmedMeshCell b.side hN site (by norm_num) (by norm_num)]
    congr 2
    ring
  have hr : 0 < torusMeshWidth b.side N := div_pos b.side.property (Nat.cast_pos.mpr hN)
  have hT : μ T ≠ 0 := by rw [hVolume]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hReal : (volume : Measure X).real T = (torusMeshWidth b.side N / 2) ^ 3 := by
    rw [measureReal_def, hVolume, ENNReal.toReal_ofReal (by positivity)]
  have h := deletionTerminalEndpointMeasure_allowed_ge b.side Finset.univ (center a) anchor hT
    hs hsr hNear hCount
  rw [← s.warmTransportHeldFixedAllowed_eq_fixed t route hRoute clearance a] at h
  have hFrac : 0 < 1 - (d : ℝ) * (4 * Real.pi * clearance ^ 3) / (volume : Measure X).real T := by
    rw [hReal]
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hSmall)
  have hp := hFrac.trans_le h
  have hA := s.measurableSet_warmTransportHeldFixedAllowed t route hRoute clearance a
  rw [terminalEndpointMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA,
    ENNReal.toReal_mul] at hp
  rw [inter_comm]
  exact (ENNReal.toReal_pos_iff.mp (pos_of_mul_pos_right hp ENNReal.toReal_nonneg)).1

end
end BoseEinstein.OpenArmWholePeriodStitch
