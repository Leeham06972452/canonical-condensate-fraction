import BoseEinstein.DeletionTransportSubperiodBathReadout
import BoseEinstein.DeletionTransportSubperiodArmRegularity

/-! # Retained bridges pass the actual lifted subperiod tests -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open scoped Classical

noncomputable section

open private openArmLiftedNorm_sub_le_of_notMem_mesh from BoseEinstein.DeletionTransportCanonicalArmTests
open private frozenCollection from BoseEinstein.OpenArmIterativeFreezeTests

variable {b : Box} {Ω : Type*} [MeasurableSpace Ω]
  (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
  (F : Finset (Fin b.particles))
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)
  (z : Ω × (FrozenArm F → CanonicalSubperiodLift b)) (j : RemainingArm F)

local notation "C" => OpenArmDynamicFreezeGeometry.recordedContext
  (D.dynamicGeometry baseline) (Prod.fst z) F (D.markPosition (Prod.fst z)) fill (Prod.snd z)
local notation "arm" => CanonicalSubperiodLift b

/-- The mark reach, anchor cap, anchor separation, and frozen-record
conditions depend on the tag and observed pins. The zero noise here
serves only to express those conditions with the actual freeze predicates. -/
def subperiodRetainedStaticTests (tag : Fin b.particles × Fin 2) (a x : Point) : Prop :=
  let record := splitArmRecord F (D.markPosition z.1) z.2 (fun _ ↦ fill)
  let q : arm × Torus b.side := ((tag, a, x, 0), D.markPosition z.1 j.val.1 j.val.2)
  ¬ (C).endpointFar q.1 q.2 ∧
    (C).anchorCap ≥ ((C).originalAnchors.filter ((C).anchorNeighbor q.1)).card ∧
    ¬ (∃ v ∈ (C).originalAnchors, (C).anchorTooClose q.1 v) ∧
    ¬ (C).laterArmBad (frozenCollection (C).exteriorPieces (C).armPieces record F)
      (frozenCollection (C).exteriorVertices (C).armVertices record F) j.val.1 j.val.2 q

set_option maxHeartbeats 1200000 in
/-- The retained lift gives the two unwrapped regularity moduli and the
confinement test. Together with the static recorded conditions this gives
membership in the actual conditional survivor set. -/
theorem retainedLift_mem_subperiodAllowedArms
    (tag : Fin b.particles × Fin 2) (a x : Point) {period R : ℝ}
    (ht : 0 < D.duration) (hu : 0 < D.u) (hu₁ : D.u ≤ 1)
    (hChord : openArmLiftedNorm (x - a) ≤ 6 * D.r)
    (hCoarse : D.u ^ (1 / 4 : ℝ) ≤ D.duration)
    (hDrift₁ : 6 * D.r * D.u ^ (1 / 4 : ℝ) ≤ D.duration * (D.u ^ (1 / 16 : ℝ) / 20))
    (hDrift₂ : 6 * D.r * D.u ^ (7 / 4 : ℝ) ≤ D.duration * (D.u ^ (4 / 5 : ℝ) / 2))
    (hStatic : subperiodRetainedStaticTests D F baseline fill z j tag a x)
    {β : Bridge.Noise} (hβ : β ∈ deletionArmGood D.duration period a x D.r D.u R) :
    (tag, a, x, β) ∈ (D.dynamicGeometry baseline).allowedArms
      Finset.univ F D.markPosition fill z j := by
  intro _
  let p : arm := (tag, a, x, β)
  let P : arm := (tag, a, x, 0)
  let record := splitArmRecord F (D.markPosition z.1) z.2 (fun _ ↦ fill)
  let m := D.markPosition z.1 j.val.1 j.val.2
  have hFine : D.u ^ (7 / 4 : ℝ) ≤ D.duration :=
    (Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num : (1 / 4 : ℝ) ≤ 7 / 4)).trans hCoarse
  have hTime (s q : ℝ) (hs : s ∈ Icc 0 D.duration) (hq : q ∈ Icc 0 D.duration) :
      D.duration * |(openArmElapsedClock D.duration s : ℝ) - (openArmElapsedClock D.duration q : ℝ)| =
        |s - q| := by
    rw [openArmElapsedClock_val ht hs, openArmElapsedClock_val ht hq, ← sub_div, abs_div,
      abs_of_pos ht, mul_comm, div_mul_cancel₀ _ ht.ne']
  have hReg : ¬ (C).armIrregular p := by
    change ¬ ¬ ∀ J ∈ ({Icc 0 D.duration} : Finset (Set ℝ)), MarkedSegment.RegularPiece D.u
      (fun s ↦ (WithLp.toLp 2 (leg D.duration a x β (openArmElapsedClock D.duration s)) : Position)) J
    apply not_not.mpr
    intro J hJ
    rw [Finset.mem_singleton.mp hJ]
    constructor
    · intro s hs q hq hsq
      change openArmLiftedNorm (leg D.duration a x β (openArmElapsedClock D.duration s) -
        leg D.duration a x β (openArmElapsedClock D.duration q)) ≤ _
      have h := openArmLiftedNorm_sub_le_of_notMem_mesh ht hu hCoarse a x β
        (by positivity : 0 ≤ (1 / 160 : ℝ) * D.u ^ (1 / 16 : ℝ)) hChord hDrift₁ hβ.1.1.2
        (q := openArmElapsedClock D.duration q) (s := openArmElapsedClock D.duration s)
        ((hTime s q hs hq).trans_le hsq)
      exact h.trans_eq (by ring)
    · intro s hs q hq hsq
      change openArmLiftedNorm (leg D.duration a x β (openArmElapsedClock D.duration s) -
        leg D.duration a x β (openArmElapsedClock D.duration q)) ≤ _
      have h := openArmLiftedNorm_sub_le_of_notMem_mesh ht hu hFine a x β
        (by positivity : 0 ≤ (1 / 16 : ℝ) * D.u ^ (4 / 5 : ℝ)) hChord hDrift₂ hβ.1.2
        (q := openArmElapsedClock D.duration q) (s := openArmElapsedClock D.duration s)
        ((hTime s q hs hq).trans_le hsq)
      exact h.trans_eq (by ring)
  have hConf : ¬ (C).armUnconfined p := not_not_intro hβ.1.1.1
  obtain ⟨hEnd, hCap, hSep, hLater⟩ := hStatic
  have hInit : ¬ (C).initialArmBad (p, m) := by
    rintro (h | h | h | h | h)
    · exact hReg h
    · exact hConf h
    · exact hEnd h
    · exact (not_lt_of_ge hCap) h
    · exact hSep h
  have hTest : ¬ (C).laterArmBad (frozenCollection (C).exteriorPieces (C).armPieces record F)
      (frozenCollection (C).exteriorVertices (C).armVertices record F) j.val.1 j.val.2 (P, m) := hLater
  exact ⟨hInit, hTest⟩

end
end BoseEinstein
