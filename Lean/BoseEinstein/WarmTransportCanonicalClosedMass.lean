import BoseEinstein.WarmTransportClosedMass
import BoseEinstein.WarmTransportClosedFill
import BoseEinstein.OpenArmWholePeriodCanonicalRemainder

/-! The same actual canonical edge estimate normalizes the closed whole-period environment. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
  (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "P" => Equiv.Perm (Fin b.particles)
local notation "X" => Torus b.side
local notation "supported" => WholePeriodCanonicalSupportedMean b T k v r reg clearance cap visitors

set_option maxHeartbeats 850000 in
/-- The canonical diagonal mean makes the closed physical edge mean
available at any filler chosen when forming the branch. -/
theorem wholePeriodCanonicalClosedSupportedMean_ae_of_diagonal {ε : ℝ}
    (hMean : ∀ x : X, supported ε x x) (a c : P) (m : Fin b.particles → Bool)
    (F : Finset (wholePeriodCanonicalStitch b T k a c m).Active)
    (fill : (wholePeriodCanonicalStitch b T k a c m).FreezeArm) :
    let s := wholePeriodCanonicalStitch b T k a c m
    ∀ᵐ z ∂s.warmTransportClosedSelectionReference F, s.WarmTransportClosedSupportedMean F v r reg clearance cap visitors fill ε z := by
  intro s
  by_cases hFree : ∃ root : s.Active, root ∉ F
  · obtain ⟨root, hRoot⟩ := hFree
    let f := s.canonicalFreezeFill root
    have hD (ξ : X) : s.OpenRootSupportedMeanBound (s.emptySelectionRootTag root F hRoot)
        v ξ ξ r reg clearance cap visitors f ε := hMean ξ a c m root F hRoot
    exact (s.warmTransportClosedSupportedMean_ae_of_one_diagonal F v r reg clearance cap visitors f ε root hRoot hD).mono
      fun z hz ↦ (s.warmTransportClosedSupportedMean_fill_iff F v r reg clearance cap visitors f fill ε z).mp hz
  · exact Eventually.of_forall fun z _ _ _ edge _ ↦
      (hFree ⟨edge.out.1.val.1, edge.out.1.property⟩).elim

set_option maxHeartbeats 1000000 in
/-- Each closed selected canonical stitch has the exact original two-cut
mass after summing selection and freeze labels. -/
theorem wholePeriodCanonicalClosedSelectedMass_eq_twoCut
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, supported ε x x) (a c : P) (m : Fin b.particles → Bool)
    (fill : (wholePeriodCanonicalStitch b T k a c m).FreezeArm) :
    let s := wholePeriodCanonicalStitch b T k a c m
    let Tags := (Finset.univ : Finset s.Active).powerset
    (∑ F : Tags, ∑ sel : RemainingArm F.val → Bool,
      s.warmTransportPhysicalClosedRecordLaw F.val v r reg clearance cap visitors fill q sel univ) =
      fixedTwoCutLoopMeasure b v (T.val⁻¹ / 2) a c univ := by
  intro s Tags
  exact s.sum_warmTransportPhysicalClosedRecordLaw_univ_eq_fixedTwoCut v r reg clearance cap visitors fill
    hRange hr hε hq hq₁ hScale hSmall (fun F ↦ wholePeriodCanonicalClosedSupportedMean_ae_of_diagonal b T k v r reg
      clearance cap visitors hMean a c m F.val fill)

end
end BoseEinstein
