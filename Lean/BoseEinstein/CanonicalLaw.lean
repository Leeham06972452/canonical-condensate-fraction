import BoseEinstein.BoundedGibbs
import BoseEinstein.HardSphereGibbs
import BoseEinstein.HardSpherePacking
import BoseEinstein.Limits

/-!
# The physical canonical law

Both permitted interaction classes use the same joint occupation
measurement. The hard-sphere Gibbs state exists in all sufficiently
large boxes along each dilute thermodynamic sequence.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped Topology

noncomputable section

/-- The law in a hard-sphere box with at least one admissible configuration. -/
def admissibleHardSphereOccupationDistribution (b : Box) (a : {a : ℝ // 0 < a})
    (h : (hardSphereDomain b a.val).Nonempty) (T : Temperature) :
    ProbabilityMeasure (Occupation b.particles) :=
  let _ := hardSphereL2_nontrivial_of_domain_nonempty b h
  hardSphereOccupationDistribution b a T

/-- The family entering Theorem 1. Boxes with an empty hard-sphere space
use a point mass, since the filter at a dilute density eventually consists
of admissible boxes. -/
def canonicalOccupationLaw (v : Interaction) : OccupationLaw := by
  classical
  exact fun b T ↦
    match v with
    | .bounded w => boundedOccupationDistribution b w T
    | .hardSphere a => if h : (hardSphereDomain b a.val).Nonempty then
        admissibleHardSphereOccupationDistribution b a h T
      else
        (PMF.pure (assignmentOccupation (fun _ : Fin b.particles ↦ (0 : Mode)))).toMeasure.toProbabilityMeasure

@[simp] theorem canonicalOccupationLaw_bounded (b : Box) (v : BoundedRepulsion) (T : Temperature) :
    canonicalOccupationLaw (.bounded v) b T = boundedOccupationDistribution b v T :=
  rfl

theorem canonicalOccupationLaw_hardSphere_of_nonempty (b : Box) (a : {a : ℝ // 0 < a})
    (h : (hardSphereDomain b a.val).Nonempty) (T : Temperature) :
    canonicalOccupationLaw (.hardSphere a) b T = admissibleHardSphereOccupationDistribution b a h T := by
  simp only [canonicalOccupationLaw, dite_eq_left h]

theorem eventually_admissibleHardSphereOccupationLaw (a : {a : ℝ // 0 < a}) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ b in thermodynamic ρ,
      ∃ h : (hardSphereDomain b a.val).Nonempty, ∀ T : Temperature,
        canonicalOccupationLaw (.hardSphere a) b T = admissibleHardSphereOccupationDistribution b a h T := by
  have hcut : 0 < ((4 * a.val) ^ 3)⁻¹ := inv_pos.2 (pow_pos (mul_pos (by norm_num) a.property) 3)
  filter_upwards [(gt_mem_nhds hcut).filter_mono nhdsWithin_le_nhds] with ρ hρ
  exact (eventually_hardSphereDomain_nonempty a.property hρ).mono (fun b h ↦
    ⟨h, canonicalOccupationLaw_hardSphere_of_nonempty b a h⟩)

end
end BoseEinstein
