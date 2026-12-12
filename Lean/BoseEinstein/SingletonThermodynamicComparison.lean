import BoseEinstein.SingletonRatioDefect
import BoseEinstein.SingletonRatioThermodynamic

/-!
# Adjacent canonical free energies for bounded repulsions
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- For bounded interactions the convex specific limit is differentiable
in the interior, and its derivative is the limit of the adjacent differences. -/
theorem thermodynamic_bounded_adjacentFreeEnergy (w : BoundedRepulsion) (T : Temperature)
    {f : ℝ → ℝ} {D d : ℝ} (hd : d ∈ Ioo 0 D) (hf : ConvexOn ℝ (Ioo 0 D) f)
    (hLim : ∀ x ∈ Ioo 0 D, Tendsto
      (fun b ↦ canonicalFreeEnergy b (.bounded w) T / b.volume) (thermodynamic x) (𝓝 (f x))) :
    HasDerivAt f (deriv f d) d ∧
      Tendsto (fun b : Box ↦ canonicalFreeEnergy b (.bounded w) T -
        canonicalFreeEnergy (b.withParticles (b.particles - 1)) (.bounded w) T)
        (thermodynamic d) (𝓝 (deriv f d)) := by
  obtain ⟨C, hC, h⟩ := exists_boundedAdjacentPartitionRatio_defect w T (hd.1.trans hd.2).le
  exact thermodynamic_bounded_adjacentFreeEnergy_of_ratioDefect w T hd hC.le hf hLim h

end
end BoseEinstein
