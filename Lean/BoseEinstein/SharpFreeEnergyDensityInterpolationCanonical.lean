import BoseEinstein.SharpFreeEnergyDensityInterpolation
import BoseEinstein.SharpCanonicalChemicalPotential

/-!
# Sharp canonical limits from approximate-density Fock trials
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- The Fock trials supply the canonical upper bound after density correction.
Together with the sequential lower estimate for canonical Gibbs states, they
give the bulk expansion and the dilute limit of the bulk chemical potential. -/
theorem tendsto_scaled_canonical_bulk_and_deriv_of_fockDensityUpperBounds
    {v : ℕ → Interaction} {T : ℕ → Temperature} {u b P d K : ℕ → ℝ} {b₀ d₀ η D : ℝ}
    (hη : 0 < η) (hη₀ : η ≤ d₀) (hηD : d₀ + η ≤ D)
    (hu : ∀ᶠ n in atTop, 0 < u n) (hb : Tendsto b atTop (𝓝 b₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hPacking : ∀ᶠ n in atTop, CanonicalPacking (v n) D)
    (hTrial : HasLocalFockDensityUpperBounds atTop v T u b P d η)
    (hLower : ∀ t ∈ Ioo (-η) η, ∀ B : ℕ → Box, (∀ᶠ n in atTop, K n ≤ (B n).side.val) →
      Tendsto (fun n ↦ (B n).side.val) atTop atTop →
      Tendsto (fun n ↦ (B n).density) atTop (𝓝 (d₀ + t)) →
      (∃ C : ℝ, ∀ᶠ n in atTop, (canonicalSpecificFreeEnergy (B n) (v n) (T n) + P n) / u n ≤ C) →
      ∀ x < localScatteringPolynomial b₀ (d₀ + t), ∀ᶠ n in atTop,
        x < (canonicalSpecificFreeEnergy (B n) (v n) (T n) + P n) / u n) :
    (∀ t ∈ Ioo (-η) η, Tendsto
      (fun n ↦ (canonicalBulkFreeEnergy (v n) (T n) (d n + t) + P n) / u n)
      atTop (𝓝 (localScatteringPolynomial b₀ (d₀ + t)))) ∧
    Tendsto (fun n ↦ deriv (canonicalBulkFreeEnergy (v n) (T n)) (d n) / u n)
      atTop (𝓝 (2 * (d₀ + b₀))) := by
  refine tendsto_scaled_canonical_bulk_and_deriv_of_sequential_bounds
    hη hη₀ hηD hu hb hd hPacking ?_ hLower
  intro t ht x hx
  have hInterior : d₀ + t ∈ Ioo 0 D :=
    ⟨by linarith only [hη₀, ht.1], by linarith only [hηD, ht.2]⟩
  exact eventually_scaled_canonicalBulkFreeEnergy_lt_at_offset_of_fockDensityUpperBounds
    ht hInterior hu hb hd (hPacking.mono fun _ h ↦ h.exists_bulk_range) hTrial hx

end
end BoseEinstein
