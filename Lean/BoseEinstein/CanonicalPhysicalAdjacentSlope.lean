import BoseEinstein.CanonicalPhysicalSharpSlope

/-! # Actual adjacent canonical energies in the ordered dilute limit -/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

/-- An asymptotic formula for the canonical bulk chemical potential gives
the same first-order formula for the physical adjacent sector difference,
with the thermodynamic limit taken first. -/
theorem tendsto_scaled_densityDilation_canonicalAdjacentFreeEnergy_of_deriv
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (T : ι → Temperature) (hρ₀ : Tendsto ρ l (𝓝 0))
    {s : ℝ}
    (hSlope : Tendsto (fun i ↦ rescaledKineticCoefficient *
      deriv (canonicalBulkFreeEnergy (v.densityDilation (hρ i)) (densityDilationTemperature (hρ i) (T i))) 1 /
      ((ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength)) l (𝓝 s)) :
    Tendsto (fun p : ι × Box ↦
      rescaledKineticCoefficient * canonicalAdjacentFreeEnergy (scaledBox (hρ p.1) p.2)
        (v.densityDilation (hρ p.1)) (densityDilationTemperature (hρ p.1) (T p.1)) /
        ((ρ p.1) ^ (1 / 3 : ℝ) * v.scatteringLength))
      (volumeThenDilute l ρ) (𝓝 s) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  apply (eventually_volumeThenDilute ρ).2
  have hPack := eventually_canonicalPacking_densityDilation v ρ hρ hρ₀ 2
  filter_upwards [hPack, Metric.tendsto_nhds.1 hSlope (ε / 2) (half_pos hε)] with i hi hSi
  let w := v.densityDilation (hρ i)
  let τ := densityDilationTemperature (hρ i) (T i)
  let u := (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength
  let c := rescaledKineticCoefficient
  have hAdj := ((canonicalPacking_bulk_limits w τ hi).2 1 ⟨zero_lt_one, one_lt_two⟩).2.2
  have hPhysical := ((hAdj.const_mul c).div_const u).comp (tendsto_scaledBox (hρ i))
  filter_upwards [Metric.tendsto_nhds.1 hPhysical (ε / 2) (half_pos hε)] with B hB
  let G := c * deriv (canonicalBulkFreeEnergy w τ) 1 / u
  change dist G s < ε / 2 at hSi
  exact (dist_triangle _ G s).trans_lt ((add_lt_add hB hSi).trans_eq (by ring))

end
end BoseEinstein
