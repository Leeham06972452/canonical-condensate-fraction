import BoseEinstein.CanonicalTerminalShortCycleAcceptance

/-! # Physical short-cycle intensity from the canonical pressure and entropy inputs -/

namespace BoseEinstein

open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology

noncomputable section

open private tendsto_volumeThenDilute_fst from BoseEinstein.CanonicalTerminalShortCycleThermodynamic

private theorem tendsto_volumeThenDilute_densityVolume {ι : Type*} (dilute : Filter ι)
    (ρ : ι → ℝ) (hρ : ∀ u, 0 < ρ u) :
    Tendsto (fun p : ι × Box ↦ ρ p.1 * p.2.volume) (volumeThenDilute dilute ρ) atTop := by
  apply tendsto_atTop.mpr
  intro D
  exact (eventually_volumeThenDilute ρ).mpr (Eventually.of_forall fun u ↦
    tendsto_atTop.mp (((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp
      (tendsto_side_thermodynamic (ρ u))).const_mul_atTop (hρ u)) D)

private theorem eventually_volumeThenDilute_cycle_fits {ι : Type*} (dilute : Filter ι)
    (ρ : ι → ℝ) (hρ : ∀ u, 0 < ρ u) (k : ℕ) :
    ∀ᶠ p in volumeThenDilute dilute ρ, k ≤ p.2.particles :=
  (eventually_volumeThenDilute ρ).mpr (Eventually.of_forall fun u ↦
    (tendsto_atTop.mp (tendsto_canonicalParticleCount_thermodynamic (hρ u)) (k : ℝ)).mono
      (fun b hb ↦ by exact_mod_cast hb))

private theorem tendsto_volumeThenDilute_bathDensity {ι : Type*} (dilute : Filter ι)
    (ρ : ι → ℝ) (hρ : ∀ u, 0 < ρ u) (k : ℕ) :
    Tendsto (fun p : ι × Box ↦ (((p.2.particles - k : ℕ) : ℝ) / p.2.volume) / ρ p.1)
      (volumeThenDilute dilute ρ) (𝓝 1) := by
  have hFixed (u : ι) : Tendsto (fun B : Box ↦ (((B.particles - k : ℕ) : ℝ) / B.volume) / ρ u)
      (thermodynamic (ρ u)) (𝓝 1) := by
    have hVolume : Tendsto Box.volume (thermodynamic (ρ u)) atTop :=
      (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp (tendsto_side_thermodynamic (ρ u))
    have hInv : Tendsto (fun B : Box ↦ (k : ℝ) / B.volume) (thermodynamic (ρ u)) (𝓝 0) := by
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.comp hVolume).const_mul (k : ℝ)
    have hLim := ((tendsto_density_thermodynamic (ρ u)).sub hInv).div_const (ρ u)
    rw [sub_zero, div_self (hρ u).ne'] at hLim
    refine hLim.congr' ?_
    filter_upwards [tendsto_atTop.mp (tendsto_canonicalParticleCount_thermodynamic (hρ u)) (k : ℝ)] with B hB
    simp only [Nat.cast_sub (show k ≤ B.particles by exact_mod_cast hB), Box.density, sub_div]
  apply tendsto_def.mpr
  intro s hs
  exact (eventually_volumeThenDilute ρ).mpr (Eventually.of_forall fun u ↦
    (tendsto_def.mp (hFixed u)) s hs)

set_option maxHeartbeats 2000000 in
/-- At finite positive limiting inverse temperature, the exact ideal
cycle Poisson comparison, the full-sector supporting removal bound, and
the entropy-controlled inserted cycles give physical short-cycle (L¹)
convergence on the rounded terminal cubes in the three successive limits. -/
theorem eventually_canonicalTerminalShortDensityError_of_physicalCycleComparisons_of_width_lower
    {ι σ : Type*} {dilute : Filter ι} {large : Filter σ}
    (ρ : ι → ℝ) (hρ : ∀ u, 0 < ρ u) (v : ι → Interaction) (T : ι → Temperature)
    (mass μ : ι → ℝ)
    (m n : σ → ι → Box → ℕ) (hm : ∀ s u b, 0 < m s u b) (hn : ∀ s u b, 0 < n s u b)
    (site : ∀ s u b, Fin 3 → Fin (m s u b)) (cell : ∀ s u b, Fin 3 → Fin (n s u b))
    (w : σ → ι → Box → ℝ) (hw : ∀ s u b, 0 ≤ w s u b) (hw₁ : ∀ s u b, w s u b < 1 / 2)
    (P : σ → ℕ) (width : σ → ℝ) (hWidth : ∀ s, 0 < width s) {β K : ℝ} (hβ : 0 < β) (hK : 0 ≤ K)
    (hCube : ∀ s, ∀ᶠ p : ι × Box in volumeThenDilute dilute ρ,
      width s ≤ torusTerminalCubeWidth p.2.side (m s p.1 p.2)
        (n s p.1 p.2) (w s p.1 p.2) / densityLength (ρ p.1))
    (hCutoff : Tendsto P large atTop) (hSame : Tendsto (fun s ↦ (P s : ℝ) / (width s) ^ 3) large (𝓝 0))
    (hTemp : Tendsto (fun u ↦ scaledInverseTemperature (ρ u) (T u)) dilute (𝓝 β))
    (hRange : Tendsto (fun u ↦ confinementRange (v u) / densityLength (ρ u)) dilute (𝓝 0))
    (hZ : ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), 0 < interactionPartitionFunction b (v u) (T u))
    (hBath : ∀ k, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u),
      0 < interactionPartitionFunction (b.withParticles (b.particles - (k + 1))) (v u) (T u))
    (hEntropy : ∀ k, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), ∀ j : Fin (b.particles - (k + 1)),
      klDiv (canonicalHalfIncrementLaw (b.withParticles (b.particles - (k + 1))) (v u) (T u) j)
        (freeHalfIncrementLaw ((T u).val⁻¹ / 2)) ≤ ENNReal.ofReal K)
    (hMass : Tendsto mass dilute (𝓝 0)) (hMass₀ : ∀ᶠ u in dilute, 0 ≤ mass u)
    (hIdealTop : ∀ k, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u),
      longProbe_idealMassivePartition b (T u) (mass u) (k + 1) ≠ ∞)
    (hPressure : ∀ k, Tendsto (fun p : ι × Box ↦
      (Real.log (longProbe_idealMassivePartition p.2 (T p.1) (mass p.1) (k + 1)).toReal +
        mass p.1 * p.2.particles - Real.log (interactionPartitionFunction p.2 (v p.1) (T p.1))) /
        (ρ p.1 * p.2.volume)) (volumeThenDilute dilute ρ) (𝓝 0))
    (hRate : Tendsto (fun u ↦ (T u).val⁻¹ * μ u) dilute (𝓝 0))
    (hSupport : ∀ M : ℕ, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), ∀ k ≤ min b.particles (2 * M),
      canonicalFreeEnergy b (v u) (T u) - μ u * k ≤
        canonicalFreeEnergy (b.withParticles (b.particles - k)) (v u) (T u)) :
    let thermal := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
    ∀ ε > (0 : ℝ), ∀ᶠ s in large, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u),
      canonicalTerminalShortDensityError b (v u) (T u)
        (torusTerminalCube b.side (site s u b) (w s u b) (cell s u b)) (P s) (ρ u) thermal < ε := by
  let rate u := (T u).val⁻¹ * μ u
  let q u b k := (cycleInsertionAcceptance b (v u) (T u) (b.particles - (k + 1)) (Nat.succ_pos k)).toReal
  let cost (k : ℕ) (p : ι × Box) := Real.log (longProbe_idealMassivePartition p.2 (T p.1) (mass p.1) (k + 1)).toReal +
    mass p.1 * p.2.particles - Real.log (interactionPartitionFunction p.2 (v p.1) (T p.1))
  have hFirst := tendsto_volumeThenDilute_fst dilute ρ
  have hSides := tendsto_volumeThenDilute_side_sq_mul_temperature dilute ρ T
  have hRemove (M : ℕ) : ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), ∀ k ≤ min b.particles (2 * M),
      interactionPartitionFunction (b.withParticles (b.particles - k)) (v u) (T u) /
        interactionPartitionFunction b (v u) (T u) ≤ Real.exp (rate u * k) := by
    filter_upwards [hZ, hSupport M] with u hu hS
    filter_upwards [hu, hS] with b hb hl
    exact canonicalTerminalPartitionRatios_of_support b (v u) (T u) hb M hl
  have hQ (k : ℕ) : Tendsto (fun p : ι × Box ↦ q p.1 p.2 k) (volumeThenDilute dilute ρ) (𝓝 1) :=
    tendsto_cycleInsertionAcceptance_toReal_of_halfIncrementEntropy Prod.snd (v ∘ Prod.fst) (T ∘ Prod.fst)
      (ρ ∘ Prod.fst) (fun p ↦ hρ p.1) (fun p ↦ p.2.particles - (k + 1)) (Nat.succ_pos k) hβ hK
      (hTemp.comp hFirst) (hRange.comp hFirst) hSides (tendsto_volumeThenDilute_bathDensity dilute ρ hρ (k + 1))
      ((eventually_volumeThenDilute ρ).mpr (hBath k)) ((eventually_volumeThenDilute ρ).mpr (hEntropy k))
  refine eventually_canonicalTerminalShortDensityError_cube_volumeThenDilute_of_width_lower ρ hρ v T q rate m n hm hn site
    cell w hw hw₁ P width hWidth hβ hCube hCutoff hSame hTemp hZ hQ ?_ ?_ hRate (fun s ↦ hRemove (P s))
  · intro k
    filter_upwards [hBath k] with u hu
    exact hu.mono fun b hb ↦ ⟨ENNReal.toReal_nonneg, hb, ENNReal.ofReal_toReal_le⟩
  · intro k
    refine tendsto_canonicalFixedCyclePartitionRatio_of_scaledPoisson Prod.snd (v ∘ Prod.fst) (T ∘ Prod.fst)
      (ρ ∘ Prod.fst) (mass ∘ Prod.fst) (cost k) (rate ∘ Prod.fst) (fun p ↦ hρ p.1) hβ k
      (tendsto_volumeThenDilute_densityVolume dilute ρ hρ) (hTemp.comp hFirst) hSides
      (hMass.comp hFirst) (hFirst.eventually hMass₀) (hRate.comp hFirst) (hPressure k)
      ((eventually_volumeThenDilute ρ).mpr hZ) (eventually_volumeThenDilute_cycle_fits dilute ρ hρ (k + 1))
      ((eventually_volumeThenDilute ρ).mpr (hIdealTop k)) (Eventually.of_forall fun _ ↦ le_rfl) ?_
    apply (eventually_volumeThenDilute ρ).mpr
    filter_upwards [hRemove (k + 1)] with u hu
    filter_upwards [hu, tendsto_atTop.mp (tendsto_canonicalParticleCount_thermodynamic (hρ u))
      ((k + 1 : ℕ) : ℝ)] with b hR hF
    exact hR (k + 1) (le_min (by exact_mod_cast hF) (by omega))

/-- Specialization to a convergent scaled width. -/
theorem eventually_canonicalTerminalShortDensityError_of_physicalCycleComparisons
    {ι σ : Type*} {dilute : Filter ι} {large : Filter σ}
    (ρ : ι → ℝ) (hρ : ∀ u, 0 < ρ u) (v : ι → Interaction) (T : ι → Temperature)
    (mass μ : ι → ℝ)
    (m n : σ → ι → Box → ℕ) (hm : ∀ s u b, 0 < m s u b) (hn : ∀ s u b, 0 < n s u b)
    (site : ∀ s u b, Fin 3 → Fin (m s u b)) (cell : ∀ s u b, Fin 3 → Fin (n s u b))
    (w : σ → ι → Box → ℝ) (hw : ∀ s u b, 0 ≤ w s u b) (hw₁ : ∀ s u b, w s u b < 1 / 2)
    (P : σ → ℕ) (width : σ → ℝ) (hWidth : ∀ s, 0 < width s) {β K : ℝ} (hβ : 0 < β) (hK : 0 ≤ K)
    (hCube : ∀ s, Tendsto (fun p : ι × Box ↦ torusTerminalCubeWidth p.2.side (m s p.1 p.2)
      (n s p.1 p.2) (w s p.1 p.2) / densityLength (ρ p.1)) (volumeThenDilute dilute ρ) (𝓝 (width s)))
    (hCutoff : Tendsto P large atTop) (hSame : Tendsto (fun s ↦ (P s : ℝ) / (width s) ^ 3) large (𝓝 0))
    (hTemp : Tendsto (fun u ↦ scaledInverseTemperature (ρ u) (T u)) dilute (𝓝 β))
    (hRange : Tendsto (fun u ↦ confinementRange (v u) / densityLength (ρ u)) dilute (𝓝 0))
    (hZ : ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), 0 < interactionPartitionFunction b (v u) (T u))
    (hBath : ∀ k, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u),
      0 < interactionPartitionFunction (b.withParticles (b.particles - (k + 1))) (v u) (T u))
    (hEntropy : ∀ k, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), ∀ j : Fin (b.particles - (k + 1)),
      klDiv (canonicalHalfIncrementLaw (b.withParticles (b.particles - (k + 1))) (v u) (T u) j)
        (freeHalfIncrementLaw ((T u).val⁻¹ / 2)) ≤ ENNReal.ofReal K)
    (hMass : Tendsto mass dilute (𝓝 0)) (hMass₀ : ∀ᶠ u in dilute, 0 ≤ mass u)
    (hIdealTop : ∀ k, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u),
      longProbe_idealMassivePartition b (T u) (mass u) (k + 1) ≠ ∞)
    (hPressure : ∀ k, Tendsto (fun p : ι × Box ↦
      (Real.log (longProbe_idealMassivePartition p.2 (T p.1) (mass p.1) (k + 1)).toReal +
        mass p.1 * p.2.particles - Real.log (interactionPartitionFunction p.2 (v p.1) (T p.1))) /
        (ρ p.1 * p.2.volume)) (volumeThenDilute dilute ρ) (𝓝 0))
    (hRate : Tendsto (fun u ↦ (T u).val⁻¹ * μ u) dilute (𝓝 0))
    (hSupport : ∀ M : ℕ, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), ∀ k ≤ min b.particles (2 * M),
      canonicalFreeEnergy b (v u) (T u) - μ u * k ≤
        canonicalFreeEnergy (b.withParticles (b.particles - k)) (v u) (T u)) :
    let thermal := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
    ∀ ε > (0 : ℝ), ∀ᶠ s in large, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u),
      canonicalTerminalShortDensityError b (v u) (T u)
        (torusTerminalCube b.side (site s u b) (w s u b) (cell s u b)) (P s) (ρ u) thermal < ε := by
  obtain ⟨hHalf, hLower, hSmall⟩ := terminalShortCycle_halfWidth P width hWidth _ hCube hSame
  exact eventually_canonicalTerminalShortDensityError_of_physicalCycleComparisons_of_width_lower
    ρ hρ v T mass μ m n hm hn site cell w hw hw₁ P (fun s ↦ width s / 2) hHalf hβ hK hLower hCutoff hSmall
    hTemp hRange hZ hBath hEntropy hMass hMass₀ hIdealTop hPressure hRate hSupport


end
end BoseEinstein
