import BoseEinstein.LocalNumberTailFockDefect
import BoseEinstein.LocalNumberTailFockGrid

/-!
# Uniform integrability of local particle numbers in dilute Fock trials
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- For a sequence of large boxes with vanishing dilute parameter, extensive massive
reference-defect and physical interaction estimates imply uniformly integrable local
number tails for the Fock spectral position laws. -/
theorem exists_uniform_fock_localNumberTailMean_of_dilute_defect (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ r, 0 ≤ f r) {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) {β₀ K : ℝ} (hβ₀ : 0 < β₀) (hK : 0 ≤ K)
    (L : ℕ → SideLength) (v : ℕ → Interaction) (s : ∀ n, FockSpectralTrial (L n) (v n))
    (u β mass : ℕ → ℝ) (hL : Tendsto (fun n ↦ (L n).val) atTop atTop) (hu : Tendsto u atTop (𝓝 0))
    (hData : ∀ᶠ n in atTop, 0 < u n ∧ β₀ ≤ β n ∧ 0 < mass n ∧
      LocalTorusComparisonProfile (v n) f (u n) R₀ ∧ Summable (s n).weightedSectorEnergy ∧
      (s n).massiveReferenceDefect (β n) (mass n) ≤ K * (u n * (L n).val ^ 3) ∧
      (s n).pairEnergyMean ≤ K * (u n * (L n).val ^ 3))
    (hInv : ∀ n, (s n).translationInvariantCellCounts) (a : Fin 3 → ℝ) {A : ℝ} (hA : 0 < A)
    (hLocal : ∀ᶠ n in atTop, localHalfOpenCube a A ⊆ localHalfOpenCube 0 (L n).val) :
    ∀ ε : ℝ, 0 < ε → ∃ cutoff : ℕ, ∀ n,
      (s n).localNumberTailMean (localTorusPositionLift (L n) ⁻¹' localHalfOpenCube a A) cutoff < ε := by
  obtain ⟨C, u₀, hC, hu₀, hDensity⟩ :=
    exists_localTorusMultipleGrid_fockSpectral_density_bound f hf hf₀ hM hSupp hPos hβ₀ hK
  apply exists_uniform_fock_localNumberTailMean_of_gridDensity L v s hInv a hA hLocal hC
  intro l hl hl₁
  have hRad : ∀ᶠ n in atTop, u n * R₀ < l / 2 := by
    have hh : Tendsto (fun n ↦ u n * R₀) atTop (𝓝 0) := by simpa only [zero_mul] using hu.mul_const R₀
    exact hh.eventually_lt_const (half_pos hl)
  have hCube (o : Fin 3 → ℝ) : localHalfOpenCube o l ⊆ localGridEnlargedCube o l := by
    intro x hx j hj
    have hh := hx j hj
    change o j ≤ x j ∧ x j < o j + l at hh
    change o j - 3 * l ≤ x j ∧ x j ≤ o j + 3 * l
    exact ⟨by linarith only [hh.1, hl.le], by linarith only [hh.2, hl.le]⟩
  filter_upwards [tendsto_atTop.1 hL 1, tendsto_atTop.1 hL (14 * l), hu.eventually_lt_const hu₀,
    hu.eventually_lt_const hl, hRad, hData] with n hUnit hLarge hSmall hMesh hSupport hSpec
  obtain ⟨hPositive, hBeta, hMass, hProfile, hEnergy, hDefect, hPair⟩ := hSpec
  obtain ⟨m, hm, hSize, hGrid⟩ := exists_localTorusGrid_packing (L n) hl hLarge
  let base : Fin 3 → ℝ := fun _ ↦ 3 * l
  let I := localSubdivisionFinset m
  have hFit : ∀ k ∈ I, localGridEnlargedCube (localGridOrigin base l k) l ⊆ localHalfOpenCube 0 (L n).val := by
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hk
    exact hGrid j
  refine ⟨base, m, hm, hSize, fun k ↦ (hCube _).trans (hGrid k), ?_⟩
  exact hDensity (L n) base I hUnit hl hl₁.le hPositive hSmall.le hMesh.le hSupport.le hBeta hMass hFit
    (v n) hProfile (s n) hEnergy hDefect
    (((s n).localGridPairEnergyMean_le_pairEnergyMean hEnergy base l I).trans hPair)

end
end BoseEinstein
