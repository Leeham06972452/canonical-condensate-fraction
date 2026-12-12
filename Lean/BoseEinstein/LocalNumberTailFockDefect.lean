import BoseEinstein.LocalNumberTailDensity
import BoseEinstein.LocalTorusSpectralDefectBound

/-!
# Fixed-mesh occupation density of dilute Fock spectral trials
-/

namespace BoseEinstein

open MeasureTheory

noncomputable section

/-- The massive reference defect and the grid interaction at scale `u V` imply the
Section 4.2 bound, uniformly in the mesh size. -/
theorem exists_localTorusMultipleGrid_fockSpectral_density_bound (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ r, 0 ≤ f r) {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) {β₀ a : ℝ} (hβ₀ : 0 < β₀) (ha : 0 ≤ a) :
    ∃ E u₀ : ℝ, 0 ≤ E ∧ 0 < u₀ ∧
      ∀ (L : SideLength) (base : Fin 3 → ℝ) (I : Finset (Fin 3 → ℤ)) {l u β m : ℝ},
      1 ≤ L.val → 0 < l → l ≤ 1 → 0 < u → u ≤ u₀ → u ≤ l → u * R₀ ≤ l / 2 → β₀ ≤ β → 0 < m →
      (∀ k ∈ I, localGridEnlargedCube (localGridOrigin base l k) l ⊆ localHalfOpenCube 0 L.val) →
      ∀ (v : Interaction), LocalTorusComparisonProfile v f u R₀ →
      ∀ s : FockSpectralTrial L v, Summable s.weightedSectorEnergy →
      s.massiveReferenceDefect β m ≤ a * (u * L.val ^ 3) →
      s.localGridPairEnergyMean base l I ≤ a * (u * L.val ^ 3) →
      s.localGridMultipleCountMean base l I ≤ (E * l ^ 2) * L.val ^ 3 := by
  obtain ⟨A, B, C, D, D₀, D₁, D₂, u₀, hA, hB, hC, hD, hD₀, hD₁, hD₂, hu₀, hGrid⟩ :=
    exists_localTorusMultipleGrid_fockSpectral_defect_bound f hf hf₀ hM hSupp hPos hβ₀
  let c₀ := D₀ + a * lowMomentumTiltDiluteBound 0
  let c₁ := D₁ + a * lowMomentumTiltDiluteBound 1
  let c₂ := D₂ + a * lowMomentumTiltDiluteBound 2
  let E := A * a + B * (a + D) + C * (c₀ + c₁ + c₂)
  have hc₀ : 0 ≤ c₀ := add_nonneg hD₀.le (mul_nonneg ha (lowMomentumTiltDiluteBound_nonneg _))
  have hc₁ : 0 ≤ c₁ := add_nonneg hD₁.le (mul_nonneg ha (lowMomentumTiltDiluteBound_nonneg _))
  have hc₂ : 0 ≤ c₂ := add_nonneg hD₂.le (mul_nonneg ha (lowMomentumTiltDiluteBound_nonneg _))
  have hE : 0 ≤ E := add_nonneg (add_nonneg (mul_nonneg hA ha) (mul_nonneg hB (add_nonneg ha hD.le)))
    (mul_nonneg hC (add_nonneg (add_nonneg hc₀ hc₁) hc₂))
  refine ⟨E, min u₀ 1, hE, lt_min hu₀ zero_lt_one, ?_⟩
  intro L base I l u β m hL hl hl₁ hu hu' hul hRad hβ hm hFit v hProfile s hSE hR hU
  let V := L.val ^ 3
  let R := s.massiveReferenceDefect β m
  let moment (j : ℕ) (D' : ℝ) := D' * V + (lowMomentumTiltCoefficient (-Real.log u) j)⁻¹ * R
  have hV : 0 ≤ V := pow_nonneg L.property.le _
  have hu₁ : u ≤ 1 := hu'.trans (min_le_right _ _)
  have huSq : u ^ 2 ≤ u := by
    simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hu₁ hu.le
  have hK : R + D * u ^ 2 * V ≤ (a + D) * (u * V) := calc
    _ ≤ a * (u * V) + D * u ^ 2 * V := add_le_add hR le_rfl
    _ ≤ a * (u * V) + D * u * V := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left huSq hD.le) hV)
    _ = _ := by ring
  have hh := hGrid L base I hL hl hu (hu'.trans (min_le_left _ _)) hul hRad hβ hm hFit v hProfile s hSE
  exact localMultipleCount_le_density_of_scaled_energies hl hl₁ hu hV hA hB hC ha
    (add_nonneg ha hD.le) hc₁ hc₂ hU hK
    (show moment 0 D₀ ≤ c₀ * V from lowMomentum_defectMoment_le_volume hu hu₁ hV ha hR 0)
    (show moment 1 D₁ ≤ c₁ * V from lowMomentum_defectMoment_le_volume hu hu₁ hV ha hR 1)
    (show moment 2 D₂ ≤ c₂ * V from lowMomentum_defectMoment_le_volume hu hu₁ hV ha hR 2)
    (hh.trans_eq (by dsimp only [moment, V, R]; ring))

end
end BoseEinstein
