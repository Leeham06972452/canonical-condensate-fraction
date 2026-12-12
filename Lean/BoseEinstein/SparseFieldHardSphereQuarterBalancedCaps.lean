import BoseEinstein.SparseFieldHardSphereQuarterCoarseMass
import BoseEinstein.SparseFieldQuarterWeightedEnergy

/-! The all-sector caps on balanced physical quarter lists with comparison outputs. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere
open scoped ENNReal

open private quarterField_scaledCost_le from BoseEinstein.SparseFieldQuarterWeightedEnergy

noncomputable section

/-- A balanced list controls the exact quarter-field cost by its number of
coarse cubes times the healing length. -/
theorem quarterFieldCost_le_coarseEnergy_of_balanced
    (b : Box) (T : Temperature) {n : ℕ} (hn : 0 < n) (S : Finset (Child n))
    {ε ε₀ K h ν D C : ℝ} (hε : 0 ≤ ε) (hε₀ : ε ≤ ε₀) (hν : ν ≤ 1)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hK : 1 ≤ K) (hh : 1 ≤ h)
    (hR : torusMeshWidth b.side n ≤ K) (hT : 1 ≤ T.val⁻¹)
    (hDensity : b.density ≤ D)
    (hCard : (S.card : ℝ) ≤ h * C * (K / torusMeshWidth b.side n) ^ ν) :
    ε * b.density * (S.card : ℝ) * torusMeshWidth b.side n / 64 + T.val * Real.exp (-1) ≤
      (ε₀ * D * C / 64 + 1) * h * K := by
  let r := torusMeshWidth b.side n
  have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr hn)
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hh' : 0 < h := zero_lt_one.trans_le hh
  have hp := mul_pos hh' hK'
  have hUnit : (r / K) ^ (1 - ν) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hr.le hK'.le) ((div_le_one₀ hK').2 hR) (sub_nonneg.mpr hν)
  have hField := quarterField_scaledCost_le b S hε hD hK' hh' hr hDensity hCard
  have hField' : ε * b.density * (S.card : ℝ) * r / 64 ≤ (ε₀ * D * C / 64) * (h * K) := by
    apply (div_le_iff₀ hp).1
    refine hField.trans ((mul_le_of_le_one_right (by positivity) hUnit).trans ?_)
    gcongr
  have hT' : T.val ≤ 1 := by
    rw [← one_div] at hT
    simpa only [one_mul] using (le_div_iff₀ T.property).1 hT
  have hTemp : T.val * Real.exp (-1) ≤ 1 * (h * K) :=
    (mul_le_of_le_one_right T.property.le (Real.exp_le_one_iff.mpr (by norm_num))).trans
      (hT'.trans (by rw [one_mul]; exact one_le_mul_of_one_le_of_one_le hh hK))
  exact (add_le_add hField' hTemp).trans_eq (by ring)

/-- The two native readouts of the same physical density cap over common shifts
of the coarse reference centers. -/
def SparseProbeQuarterDensityCaps (b : Box) (a : SideLength) (T : Temperature)
    {n : ℕ} (S : Finset (Child n)) (ε μ : ℝ) (m : ℕ)
    {I : Type*} [Fintype I] (reference : I → Torus b.side) (A : ℝ) : Prop :=
  let v := Interaction.hardSphere a
  let w := sparseProbeQuarterField b.side S ε
  let q := staticFieldSectorWeight b v T w (-1) μ
  let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q j) *
    canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T w (-1) x
  (∀ j (center : I → Torus b.side),
    (∀ i, torusDistance b.side (reference i) (center i) ≤ 3 * torusMeshWidth b.side m) →
    ∀ᵐ z ∂(volume : Measure (Torus b.side)), (∑ i, ρ j (z + center i)) ≤
      (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal A) ∧
  (∀ j (probe : I → Set (Torus b.side)) (z : Torus b.side),
    (∀ i, MeasurableSet (probe i)) →
    (∀ i x, x ∈ probe i → torusDistance b.side (z + reference i) x ≤ 3 * torusMeshWidth b.side m) →
    (∑ i, essSup (ρ j) ((volume : Measure (Torus b.side)).restrict (probe i))) ≤
      (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal A)

set_option maxHeartbeats 2600000 in
/-- The uniform hard-sphere cap for the actual quarter field of a balanced witness.
The finite local comparison exchange is the energetic input. -/
theorem exists_hardSphereQuarter_balanced_densityCaps_of_comparisonAuxiliary
    {β₀ D M R C ε₀ ν : ℝ} (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hε₀ : 0 ≤ ε₀) (hν : ν ≤ 1) :
    ∃ l₀ u₀ A : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < u₀ ∧ 0 ≤ A ∧
      ∀ (b : Box) (a H : SideLength) (T : Temperature)
        (_hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
        {n m : ℕ} [NeZero m] (_hn : 0 < n) (S : Finset (Child n)) {ε μ u K : ℝ}
        (_hH : H.val = 24 * K) (hu : 0 < u),
      u ≤ u₀ → u ≤ (l₀ / 2) ^ 2 → u / 2 ≤ l₀ / 4 → u ≤ a.val →
      1 ≤ T.val⁻¹ → β₀ ≤ T.val⁻¹ / rescaledKineticCoefficient → 4 * K < b.side.val →
      1 ≤ K → K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 2 * K → u * K ^ 2 = 1 →
      0 ≤ μ → μ * K ^ 2 ≤ M → 0 ≤ ε → ε ≤ ε₀ →
      b.density ≤ R → torusMeshWidth b.side n ≤ K →
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) →
      ∀ {I : Type*} [Fintype I] [Nonempty I] (reference : I → Torus b.side),
        (Pairwise fun i j ↦ 2 * torusMeshWidth b.side m < torusDistance b.side (reference i) (reference j)) →
      (S.card : ℝ) ≤ (Fintype.card I : ℝ) * C * (K / torusMeshWidth b.side n) ^ ν →
      let w := sparseProbeQuarterField b.side S ε
      let E := staticFieldSectorExcess b (.hardSphere a) T w (-1) μ
      (∀ (j : Fin (b.particles + 1)) (U : SectorSpectralTrial (b.withParticles j) (.hardSphere a)),
        0 < j.val →
        E j = U.energy - T.val * U.entropy - canonicalFreeEnergy b (.hardSphere a) T +
          μ * ((b.particles : ℝ) - j.val) →
        HardSphereCoarseComparisonAuxiliary U H (T.val⁻¹ / rescaledKineticCoefficient) K l₀ D (E j) m hu) →
      SparseProbeQuarterDensityCaps b a T S ε μ m reference A := by
  obtain ⟨l₀, D', u₀, hl₀, hl₁, hD', hu₀, hCount⟩ :=
    exists_sparseProbeQuarterCoarseMass_of_comparisonAuxiliary hβ₀ hD
  let e := ε₀ * R * C / 64 + 1
  obtain ⟨A, hA, hCap⟩ := exists_hardSphereQuarter_commonTranslateCap M hM hD' (e := e) (by positivity)
  refine ⟨l₀, u₀, A, hl₀, hl₁, hu₀, hA, ?_⟩
  intro b a H T hZ n m _ hn S ε μ u K hH hu hu' hul hRad ha hβ hβ' hSide hK hWidth hWidth' hScale
    hμ hμK hε hε' hρ hRadK hSupport I _ _ reference hSep hCard w E hAux
  have hScale' : u * K ^ 3 = K := by rw [pow_succ, ← mul_assoc, hScale, one_mul]
  have hh : (1 : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hCost := quarterFieldCost_le_coarseEnergy_of_balanced b T hn S hε hε' hν hR hC
    hK hh hRadK hβ hρ hCard
  exact hCap b a T hZ hn S hK hβ hSide hWidth hWidth' hu hScale hε hμ hμK hSupport
    reference hSep hCost
    (hCount b a H T hZ S hε hH hu hu' hul hRad ha hβ' hK hWidth hWidth' hScale' hSupport hAux)

end
end BoseEinstein
