import BoseEinstein.SparseFieldBoundedQuarterWideCaps
import BoseEinstein.SparseFieldHardSphereQuarterBalancedCaps
import BoseEinstein.ExchangeCoarseBoundedTiltedDensity

/-! Native auxiliary outputs control the exact bounded quarter field in every sector. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

/-- The bounded auxiliary outputs give the actual plateau pair readout and the
summed energy and reference-defect bound for the tested physical Gibbs wave. -/
def BoundedQuarterCoarseAuxiliary {b : Box} {a : BoundedRepulsion}
    (U : SectorSpectralTrial b (.bounded a)) (H : SideLength) (β K l₀ D E : ℝ)
    (m : ℕ) (u : ℝ) : Prop :=
  let d := torusMeshWidth b.side m
  let n := exchangeCoarseMeshSubdivision b.side m l₀
  let l := torusMeshWidth b.side (m * n)
  let base : Fin 3 → ℝ := fun _ ↦ (H.val - d) / 2
  ∀ (hn : 0 < n) (cells : Finset (Child m)), cells.Nonempty →
    ∃ auxiliary : Child m → FockSpectralTrial H (.bounded a),
      (∀ i ∈ cells, Summable (auxiliary i).weightedSectorEnergy) ∧
      (∑ i ∈ exchangeCoarseMeshRefinement hn cells,
        ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂U.exchangePositionMeasure) =
        ∑ i ∈ cells, (auxiliary i).localGridMultipleCountMean base l (localSubdivisionFinset n) ∧
      (∑ i ∈ cells, ((auxiliary i).localGridPairEnergyMean base l (localSubdivisionFinset n) +
          (auxiliary i).massiveReferenceDefect β u)) ≤
      D * (E + (cells.card : ℝ) * K + u * ∫ X,
        (localNumber (exchangeCoarseMeshEnlarged b.side cells K) X : ℝ) ∂U.exchangePositionMeasure)

set_option maxHeartbeats 2600000 in
/-- The bounded repulsive quarter field has a uniform density cap on common
translates of fixed healing-scale enlargements of a balanced list. -/
theorem exists_boundedQuarter_balanced_wideDensityCaps_of_auxiliaryDefect
    (profile : ℝ → ℝ) (hMeas : Measurable profile) (hNonneg : ∀ r, 0 ≤ profile r)
    {M₀ R₀ : ℝ} (hBound : ∀ r, ‖profile r‖ ≤ M₀) (hSupp : ∀ r, R₀ < r → profile r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, profile (positionDisplacementNorm x))
    (radius : ℝ) {β₀ D M R C ε₀ ν : ℝ} (hβ₀ : 0 < β₀) (hD : 0 ≤ D)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hε₀ : 0 ≤ ε₀) (hν : ν ≤ 1) :
    ∃ l₀ u₀ A : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < u₀ ∧ 0 ≤ A ∧
      ∀ (b : Box) (a : BoundedRepulsion) (H : SideLength) (T : Temperature)
        {n m : ℕ} [NeZero m] (_hn : 0 < n) (S : Finset (Child n)) {ε μ u K : ℝ},
      H.val = 24 * K → 0 < u → u ≤ u₀ → u ≤ (l₀ / 2) ^ 2 → u * R₀ ≤ l₀ / 4 →
      1 ≤ T.val⁻¹ → β₀ ≤ T.val⁻¹ / rescaledKineticCoefficient → 4 * K < b.side.val →
      1 ≤ K → K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 2 * K → u * K ^ 2 = 1 →
      0 ≤ μ → μ * K ^ 2 ≤ M → 0 ≤ ε → ε ≤ ε₀ → b.density ≤ R → torusMeshWidth b.side n ≤ K →
      LocalTorusComparisonProfile (.bounded a) profile u R₀ →
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b (.bounded a) T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) (.bounded a) T) →
      ∀ {I : Type*} [Fintype I] [Nonempty I] (reference : I → Torus b.side),
        (Pairwise fun i j ↦ 2 * torusMeshWidth b.side m < torusDistance b.side (reference i) (reference j)) →
      (S.card : ℝ) ≤ (Fintype.card I : ℝ) * C * (K / torusMeshWidth b.side n) ^ ν →
      let w := sparseProbeQuarterField b.side S ε
      let E := staticFieldSectorExcess b (.bounded a) T w (-1) μ
      (∀ (j : Fin (b.particles + 1)) (U : SectorSpectralTrial (b.withParticles j) (.bounded a)),
        0 < j.val →
        E j = U.energy - T.val * U.entropy - canonicalFreeEnergy b (.bounded a) T +
          μ * ((b.particles : ℝ) - j.val) →
        BoundedQuarterCoarseAuxiliary U H (T.val⁻¹ / rescaledKineticCoefficient) K l₀ D (E j) m u) →
      BoundedQuarterWideDensityCaps b a T S ε μ (radius * K) reference A := by
  obtain ⟨l₀, D', u₀, hl₀, hl₁, hD', hu₀, hCount⟩ :=
    exists_staticFieldCutOneBodyDensity_bounded_coarse_le_of_auxiliaryDefect
      profile hMeas hNonneg hBound hSupp hPos hβ₀ hD
  let e := ε₀ * R * C / 64 + 1
  obtain ⟨A, hA, hCap⟩ := exists_boundedQuarter_commonTranslateWideCap M radius hD' (e := e) (by positivity)
  refine ⟨l₀, u₀, A, hl₀, hl₁, hu₀, hA, ?_⟩
  intro b a H T n m _ hn S ε μ u K hH hu hu' hul hRange hβ hβ' hSide hK hWidth hWidth' hScale
    hμ hμK hε hε' hρ hrK hProfile hSupport I _ _ reference hSep hCard w E hAux
  have hScale' : u * K ^ 3 = K := by rw [pow_succ, ← mul_assoc, hScale, one_mul]
  have hh : (1 : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hCost := quarterFieldCost_le_coarseEnergy_of_balanced b T hn S hε hε' hν hR hC
    hK hh hrK hβ hρ hCard
  have hCoarse : BoundedQuarterCoarseMass b a T S ε μ u D' m := by
    exact hCount b a H T (sparseProbeQuarterField_measurable b.side S ε)
      (sparseProbeQuarterField_ae_continuousAt b.side S ε) (sparseProbeQuarterField_nonneg b.side S hε)
      (sparseProbeQuarterField_le b.side S hε) (-1) (Or.inr rfl) μ hSupport hH hu hu' hul hRange
      hβ' hK hWidth hWidth' hScale' hProfile hAux
  exact hCap b a T (boundedPartitionFunction_pos b a T) hn S hK hβ hSide hWidth hWidth' hu hScale
    hε hμ hμK hSupport reference hSep hCost hCoarse

end
end BoseEinstein
