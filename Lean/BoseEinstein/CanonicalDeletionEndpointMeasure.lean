import BoseEinstein.CanonicalDeletionEndpointAffinity
import BoseEinstein.CrossSiteKernel

/-!
# Endpoint integration on terminal cubes

The kernel comparison on probability measures over terminal cubes gives a
lower bound on the corresponding rectangle of the original product measure.
-/

namespace BoseEinstein

open MeasureTheory Filter Set Function
open scoped ENNReal

noncomputable section

/-- The conditional endpoint law for a given terminal cube. -/
def terminalEndpointMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) (I : Set X) :
    Measure X :=
  (μ I)⁻¹ • μ.restrict I

theorem isProbabilityMeasure_terminalEndpointMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {I : Set X} (hI : μ I ≠ 0) :
    IsProbabilityMeasure (terminalEndpointMeasure μ I) := by
  constructor
  rw [terminalEndpointMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hI (measure_ne_top _ _)]

private theorem lintegral_terminalEndpointMeasure_mul {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {I : Set X} {J : Set Y}
    (hI : μ I ≠ 0) (hJ : ν J ≠ 0) (K : X × Y → ℝ≥0∞) :
    (μ I * ν J) * (∫⁻ p, K p ∂(terminalEndpointMeasure μ I).prod (terminalEndpointMeasure ν J)) =
      ∫⁻ p in I ×ˢ J, K p ∂μ.prod ν := by
  rw [terminalEndpointMeasure, terminalEndpointMeasure, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, Measure.prod_restrict, lintegral_smul_measure,
    smul_eq_mul]
  calc
    _ = (μ I * (μ I)⁻¹) * (ν J * (ν J)⁻¹) * (∫⁻ p in I ×ˢ J, K p ∂μ.prod ν) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hI (measure_ne_top _ _),
      ENNReal.mul_inv_cancel hJ (measure_ne_top _ _), one_mul, one_mul]

/-- The endpoint-mass form of equation `eq:aff`. A bound on the affinity
of the two terminal deletion densities gives a lower bound on the open
kernel integrated on their endpoint rectangle. -/
theorem terminalKernelMass_ge_of_deletionAffinity {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (common : Measure Ω) [SFinite common] (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {I : Set X} {J : Set Y}
    (hI : μ I ≠ 0) (hJ : ν J ≠ 0)
    (f : Ω → X → ℝ) (g : Ω → Y → ℝ) (K : X × Y → ℝ≥0∞) {D a : ℝ} (hD : 0 < D) :
    let μI := terminalEndpointMeasure μ I
    let νJ := terminalEndpointMeasure ν J
    (∀ ω, Integrable (f ω) μI) → (∀ ω, Integrable (g ω) νJ) →
    (∀ ω x, 0 ≤ f ω x) → (∀ ω y, 0 ≤ g ω y) →
    (∀ ω, ∀ᵐ x ∂μI, f ω x ≤ D * (∫ y, f ω y ∂μI)) →
    (∀ ω, ∀ᵐ y ∂νJ, g ω y ≤ D * (∫ x, g ω x ∂νJ)) →
    Integrable (fun p : Ω × (X × Y) ↦ Real.sqrt (f p.1 p.2.1 * g p.1 p.2.2))
      (common.prod (μI.prod νJ)) →
    Integrable (fun ω ↦ Real.sqrt ((∫ x, f ω x ∂μI) * (∫ y, g ω y ∂νJ))) common →
    (∀ᵐ p ∂μI.prod νJ, ENNReal.ofReal (∫ ω, Real.sqrt (f ω p.1 * g ω p.2) ∂common) ≤ K p) →
    a ≤ densityAffinity common (fun ω ↦ ∫ x, f ω x ∂μI) (fun ω ↦ ∫ y, g ω y ∂νJ) →
    ENNReal.ofReal (a / D) * (μ I * ν J) ≤ ∫⁻ p in I ×ˢ J, K p ∂μ.prod ν := by
  intro μI νJ hf hg hf₀ hg₀ hfB hgB hProduct hAffinity hLower ha
  let _ : IsProbabilityMeasure μI := isProbabilityMeasure_terminalEndpointMeasure μ hI
  let _ : IsProbabilityMeasure νJ := isProbabilityMeasure_terminalEndpointMeasure ν hJ
  have h := ofReal_affinity_div_le_lintegral_openKernel common μI νJ f g K hD hf hg hf₀ hg₀
    hfB hgB hProduct hAffinity hLower
  calc
    _ = (μ I * ν J) * ENNReal.ofReal (a / D) := mul_comm _ _
    _ ≤ (μ I * ν J) * (∫⁻ p, K p ∂μI.prod νJ) := by
      gcongr
      exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ha hD.le)).trans h
    _ = _ := lintegral_terminalEndpointMeasure_mul μ ν hI hJ K

/-- Bounds on all terminal pairs tile the lower bound on the full
retained rectangle of two distinct sites. -/
theorem kernelMass_ge_of_terminalPartition {I J X Y : Type*}
    [Fintype I] [Fintype J] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (K : X × Y → ℝ≥0∞) (c : ℝ≥0∞)
    (U : I → Set X) (V : J → Set Y) (hU : ∀ i, MeasurableSet (U i))
    (hV : ∀ j, MeasurableSet (V j)) (hUD : Pairwise (Disjoint on U))
    (hVD : Pairwise (Disjoint on V))
    (hLower : ∀ i j, c * (μ (U i) * ν (V j)) ≤
      ∫⁻ p in U i ×ˢ V j, K p ∂μ.prod ν) :
    c * (μ (⋃ i, U i) * ν (⋃ j, V j)) ≤
      ∫⁻ p in (⋃ i, U i) ×ˢ (⋃ j, V j), K p ∂μ.prod ν := by
  classical
  let R (q : I × J) := U q.1 ×ˢ V q.2
  have hR (q : I × J) : MeasurableSet (R q) := (hU q.1).prod (hV q.2)
  have hRD : Pairwise (Disjoint on R) := by
    intro q r hqr
    apply Set.disjoint_left.mpr
    intro p hp hq
    have hp' : p.1 ∈ U q.1 ∧ p.2 ∈ V q.2 := hp
    have hq' : p.1 ∈ U r.1 ∧ p.2 ∈ V r.2 := hq
    have h₁ : q.1 = r.1 := by
      by_contra h
      exact Set.disjoint_left.mp (hUD h) hp'.1 hq'.1
    have h₂ : q.2 = r.2 := by
      by_contra h
      exact Set.disjoint_left.mp (hVD h) hp'.2 hq'.2
    exact hqr (Prod.ext h₁ h₂)
  have hUnion : (⋃ q, R q) = (⋃ i, U i) ×ˢ (⋃ j, V j) := by
    ext p
    simp only [R, mem_iUnion, mem_prod]
    constructor
    · rintro ⟨q, h₁, h₂⟩
      exact ⟨⟨q.1, h₁⟩, ⟨q.2, h₂⟩⟩
    · rintro ⟨⟨i, h₁⟩, ⟨j, h₂⟩⟩
      exact ⟨(i, j), h₁, h₂⟩
  calc
    _ = (∑ i, c * μ (U i)) * (∑ j, ν (V j)) := by
      rw [measure_iUnion hUD hU, measure_iUnion hVD hV, tsum_fintype, tsum_fintype,
        ← Finset.mul_sum, mul_assoc]
    _ = ∑ q : I × J, c * (μ (U q.1) * ν (V q.2)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp_rw [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ q : I × J, ∫⁻ p in R q, K p ∂μ.prod ν :=
      Finset.sum_le_sum (fun q _ ↦ hLower q.1 q.2)
    _ = _ := by rw [← hUnion, lintegral_iUnion hR hRD, tsum_fintype]

/-- When every retained site has the same mass, omitting the same-site
pairs leaves exactly one minus the reciprocal number of sites as a fraction
of the retained endpoint rectangle. -/
theorem crossSiteKernel_lintegral_ge_of_equalSiteMass {I X : Type*} [Fintype I]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (Q : I → Set X) (hQ : ∀ i, MeasurableSet (Q i)) (hD : Pairwise (Disjoint on Q))
    (K : X × X → ℝ≥0∞) {c a : ℝ} (hc : 0 ≤ c) (hCard : 0 < Fintype.card I)
    (hMass : ∀ i, (μ (Q i)).toReal = a / (Fintype.card I : ℝ))
    (hLower : ∀ i j, i ≠ j → ENNReal.ofReal c * (μ (Q i) * μ (Q j)) ≤
      ∫⁻ p in Q i ×ˢ Q j, K p ∂μ.prod μ) :
    ENNReal.ofReal (c * (a ^ 2 * (1 - 1 / (Fintype.card I : ℝ)))) ≤
      ∫⁻ p, K p ∂μ.prod μ := by
  classical
  let N : ℝ := Fintype.card I
  let mass (i : I) := (μ (Q i)).toReal
  have hN : 0 < N := Nat.cast_pos.mpr hCard
  have hSum : (∑ i, mass i) = a := by
    simp only [mass, hMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ a hN.ne'
  have hSq : (∑ i, (mass i) ^ 2) = a ^ 2 / N := by
    simp only [mass, hMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change N * (a / N) ^ 2 = a ^ 2 / N
    field_simp [hN.ne']
  have hCross : (∑ p : CrossSitePair I, mass p.val.1 * mass p.val.2) =
      a ^ 2 * (1 - 1 / N) := by
    have h := sum_crossSitePair_eq mass
    rw [hSum, hSq] at h
    calc
      _ = a ^ 2 - a ^ 2 / N := eq_sub_of_add_eq h
      _ = _ := by ring
  have hMass₀ (i : I) : 0 ≤ mass i := ENNReal.toReal_nonneg
  change ENNReal.ofReal (c * (a ^ 2 * (1 - 1 / N))) ≤ _
  rw [← hCross, ENNReal.ofReal_mul hc,
    ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ mul_nonneg (hMass₀ _) (hMass₀ _))]
  simp_rw [ENNReal.ofReal_mul (hMass₀ _), mass, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact crossSiteKernel_lintegral_ge μ Q hQ hD K _ hLower

end
end BoseEinstein
