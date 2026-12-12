import BoseEinstein.ScatteringTrialSymmetricPositionSectors
import BoseEinstein.ScatteringTrialNormalizedSpatialPoisson
import BoseEinstein.TrialUpperMarkedTriples

/-!
# The actual Weyl measure agrees with flattened physical Poisson lists on invariant tests
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators
open private measure_sum_positionSectorSet from BoseEinstein.ScatteringTrialPositionGeneratorSectors
open private lintegral_scatteringPositionSector_diagonal_eq from BoseEinstein.ScatteringTrialSymmetricPositionSectors
open private measurable_scatteringTrialListFamily_of_lengths from BoseEinstein.ScatteringTrialOrderedLists

noncomputable section

private theorem lintegral_scatteringPositionPermutationSum {E I : Type*} [MeasurableSpace E]
    [Fintype I] [DecidableEq I] (μ : Measure (I → E)) {F : (I → E) → ℝ≥0∞} (hF : Measurable F)
    (hInv : ∀ (σ : Equiv.Perm I) X, F (X ∘ σ) = F X) :
    (∫⁻ X, F X ∂scatteringPositionPermutationSum μ) =
      (Fintype.card (Equiv.Perm I) : ℝ≥0∞) * ∫⁻ X, F X ∂μ := by
  rw [scatteringPositionPermutationSum, lintegral_finsetSum_measure]
  have he (σ : Equiv.Perm I) :
      (∫⁻ X, F X ∂μ.map (fun X ↦ X ∘ σ.symm)) = ∫⁻ X, F X ∂μ := by
    have hm : Measurable (fun X : I → E ↦ X ∘ σ.symm) :=
      measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (σ.symm i))
    rw [lintegral_map hF hm]
    exact lintegral_congr (hInv σ.symm)
  simp_rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem lintegral_sum_scatteringPositionSectors {E : Type*} [MeasurableSpace E]
    (μ : Measure (CoherentPositionConfiguration E))
    {F : CoherentPositionConfiguration E → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ X, F X ∂μ) = ∑' n, ∫⁻ X : Fin n → E, F ⟨n, X⟩ ∂scatteringPositionSector μ n := by
  conv_lhs => rw [← measure_sum_positionSectorSet μ]
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [← scatteringPositionSector_map μ n, lintegral_map hF (measurable_coherentPosition_mk n)]

/-- Equality of multiplicative generators determines the expectation of
every measurable position test invariant under permutations. -/
theorem lintegral_positionInvariant_eq_of_generating {E : Type*} [MeasurableSpace E]
    {μ ν : Measure (CoherentPositionConfiguration E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g : E → ℝ≥0∞, Measurable g → (∀ x, g x ≤ 1) →
      (∫⁻ X, ∏ i, g (X.2 i) ∂μ) = ∫⁻ X, ∏ i, g (X.2 i) ∂ν)
    {F : CoherentPositionConfiguration E → ℝ≥0∞} (hF : Measurable F)
    (hInv : ∀ n (σ : Equiv.Perm (Fin n)) (X : Fin n → E), F ⟨n, X ∘ σ⟩ = F ⟨n, X⟩) :
    (∫⁻ X, F X ∂μ) = ∫⁻ X, F X ∂ν := by
  rw [lintegral_sum_scatteringPositionSectors μ hF, lintegral_sum_scatteringPositionSectors ν hF]
  apply tsum_congr
  intro n
  let μn := scatteringPositionSector μ n
  let νn := scatteringPositionSector ν n
  let Fn (X : Fin n → E) := F ⟨n, X⟩
  let : IsFiniteMeasure μn := inferInstanceAs (IsFiniteMeasure (μ.comap _))
  let : IsFiniteMeasure νn := inferInstanceAs (IsFiniteMeasure (ν.comap _))
  have hn : Measurable Fn := hF.comp (measurable_coherentPosition_mk n)
  have he : scatteringPositionPermutationSum μn = scatteringPositionPermutationSum νn :=
    scatteringPositionPermutationSum_eq_of_diagonal (fun _ hg hg₁ ↦
      lintegral_scatteringPositionSector_diagonal_eq h n hg hg₁)
  have hI := congrArg (fun ξ : Measure (Fin n → E) ↦ ∫⁻ X, Fn X ∂ξ) he
  rw [lintegral_scatteringPositionPermutationSum μn hn (hInv n),
    lintegral_scatteringPositionPermutationSum νn hn (hInv n)] at hI
  have hne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm (Fin n)) ≠ 0)
  have htop : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  exact (ENNReal.mul_right_inj hne htop).mp hI

private theorem measurable_flattenScatteringTrialLists_fixed (L : SideLength) (n : ℕ) :
    Measurable (fun x : Fin n → ScatteringTrialOrderedList (Torus L) ↦ flattenScatteringTrialLists x) := by
  apply measurable_scatteringTrialListFamily_of_lengths
  intro k
  let P := Σ i : Fin n, Fin (k i)
  let N := Fintype.card P
  let e : Fin N ≃ P := (Fintype.equivFin P).symm
  let F (x : ∀ i : Fin n, Fin (k i) → Torus L) (j : Fin N) := x (e j).1 (e j).2
  have hF : Measurable F := measurable_pi_iff.mpr (fun j ↦
    (measurable_pi_apply (e j).2).comp (measurable_pi_apply (e j).1))
  exact (measurable_coherentPosition_mk N).comp hF

private theorem prod_flattenScatteringTrialLists {E : Type*} {n : ℕ}
    (g : E → ℝ≥0∞) (X : Fin n → ScatteringTrialOrderedList E) :
    (∏ i, g ((flattenScatteringTrialLists X).2 i)) = ∏ j, ∏ i, g ((X j).2 i) := by
  let I := ScatteringTrialParticleLabel Sigma.fst X
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let f (j : I) := g ((X j.1).2 j.2)
  change (∏ i, f (e i)) = _
  exact (Equiv.prod_comp e f).trans (Fintype.prod_sigma f)

/-- The actual displaced thermal position measure is the physical
loop-and-open-chain Poisson list law on all symmetric position tests. -/
theorem weylDisplacedThermalPosition_matches_spatialPoissonLists (L : SideLength)
    {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) :
    scatteringTrialPositionLawMatchesPoissonLists (weylDisplacedThermalPosition L hβ hm D)
      (scatteringSpatialListLaw L β m D) (scatteringSpatialListRate L β m D) := by
  let η := scatteringSpatialListLaw L β m D
  let rate := scatteringSpatialListRate L β m D
  let W := weylDisplacedThermalPosition L hβ hm D
  let : IsProbabilityMeasure η := isProbabilityMeasure_scatteringSpatialListLaw L hβ hm D
  let κ := scatteringTrialPoissonListMeasure η rate
  let flat (X : ScatteringTrialListFamily (ScatteringTrialOrderedList (Torus L))) :=
    flattenScatteringTrialLists X.2
  have hFlat : Measurable flat := measurable_deletionSigmaFamily
    (fun n ↦ measurable_flattenScatteringTrialLists_fixed L n)
  let Q := κ.map flat
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hFlat.aemeasurable).mpr inferInstance
  have hLaw (g : Torus L → ℝ≥0∞) (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
      (∫⁻ X, ∏ i, g (X.2 i) ∂W) = ∫⁻ X, ∏ i, g (X.2 i) ∂Q := by
    let G (X : CoherentPositionConfiguration (Torus L)) := ∏ i, g (X.2 i)
    have hG : Measurable G := by
      apply measurable_coherentPosition_of_sectors
      intro n
      change Measurable (fun X : Fin n → Torus L ↦ ∏ i, g (X i))
      exact Finset.measurable_fun_prod _ (fun i _ ↦ hg.comp (measurable_pi_apply i))
    change _ = ∫⁻ X, G X ∂κ.map flat
    rw [lintegral_map hG hFlat]
    have hList := lintegral_scatteringTrialPoissonListMeasure η rate
      (f := fun X ↦ G (flat X)) (hG.comp hFlat)
    change (∫⁻ X, G (flat X) ∂κ) = _ at hList
    rw [hList, lintegral_weylDisplacedThermalPosition_eq_spatialPoissonListExpectation L hβ hm hD hg hg₁]
    unfold scatteringTrialPoissonListExpectation
    apply tsum_congr
    intro n
    congr 1
    apply lintegral_congr
    intro X
    exact (prod_flattenScatteringTrialLists g X).symm
  intro F hF hInv
  rw [lintegral_positionInvariant_eq_of_generating hLaw hF hInv]
  change (∫⁻ x, F x ∂κ.map flat) = _
  rw [lintegral_map hF hFlat]
  exact lintegral_scatteringTrialPoissonListMeasure η rate (f := fun X ↦ F (flat X)) (hF.comp hFlat)

end
end BoseEinstein

