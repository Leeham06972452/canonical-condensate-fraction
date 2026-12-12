import BoseEinstein.ExchangeCoarseWeightedMultiple
import BoseEinstein.ExchangeCoarseTranslatedReadout

/-! Microscopic multiple occupancy on arbitrary common translates of a healing grid. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical

noncomputable section

/-- Exact comparison outputs in translated physical coordinates. The
distribution in the plateau identity is the original position law. -/
def ExchangeCoarseTranslatedAuxiliary (L H : SideLength) {m : ℕ} {ι : Type*} [Fintype ι]
    (ν : Measure (ι → Torus L)) (v : Interaction) (K E β u nominal D : ℝ)
    (z : Torus L) (s : Finset (Child m)) (hn : 0 < exchangeCoarseMeshSubdivision L m nominal) : Prop :=
  let d := torusMeshWidth L m
  let n := exchangeCoarseMeshSubdivision L m nominal
  let l := torusMeshWidth L (m * n)
  let base : Fin 3 → ℝ := fun _ ↦ (H.val - d) / 2
  ∃ auxiliary : Child m → FockSpectralTrial H v,
    (∀ i ∈ s, Summable (auxiliary i).weightedSectorEnergy) ∧
    (∑ i ∈ exchangeCoarseMeshRefinement hn s,
      ∫ X, (localMultipleCount (exchangeCoarseTranslatedRegion L z (torusMeshCell L i)) X : ℝ) ∂ν) =
      ∑ i ∈ s, (auxiliary i).localGridMultipleCountMean base l (localSubdivisionFinset n) ∧
    (∑ i ∈ s, ((auxiliary i).localGridPairEnergyMean base l (localSubdivisionFinset n) +
        (auxiliary i).massiveReferenceDefect β u)) ≤
      D * (E + (s.card : ℝ) * K + u * ∫ X,
        (localNumber (exchangeCoarseTranslatedRegion L z (exchangeCoarseMeshEnlarged L s K)) X : ℝ) ∂ν)

set_option maxHeartbeats 1700000 in
/-- The microscopic bound holds with the same constant for every translation.
The assumed coarse bound covers any cell union on that translated mesh. -/
theorem exists_exchangeCoarse_translatedWeightedMultiple_le_of_auxiliaryEnergy
    (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ r, 0 ≤ f r)
    {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x))
    {β₀ D Dcoarse e : ℝ} (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hDcoarse : 0 ≤ Dcoarse) (he : 0 ≤ e) :
    ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧
      ∀ (L H : SideLength) {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
        (ν : Measure (ι → Torus L)) [IsProbabilityMeasure ν] (v : Interaction) {u K E β q nominal : ℝ},
      H.val = 24 * K → 0 < u → u ≤ u₀ → u ≤ (nominal / 2) ^ 2 →
      u * R₀ ≤ nominal / 4 → β₀ ≤ β →
      1 ≤ K → K ≤ torusMeshWidth L m → torusMeshWidth L m ≤ 2 * K →
      u * K ^ 3 = K → 0 ≤ E → 0 ≤ q → q ≤ 1 → 0 < nominal → nominal ≤ 1 →
      LocalTorusComparisonProfile v f u R₀ →
      ∀ (z : Torus L) (s : Finset (Child m)) (hn : 0 < exchangeCoarseMeshSubdivision L m nominal),
      q * E ≤ e * (s.card : ℝ) * K →
      (∀ c : Finset (Child m),
        q * (∫ X, (localNumber (exchangeCoarseTranslatedRegion L z (exchangeCoarseMeshRegion L c)) X : ℝ) ∂ν) ≤
          Dcoarse * ((c.card : ℝ) * torusMeshWidth L m ^ 3 + q * E / u)) →
      ExchangeCoarseTranslatedAuxiliary L H ν v K E β u nominal D z s hn →
      q * (∑ i ∈ exchangeCoarseMeshRefinement hn s,
        ∫ X, (localMultipleCount (exchangeCoarseTranslatedRegion L z (torusMeshCell L i)) X : ℝ) ∂ν) ≤
        C * nominal ^ 2 * ((s.card : ℝ) * K ^ 3) := by
  obtain ⟨C, u₀, hC, hu₀, hMicro⟩ := exists_exchangeCoarse_meshWeightedMultiple_le_of_auxiliaryEnergy
    f hf hf₀ hM hSupp hPos hβ₀ hD (Dcoarse := 2752 * Dcoarse) (by positivity) he
  refine ⟨C, u₀, hC, hu₀, ?_⟩
  intro L H m _ ι _ ν _ v u K E β q l hH hu hU hSmall hRange hβ hK hWidth hWidth' hScale hE hq hq₁
    hl hl₁ hProfile z s hn hBudget hCoarse hAux
  let μ := exchangeCoarseChartMeasure L z ν
  have hReadout : ∀ i : Child (m * exchangeCoarseMeshSubdivision L m l),
      (∫ X, (localMultipleCount (torusMeshCell L i) X : ℝ) ∂μ) =
      ∫ X, (localMultipleCount (exchangeCoarseTranslatedRegion L z (torusMeshCell L i)) X : ℝ) ∂ν :=
    fun i ↦ integral_exchangeCoarseChartMeasure_localMultipleCount L z ν (measurableSet_torusMeshCell L i)
  have hCount : (∫ X, (localNumber (exchangeCoarseMeshEnlarged L s K) X : ℝ) ∂μ) =
      ∫ X, (localNumber (exchangeCoarseTranslatedRegion L z (exchangeCoarseMeshEnlarged L s K)) X : ℝ) ∂ν :=
    integral_exchangeCoarseChartMeasure_localNumber L z ν (measurableSet_exchangeCoarseMeshEnlarged L s K)
  have hMass := exchangeCoarse_weightedEnlarged_le_of_coarse L ν z s (zero_lt_one.trans_le hK)
    hWidth hWidth' hu hq hE hDcoarse hCoarse
  rw [← hCount] at hMass
  have h := hMicro L H μ v hH hu hU hSmall hRange hβ hK hWidth hWidth' hScale hE hq hq₁
    hl hl₁ hProfile s hn hBudget hMass
  dsimp only at h
  simp_rw [hReadout, hCount] at h
  exact h hAux

open private halfGridOffset from BoseEinstein.CanonicalCloseShiftedChildMesh in
/-- Each exact half-shifted cell is one of the translated physical cells. -/
theorem halfShiftedTorusMeshCell_eq_exchangeCoarseTranslatedRegion
    (L : SideLength) {m : ℕ} (s : Fin 3 → Bool) (i : Child m) :
    halfShiftedTorusMeshCell L s i =
      exchangeCoarseTranslatedRegion L
        (fun j ↦ (halfGridOffset (torusMeshWidth L m) (s j) : AddCircle L.val)) (torusMeshCell L i) := rfl

/-- The eight half shifts cost only the sum of their coarse cover sizes,
even when different shifts use different selected parent cells. -/
theorem exchangeCoarse_sum_halfShiftedMultiple_le_of_refinement
    (L : SideLength) {m n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι]
    (ν : Measure (ι → Torus L)) (I : Finset ((Fin 3 → Bool) × Child (m * n)))
    (parent : (Fin 3 → Bool) → Finset (Child m))
    (hParent : ∀ i ∈ I, shiftedMeshParent hn i.2 ∈ parent i.1)
    {q C l K : ℝ} (hq : 0 ≤ q)
    (hMicro : ∀ d : Fin 3 → Bool,
      q * (∑ i ∈ exchangeCoarseMeshRefinement hn (parent d),
        ∫ X, (localMultipleCount (halfShiftedTorusMeshCell L d i) X : ℝ) ∂ν) ≤
        C * l ^ 2 * ((parent d).card : ℝ) * K ^ 3) :
    q * (∑ i ∈ I, ∫ X, (localMultipleCount (halfShiftedTorusMeshCell L i.1 i.2) X : ℝ) ∂ν) ≤
      C * l ^ 2 * (∑ d : Fin 3 → Bool, ((parent d).card : ℝ)) * K ^ 3 := by
  let test (d : Fin 3 → Bool) (i : Child (m * n)) :=
    ∫ X, (localMultipleCount (halfShiftedTorusMeshCell L d i) X : ℝ) ∂ν
  let S (d : Fin 3 → Bool) := I.filter fun i ↦ i.1 = d
  have hGroup (d : Fin 3 → Bool) : (∑ i ∈ S d, test i.1 i.2) ≤
      ∑ i ∈ exchangeCoarseMeshRefinement hn (parent d), test d i := by
    have hFix : (∑ i ∈ S d, test i.1 i.2) = ∑ i ∈ S d, test d i.2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    have hInj : Set.InjOn Prod.snd (↑(S d) : Set ((Fin 3 → Bool) × Child (m * n))) := by
      intro i hi j hj he
      exact Prod.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) he
    have hCover : (S d).image Prod.snd ⊆ exchangeCoarseMeshRefinement hn (parent d) := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have h := hParent j (Finset.mem_filter.mp hj).1
      rw [(Finset.mem_filter.mp hj).2] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [hFix, ← Finset.sum_image hInj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hCover (fun _ _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
  change q * (∑ i ∈ I, test i.1 i.2) ≤ _
  rw [← Finset.sum_fiberwise I Prod.fst (fun i ↦ test i.1 i.2), Finset.mul_sum]
  calc
    _ ≤ ∑ d : Fin 3 → Bool, C * l ^ 2 * ((parent d).card : ℝ) * K ^ 3 :=
      Finset.sum_le_sum (fun d _ ↦ (mul_le_mul_of_nonneg_left (hGroup d) hq).trans (hMicro d))
    _ = _ := by simp only [Finset.mul_sum, Finset.sum_mul]

end
end BoseEinstein
