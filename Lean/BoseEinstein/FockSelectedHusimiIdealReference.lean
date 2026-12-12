import BoseEinstein.FockSelectedHusimiPOVM
import BoseEinstein.FiniteHusimiGeometricReference
import BoseEinstein.IdealDispersionReference

/-!
# The ideal occupation reference under the selected Husimi measurement
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

open private norm_finiteHusimiAmplitude_standard_basis_sq
  from BoseEinstein.FiniteHusimiGeometricReference

private theorem grandOccupation_toFun_injective :
    Function.Injective (fun k : GrandOccupation ↦ (k.2.counts : Mode → ℕ)) :=
  fun _ _ h ↦ grandOccupation_counts_injective (DFunLike.coe_injective h)

theorem summable_idealDispersionReference_grandOccupation (g : Mode → ℝ)
    (hg : ∀ k, 0 < g k) :
    Summable (fun k : GrandOccupation ↦ (idealDispersionReference g hg).real
      {(k.2.counts : Mode → ℕ)}) :=
  summable_referenceAtomMass _ grandOccupation_toFun_injective

private def numberBasisHusimiDensity {J : Type*} [Fintype J] (n : J → ℕ) (z : J → ℂ) :
    ℝ≥0∞ :=
  ∏ j, ENNReal.ofReal (numberStateHusimiDensity (n j) (z j))

private theorem measurable_numberBasisHusimiDensity {J : Type*} [Fintype J] (n : J → ℕ) :
    Measurable (numberBasisHusimiDensity n) :=
  Finset.measurable_fun_prod _ (fun j _ ↦
    ((numberStateHusimiDensity_continuous (n j)).measurable.comp
      (measurable_pi_apply j)).ennreal_ofReal)

private theorem selectedHusimiVectorDensity_occupationBasis (b : Box) (S : Finset Mode)
    (k : Occupation b.particles) (z : S → ℂ) :
    selectedHusimiVectorDensity b S (occupationBasis b k) z =
      numberBasisHusimiDensity (fun j : S ↦ k.counts j) z := by
  classical
  let q := selectedOccupationIndex S k
  let n (a : SelectedModeCounts b.particles S) (j : S) := (a j : ℕ)
  have hInner (e : Mode →₀ ℕ) (a : SelectedModeCounts b.particles S) :
      ⟪selectedOccupationVector b S (e, a), occupationBasis b k⟫_ℂ =
        if (e, a) = q then 1 else 0 := by
    by_cases h : (e, a) ∈ range (selectedOccupationIndex (N := b.particles) S)
    · obtain ⟨u, hu⟩ := h
      rw [← hu, selectedOccupationVector_index,
        orthonormal_iff_ite.mp (occupationBasis b).orthonormal]
      simp only [q, (selectedOccupationIndex_injective S).eq_iff]
    · rw [selectedOccupationVector_of_not_range b S _ h, inner_zero_left]
      exact (ite_eq_right (fun hEq ↦ h ⟨k, hEq.symm⟩)).symm
  have hRow (e : Mode →₀ ℕ) :
      (fun a ↦ ⟪selectedOccupationVector b S (e, a), occupationBasis b k⟫_ℂ) =
        if e = q.1 then ⇑((EuclideanSpace.basisFun _ ℂ) q.2) else 0 := by
    funext a
    rw [hInner]
    by_cases h : e = q.1
    · have hEq : (e, a) = q ↔ a = q.2 :=
        ⟨congrArg Prod.snd, fun ha ↦ Prod.ext h ha⟩
      rw [ite_eq_left h]
      simp only [hEq, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    · have hn : (e, a) ≠ q := fun he ↦ h (congrArg Prod.fst he)
      simp [h, hn]
  unfold selectedHusimiVectorDensity
  simp_rw [selectedHusimiAnalyzer_overlap, hRow]
  rw [tsum_eq_single q.1]
  · rw [ite_eq_left rfl, norm_finiteHusimiAmplitude_standard_basis_sq n,
      ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ numberStateHusimiDensity_nonneg _ _)]
    rfl
  · intro e he
    simp [he, finiteHusimiAmplitude]

private theorem tsum_idealDispersionReference_mul_restrict_le (S : Finset Mode)
    (g : Mode → ℝ) (hg : ∀ k, 0 < g k) (F : (S → ℕ) → ℝ≥0∞) :
    (∑' k : GrandOccupation, idealDispersionReference g hg {(k.2.counts : Mode → ℕ)} *
      F (fun j : S ↦ k.2.counts j)) ≤
    ∑' n : S → ℕ, (∏ j : S, geometricMeasure (idealGeometricSuccess (g j) (hg j).le)
      {n j}) * F n := by
  let ν := idealDispersionReference g hg
  let : Countable GrandOccupation := grandOccupation_counts_injective.countable
  let p (j : Mode) := idealGeometricSuccess (g j) (hg j).le
  let counts (k : GrandOccupation) : Mode → ℕ := k.2.counts
  let restrict (c : Mode → ℕ) (j : S) := c j
  let selected := restrict ∘ counts
  have hMarginal : ν.map restrict = Measure.pi (fun j : S ↦ geometricMeasure (p j)) :=
    Measure.infinitePi_map_restrict (fun j : Mode ↦ geometricMeasure (p j))
  have hMeas : Measurable restrict := Measurable.of_eval (fun j ↦ measurable_pi_apply j.val)
  change (∑' k, ν {counts k} * F (selected k)) ≤ _
  rw [← ENNReal.tsum_fiberwise (fun k ↦ ν {counts k} * F (selected k)) selected]
  apply ENNReal.tsum_le_tsum
  intro n
  have hF (k : selected ⁻¹' {n}) : F (selected k.val) = F n :=
    congrArg F (mem_singleton_iff.mp k.property)
  simp_rw [hF, ENNReal.tsum_mul_right]
  refine mul_le_mul' ?_ le_rfl
  let atom (k : selected ⁻¹' {n}) : Set (Mode → ℕ) := {counts k.val}
  have hDisjoint : Pairwise (fun a b ↦ Disjoint (atom a) (atom b)) := by
    intro a b hab
    exact disjoint_singleton.2 (fun h ↦ hab (Subtype.ext (grandOccupation_toFun_injective h)))
  calc
    _ = ν (⋃ k, atom k) := (measure_iUnion hDisjoint (fun k ↦ measurableSet_singleton _)).symm
    _ ≤ ν (restrict ⁻¹' {n}) := measure_mono (iUnion_subset (fun k ↦
      singleton_subset_iff.2 k.property))
    _ = _ := by rw [← Measure.map_apply hMeas (measurableSet_singleton n),
      hMarginal, Measure.pi_singleton]

private theorem geometricHusimiProduct_apply_numberBasis {J : Type*} [Fintype J]
    (p : J → unitInterval) (hp : ∀ j, 0 < (p j : ℝ)) {Q : Set (J → ℂ)}
    (hQ : MeasurableSet Q) :
    geometricHusimiProduct p Q =
      ∑' n : J → ℕ, (∏ j, geometricMeasure (p j) {n j}) *
        ∫⁻ z in Q, numberBasisHusimiDensity n z := by
  let f (j : J) (m : ℕ) (z : ℂ) :=
    geometricMeasure (p j) {m} * ENNReal.ofReal (numberStateHusimiDensity m z)
  have hSum (j : J) (z : ℂ) :
      (∑' m, f j m z) = ENNReal.ofReal ((p j : ℝ) / Real.pi *
        Real.exp (-(p j : ℝ) * ‖z‖ ^ 2)) := by
    have h := hasSum_numberStateHusimiDensity_geometric (p j) z
    have hNonneg (m : ℕ) : 0 ≤ (p j : ℝ) * (1 - (p j : ℝ)) ^ m *
        numberStateHusimiDensity m z :=
      mul_nonneg (mul_nonneg (hp j).le (pow_nonneg (sub_nonneg.2 (p j).property.2) _))
        (numberStateHusimiDensity_nonneg _ _)
    have hp' : p j ≠ 0 := fun he ↦ (hp j).ne' (congrArg Subtype.val he)
    have hTerm (m : ℕ) : f j m z = ENNReal.ofReal
        ((p j : ℝ) * (1 - (p j : ℝ)) ^ m * numberStateHusimiDensity m z) := by
      simp only [f, geometricMeasure_singleton hp',
        ← ENNReal.ofReal_mul (geometricMeasure_nonneg (p j) m)]
      ring_nf
    simp_rw [hTerm]
    rw [← ENNReal.ofReal_tsum_of_nonneg hNonneg h.summable, h.tsum_eq]
  have hDensity (z : J → ℂ) :
      (∑' n : J → ℕ, (∏ j, geometricMeasure (p j) {n j}) * numberBasisHusimiDensity n z) =
        ENNReal.ofReal (geometricHusimiProductDensity p z) := by
    simp only [numberBasisHusimiDensity, ← Finset.prod_mul_distrib]
    change (∑' n : J → ℕ, ∏ j, f j (n j) (z j)) = _
    rw [tsum_fintype_prod_ennreal (fun j m ↦ f j m (z j))
      (fun j ↦ measurable_of_countable _), geometricHusimiProductDensity,
      ENNReal.ofReal_prod_of_nonneg (fun j _ ↦
        mul_nonneg (div_nonneg (hp j).le Real.pi_pos.le) (Real.exp_nonneg _))]
    simp_rw [hSum]
  rw [geometricHusimiProduct_eq_withDensity p hp, withDensity_apply _ hQ]
  simp_rw [← hDensity]
  have hMeas (n : J → ℕ) : Measurable (fun z ↦
      (∏ j, geometricMeasure (p j) {n j}) * numberBasisHusimiDensity n z) :=
    measurable_const.mul (measurable_numberBasisHusimiDensity n)
  rw [lintegral_tsum (fun n ↦ (hMeas n).aemeasurable)]
  exact tsum_congr (fun n ↦ lintegral_const_mul _ (measurable_numberBasisHusimiDensity n))

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The exact coherent effect of each finite cell on the ideal occupation
weights is bounded by the corresponding mass of the full geometric law. -/
theorem fockSelectedHusimiPartitionWeight_le_geometricHusimiProduct
    (L : SideLength) (S : Finset Mode) (g : Mode → ℝ) (hg : ∀ k, 0 < g k)
    {D : (S → ℂ) → X} (hD : Measurable D) (x : X) :
    (∑' k : GrandOccupation, (idealDispersionReference g hg).real {(k.2.counts : Mode → ℕ)} *
      (⟪periodicOccupationBasis L k, fockSelectedHusimiPartitionEffect L S hD x
        (periodicOccupationBasis L k)⟫_ℂ).re) ≤
      (geometricHusimiProduct (fun j : S ↦ idealGeometricSuccess (g j) (hg j).le)).real
        (D ⁻¹' {x}) := by
  let ν := idealDispersionReference g hg
  let p (j : S) := idealGeometricSuccess (g j) (hg j).le
  let Q := D ⁻¹' {x}
  let K (n : S → ℕ) := ∫⁻ z in Q, numberBasisHusimiDensity n z
  have hQ : MeasurableSet Q := hD (measurableSet_singleton x)
  have hp (j : S) : 0 < (p j : ℝ) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos (hg j)))
  let : IsProbabilityMeasure (geometricHusimiProduct p) :=
    isProbabilityMeasure_geometricHusimiProduct p hp
  have hDom : (∑' k : GrandOccupation, ν {(k.2.counts : Mode → ℕ)} *
      K (fun j : S ↦ k.2.counts j)) ≤ geometricHusimiProduct p Q :=
    (tsum_idealDispersionReference_mul_restrict_le S g hg K).trans_eq
      (geometricHusimiProduct_apply_numberBasis p hp hQ).symm
  have hFin (k : GrandOccupation) :
      ν {(k.2.counts : Mode → ℕ)} * K (fun j : S ↦ k.2.counts j) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top (geometricHusimiProduct p) Q)
      ((ENNReal.le_tsum k).trans hDom)
  have h := ENNReal.toReal_mono (measure_ne_top (geometricHusimiProduct p) Q) hDom
  rw [ENNReal.tsum_toReal_eq hFin] at h
  simp_rw [ENNReal.toReal_mul] at h
  have hEffect (k : GrandOccupation) :
      (⟪periodicOccupationBasis L k, fockSelectedHusimiPartitionEffect L S hD x
        (periodicOccupationBasis L k)⟫_ℂ).re = (K (fun j : S ↦ k.2.counts j)).toReal := by
    rw [periodicOccupationBasis_apply, fockSelectedHusimiPartitionEffect_single]
    simp_rw [selectedHusimiVectorDensity_occupationBasis ⟨k.1, L⟩ S k.2]
    rfl
  simp_rw [hEffect]
  exact h

end
end BoseEinstein
