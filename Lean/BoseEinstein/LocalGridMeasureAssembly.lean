import BoseEinstein.LocalCellMultipleIntegral
import BoseEinstein.LocalGridOverlap

/-!
# Interaction, kinetic energy and overlap when summing over grid cells
-/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped Classical

noncomputable section

/-- A family of measurable sets with bounded multiplicity charges a
nonnegative integrand at most that many times. -/
theorem sum_setIntegral_le_of_card_overlap {Y C : Type*} [MeasurableSpace Y]
    {μ : Measure Y} (K : Finset C) (Q : C → Set Y) (hQ : ∀ k, MeasurableSet (Q k))
    (f : Y → ℝ) (hf : Integrable f μ) (hf₀ : ∀ x, 0 ≤ f x) (M : ℕ)
    (hCard : ∀ x, (K.filter (fun k ↦ x ∈ Q k)).card ≤ M) :
    (∑ k ∈ K, ∫ x in Q k, f x ∂μ) ≤ (M : ℝ) * ∫ x, f x ∂μ := by
  simp_rw [← integral_indicator (hQ _)]
  rw [← integral_finsetSum K (fun k _ ↦ hf.indicator (hQ k)), ← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum K (fun k _ ↦ hf.indicator (hQ k))) (hf.const_mul _) ?_
  refine Eventually.of_forall (fun x ↦ ?_)
  have h : ((K.filter (fun k ↦ x ∈ Q k)).card : ℝ) ≤ M := by exact_mod_cast hCard x
  simp only [indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h (hf₀ x)

/-- An observable evaluated in the distinguished coordinate is counted
at most once by the half-open cells of a lattice grid. -/
theorem sum_localGridKinetic_integrals_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (base : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (K : Finset (Fin 3 → ℤ))
    (p : Y → (Fin 3 → ℝ)) (hp : Measurable p) (f : Y → ℝ) (hf : Integrable f μ)
    (hf₀ : ∀ z, 0 ≤ f z) :
    (∑ k ∈ K, ∫ z, if p z ∈ localHalfOpenCube (localGridOrigin base l k) l then f z else 0 ∂μ)
      ≤ ∫ z, f z ∂μ := by
  let Q (k : Fin 3 → ℤ) := p ⁻¹' localHalfOpenCube (localGridOrigin base l k) l
  have hQ (k : Fin 3 → ℤ) : MeasurableSet (Q k) := hp (measurableSet_localHalfOpenCube _ _)
  have hCard (x : Y) : (K.filter (fun k ↦ x ∈ Q k)).card ≤ 1 := by
    refine Finset.card_le_one.2 (fun a ha b hb ↦ ?_)
    by_contra h
    exact Set.disjoint_left.1 (pairwise_disjoint_localGridCells base hl h)
      (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
  have h := sum_setIntegral_le_of_card_overlap K Q hQ f hf hf₀ 1 hCard
  simp_rw [← integral_indicator (hQ _), indicator, Q, mem_preimage] at h
  simpa only [Nat.cast_one, one_mul] using h

/-- The enlarged cells charge a nonnegative observable at most 343 times. -/
theorem sum_localGridEnlarged_integrals_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (base : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (K : Finset (Fin 3 → ℤ))
    (p : Y → (Fin 3 → ℝ)) (hp : Measurable p) (f : Y → ℝ) (hf : Integrable f μ)
    (hf₀ : ∀ z, 0 ≤ f z) :
    (∑ k ∈ K, ∫ z, if p z ∈ localGridEnlargedCube (localGridOrigin base l k) l then f z else 0 ∂μ)
      ≤ 343 * ∫ z, f z ∂μ := by
  let Q (k : Fin 3 → ℤ) := p ⁻¹' localGridEnlargedCube (localGridOrigin base l k) l
  have hQ (k : Fin 3 → ℤ) : MeasurableSet (Q k) := hp (measurableSet_localGridEnlargedCube _ _)
  have h := sum_setIntegral_le_of_card_overlap K Q hQ f hf hf₀ 343
    (fun x ↦ card_localGridEnlargedCubes base (p x) hl K)
  simp_rw [← integral_indicator (hQ _), indicator, Q, mem_preimage] at h
  simpa only [Nat.cast_ofNat] using h

set_option maxHeartbeats 1000000 in
/-- A pair selected in a disjoint cell has total integral bounded by the
ordered-pair integral, independently of the choice of admissible cell indices. -/
theorem sum_localCellPartnerIntegrals_le {X ι C : Type*} [MeasurableSpace X] [Fintype ι]
    [LinearOrder ι] {μ : Measure (ι → X)} (I : Finset C)
    (Q : C → Set X) (hQ : ∀ c, MeasurableSet (Q c))
    (hd : Pairwise (fun c d ↦ Disjoint (Q c) (Q d)))
    (W : ι → ι → (ι → X) → ℝ) (hW : ∀ i j, Integrable (W i j) μ) (hW₀ : ∀ i j z, 0 ≤ W i j z) :
    (∑ c ∈ I, ∑ i, ∫ z, if z i ∈ Q c then
      (selectedCellPartner (localCellLabels (Q c) z) i).elim 0 (fun j ↦ W i j z) else 0 ∂μ) ≤
    ∑ i, ∑ j ∈ (Finset.univ : Finset ι).erase i, ∫ z, W i j z ∂μ := by
  let E (c : C) (i : ι) (z : ι → X) := if z i ∈ Q c then
    (selectedCellPartner (localCellLabels (Q c) z) i).elim 0 (fun j ↦ W i j z) else 0
  have hE (c : C) (i : ι) : Integrable (E c i) μ :=
    integrable_localCellPartnerCharge (hQ c) i (W i) (hW i)
  have hPoint (z : ι → X) : (∑ c ∈ I, ∑ i, E c i z) ≤
      ∑ i, ∑ j ∈ (Finset.univ : Finset ι).erase i, W i j z := by
    let s (c : C) := localCellLabels (Q c) z
    have hEq (c : C) : (∑ i, E c i z) =
        ∑ i ∈ s c, (selectedCellPartner (s c) i).elim 0 (fun j ↦ W i j z) := by
      simp only [E, s, localCellLabels, Finset.sum_filter]
    have hDis : Pairwise (fun c d : {x // x ∈ I} ↦ Disjoint (s c) (s d)) :=
      fun _ _ hcd ↦ pairwise_disjoint_localCellLabels Q hd z (fun h ↦ hcd (Subtype.ext h))
    have h := sum_cellPartnerCharge_le_orderedPairs (fun c : {x // x ∈ I} ↦ s c) hDis
      (fun i j ↦ W i j z) (fun i j ↦ hW₀ i j z)
    simp_rw [hEq]
    rw [← Finset.sum_attach I (fun c ↦ ∑ i ∈ s c,
      (selectedCellPartner (s c) i).elim 0 (fun j ↦ W i j z))]
    exact h
  have hLeft (c : C) : Integrable (fun z ↦ ∑ i, E c i z) μ :=
    integrable_finsetSum _ (fun i _ ↦ hE c i)
  have hRight (i : ι) : Integrable (fun z ↦ ∑ j ∈ (Finset.univ : Finset ι).erase i, W i j z) μ :=
    integrable_finsetSum _ (fun j _ ↦ hW i j)
  have h := integral_mono_ae (integrable_finsetSum I (fun c _ ↦ hLeft c))
    (integrable_finsetSum Finset.univ (fun i _ ↦ hRight i)) (Eventually.of_forall hPoint)
  rw [integral_finsetSum I (fun c _ ↦ hLeft c),
    integral_finsetSum Finset.univ (fun i _ ↦ hRight i)] at h
  simp_rw [integral_finsetSum _ (fun i _ ↦ hE _ i), integral_finsetSum _ (fun j _ ↦ hW _ j)] at h
  exact h

end
end BoseEinstein
