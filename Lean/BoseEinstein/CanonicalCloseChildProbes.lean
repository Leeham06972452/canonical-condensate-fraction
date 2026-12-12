import BoseEinstein.CanonicalCloseShiftedChildMesh
import Mathlib.MeasureTheory.Measure.Count

/-! # Independent fixed-cardinality child probes -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal Classical

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Draw a uniform cyclic offset for a prescribed finite group of child
indices. Translating a fixed subset retains its cardinality in every draw. -/
def uniformChildOffset : Measure G :=
  (Fintype.card G : ℝ≥0∞)⁻¹ • Measure.count

theorem isProbabilityMeasure_uniformChildOffset : IsProbabilityMeasure (uniformChildOffset : Measure G) := by
  constructor
  rw [uniformChildOffset, Measure.smul_apply, smul_eq_mul,
    show (Measure.count : Measure G) univ = (Fintype.card G : ℝ≥0∞) by
      rw [← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ]]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- Translate a fixed sample of child IDs by the auxiliary offset. -/
def translatedChildSubset (A : Finset G) (z : G) : Finset G :=
  A.map ((Equiv.addRight z).toEmbedding)

omit [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G] in
theorem card_translatedChildSubset (A : Finset G) (z : G) : (translatedChildSubset A z).card = A.card :=
  Finset.card_map _

omit [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G] in
theorem mem_translatedChildSubset (A : Finset G) (z c : G) :
    c ∈ translatedChildSubset A z ↔ c - z ∈ A := by
  unfold translatedChildSubset
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩
    have h' : y + z = c := h
    rw [← h', add_sub_cancel_right]
    exact hy
  · intro h
    exact ⟨c - z, h, sub_add_cancel c z⟩

theorem uniformChildOffset_mem_translatedChildSubset (A : Finset G) (c : G) :
    (uniformChildOffset : Measure G) {z | c ∈ translatedChildSubset A z} =
      (A.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞) := by
  let E : G ≃ G :=
    ⟨fun z ↦ c - z, fun z ↦ c - z, fun z ↦ sub_sub_cancel _ _, fun z ↦ sub_sub_cancel _ _⟩
  have hEq : {z | c ∈ translatedChildSubset A z} = ↑(A.map E.toEmbedding) := by
    ext z
    rw [mem_ofPred_eq, mem_translatedChildSubset, Finset.mem_coe, Finset.mem_map]
    constructor
    · exact fun h ↦ ⟨E z, h, E.left_inv z⟩
    · rintro ⟨y, hy, he⟩
      change E y = z at he
      rw [← he]
      change E.symm (E y) ∈ A
      rw [E.symm_apply_apply]
      exact hy
  rw [hEq, uniformChildOffset, Measure.smul_apply, smul_eq_mul, Measure.count_apply_finset,
    Finset.card_map, div_eq_mul_inv, mul_comm]

/-- Distinct parent cells are sampled independently. A prescribed child
in each queried parent is covered with product probability. This choice
law fixes the occupied child volume in each parent for every outcome. -/
theorem measure_pi_translatedChildSubset_all_included {P : Type*} [Fintype P]
    (A : Finset G) (J : Finset P) (c : P → G) :
    (Measure.pi fun _ : P ↦ (uniformChildOffset : Measure G))
      {u | ∀ j ∈ J, c j ∈ translatedChildSubset A (u j)} =
      ((A.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞)) ^ J.card := by
  have := isProbabilityMeasure_uniformChildOffset (G := G)
  let test (j : P) : Set G := if j ∈ J then {z | c j ∈ translatedChildSubset A z} else univ
  have hEq : {u : P → G | ∀ j ∈ J, c j ∈ translatedChildSubset A (u j)} = univ.pi test := by
    ext u
    simp only [mem_ofPred_eq, mem_univ_pi, test]
    constructor
    · intro h j
      by_cases hj : j ∈ J
      · simpa only [hj, ite_true, mem_ofPred_eq] using h j hj
      · simp only [hj, ite_false, mem_univ]
    · intro h j hj
      simpa only [hj, ite_true, mem_ofPred_eq] using h j
  rw [hEq, Measure.pi_pi]
  have hMass (j : P) : (uniformChildOffset : Measure G) (test j) =
      if j ∈ J then (A.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞) else 1 := by
    unfold test
    by_cases hj : j ∈ J
    · simp only [hj, ite_true, uniformChildOffset_mem_translatedChildSubset]
    · simp only [hj, ite_false, measure_univ]
  simp_rw [hMass]
  rw [← Finset.prod_filter, Finset.filter_univ_mem, Finset.prod_const]

end
end BoseEinstein
