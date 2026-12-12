import BoseEinstein.ColdGraphEndpointBijection

/-! # All-degree summation of the physical labelled embeddings -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set
open scoped ENNReal

open private lintegral_closedRing_rename from BoseEinstein.ColdGraphEndpointMultiplicity

noncomputable section

set_option maxHeartbeats 1800000 in
/-- For any weight depending only on the lengths at the fixed bath
labels, the physical sum is exactly the sum of the normalized
closed-ring coefficients on the labels left after filling the strings. -/
theorem coldGraph_sum_closedPermutation_profiles_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (U : X × X → ℝ≥0∞) (m k : ℕ)
    (W : (Fin m → ℕ) → ℝ≥0∞) :
    (by
      classical
      exact (∑ e : Fin k ↪ Fin (m + k), W (coldGraphStringLength e) *
        (∫⁻ z : {i : Fin k // ¬ coldGraphOpenMark e i} → X,
          ∏ i, U (z i, z (coldGraphClosedPermutation e i))
          ∂Measure.pi (fun _ : {i : Fin k // ¬ coldGraphOpenMark e i} ↦ μ))) / (k.factorial : ℝ≥0∞)) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin m → Fin (k + 1) ↦ (∑ j, (l j).val) ≤ k),
        W (fun j ↦ (l j).val) * coldGraphClosedRingCoefficient μ U (k - ∑ j, (l j).val) := by
  classical
  let L := Fin m → Fin (k + 1)
  let S (l : L) := (Σ j : Fin m, Fin (l j).val) ↪ Fin k
  let P (l : L) (o : S l) := {i : Fin k // i ∉ Set.range o}
  let G (l : L) (o : S l) (π : Equiv.Perm (P l o)) :=
    ∫⁻ z : P l o → X, (∏ i, U (z i, z (π i))) ∂Measure.pi (fun _ : P l o ↦ μ)
  let Q (d : ColdGraphEndpointData m k) := W (fun j ↦ (d.1 j).val) * G d.1 d.2.1 d.2.2
  let D := coldGraphEncodeEquiv m k
  let V (l : L) := (∑ o : S l, W (fun j ↦ (l j).val) * (∑ π : Equiv.Perm (P l o), G l o π)) /
    (k.factorial : ℝ≥0∞)
  have hGraph (e : Fin k ↪ Fin (m + k)) : Q (D e) = W (coldGraphStringLength e) *
      (∫⁻ z : {i : Fin k // ¬ coldGraphOpenMark e i} → X,
        ∏ i, U (z i, z (coldGraphClosedPermutation e i))
        ∂Measure.pi (fun _ : {i : Fin k // ¬ coldGraphOpenMark e i} ↦ μ)) := by
    change W (coldGraphStringLength e) *
      (∫⁻ x : {i : Fin k // i ∉ Set.range (coldGraphSlotEmbedding e)} → X,
        ∏ i, U (x i, x ((coldGraphClosedComplement e).permCongr (coldGraphClosedPermutation e) i))
        ∂Measure.pi (fun _ : {i : Fin k // i ∉ Set.range (coldGraphSlotEmbedding e)} ↦ μ)) = _
    exact congrArg (W (coldGraphStringLength e) * ·)
      (lintegral_closedRing_rename μ U (coldGraphClosedComplement e) (coldGraphClosedPermutation e))
  have hV (l : L) : V l = if (∑ j, (l j).val) ≤ k then
      W (fun j ↦ (l j).val) * coldGraphClosedRingCoefficient μ U (k - ∑ j, (l j).val) else 0 := by
    by_cases h : (∑ j, (l j).val) ≤ k
    · rw [ite_eq_left h]
      exact coldGraph_sum_fixedProfile_div_factorial μ U l _ h
    · rw [ite_eq_right h]
      let : IsEmpty (S l) := coldGraph_isEmpty_stringAssignments l (Nat.lt_of_not_ge h)
      unfold V
      simp only [Finset.univ_eq_empty, Finset.sum_empty, ENNReal.zero_div]
  calc
    _ = (∑ e : Fin k ↪ Fin (m + k), Q (D e)) / (k.factorial : ℝ≥0∞) := by simp_rw [hGraph]
    _ = (∑ d : ColdGraphEndpointData m k, Q d) / (k.factorial : ℝ≥0∞) :=
      congrArg (· / (k.factorial : ℝ≥0∞)) (D.sum_comp Q)
    _ = ∑ l, V l := by
      change (∑ d : Σ l : L, Σ o : S l, Equiv.Perm (P l o), Q d) / (k.factorial : ℝ≥0∞) = _
      rw [Fintype.sum_sigma, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      unfold V
      rw [Fintype.sum_sigma, div_eq_mul_inv]
      congr 1
      apply Finset.sum_congr rfl
      intro o _
      rw [Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun l _ ↦ hV l

/-- The profile inequality for the physical anti-normal estimate. -/
theorem coldGraph_sum_closedPermutation_profiles_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (U : X × X → ℝ≥0∞) (m k : ℕ)
    (W : (Fin m → ℕ) → ℝ≥0∞) :
    (by
      classical
      exact (∑ e : Fin k ↪ Fin (m + k), W (coldGraphStringLength e) *
        (∫⁻ z : {i : Fin k // ¬ coldGraphOpenMark e i} → X,
          ∏ i, U (z i, z (coldGraphClosedPermutation e i))
          ∂Measure.pi (fun _ : {i : Fin k // ¬ coldGraphOpenMark e i} ↦ μ))) / (k.factorial : ℝ≥0∞)) ≤
      ∑ l ∈ Finset.univ.filter (fun l : Fin m → Fin (k + 1) ↦ (∑ j, (l j).val) ≤ k),
        W (fun j ↦ (l j).val) * coldGraphClosedRingCoefficient μ U (k - ∑ j, (l j).val) :=
  (coldGraph_sum_closedPermutation_profiles_eq μ U m k W).le

end
end BoseEinstein.MarkedSegment
