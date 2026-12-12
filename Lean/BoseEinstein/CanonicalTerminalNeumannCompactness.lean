import BoseEinstein.CanonicalBoundedNeumannKineticMean
import BoseEinstein.CanonicalTerminalCutColumnMixture
import BoseEinstein.CanonicalTerminalNeumannFiniteRange

/-! # Trace-norm precompactness of the physical sharp-cut local Gibbs states -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal InnerProductSpace
open private mixedLocalExpectation_summable from BoseEinstein.LocalStateCompactness
open private finite_cutNeumannCell finite_cutNeumannOutside from BoseEinstein.CanonicalTerminalNeumannColumns
open private torusVolume_localHalfOpenCube from BoseEinstein.CanonicalHardSphereNeumannKineticMean

noncomputable section

private theorem canonicalTerminalNumberLaw_tail_le (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 ≤ l)
    (hSub : localHalfOpenCube o l ⊆ localHalfOpenCube 0 b.side.val) (P : ℕ) :
    (canonicalTerminalNumberLaw b v T (localTorusPositionLift b.side ⁻¹' localHalfOpenCube o l)).real {n | P < n} ≤
      b.density * l ^ 3 / ((P + 1 : ℕ) : ℝ) := by
  let Q := localTorusPositionLift b.side ⁻¹' localHalfOpenCube o l
  let μ := canonicalTerminalNumberLaw b v T Q
  have hQ : MeasurableSet Q := (measurePreserving_localTorusPositionLift b.side).measurable
    (measurableSet_localHalfOpenCube o l)
  have hMean := integral_canonicalTerminalNumberLaw b v T hZ hQ
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun n : ℕ ↦ (n : ℝ))
    (.of_forall fun n ↦ Nat.cast_nonneg n) hMean.1 ((P + 1 : ℕ) : ℝ)
  have hTail : {n : ℕ | ((P + 1 : ℕ) : ℝ) ≤ (n : ℝ)} = {n | P < n} := by
    ext n
    simp only [mem_ofPred_eq, Nat.cast_le]
    omega
  rw [hTail, hMean.2, torusVolume_localHalfOpenCube b o hl hSub] at hMarkov
  apply (le_div_iff₀ (by positivity : 0 < ((P + 1 : ℕ) : ℝ))).2
  rw [mul_comm _ ((P + 1 : ℕ) : ℝ)]
  exact hMarkov

private theorem mixedLocalExpectation_neumannDefect_eq {I : Type*}
    (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (P N : ℕ)
    (w : I → ℝ) (u : I → CartesianCutFock (localHalfOpenCube o l))
    (hw : ∀ i, 0 ≤ w i) (hwS : Summable w) (hu : ∀ i, ‖u i‖ ≤ 1) :
    (mixedLocalExpectation w u (ContinuousLinearMap.id ℂ _ - cartesianNeumannFockProjection o l P N)).re =
      ∑' i, w i * ‖u i - (cartesianNeumannFockCutoffSpace o (l := l) P N).starProjection (u i)‖ ^ 2 := by
  let H := CartesianCutFock (localHalfOpenCube o l)
  let Q := cartesianNeumannFockProjection o l P N
  let A := ContinuousLinearMap.id ℂ H - Q
  let E := Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ A).restrictScalars ℝ)
  change E (∑' i, (w i : ℂ) • vectorExpectation (u i)) = _
  rw [E.map_tsum (mixedLocalExpectation_summable w u hw hwS hu),
    cartesianNeumannFockCutoffSpace_starProjection o P N hl]
  apply tsum_congr
  intro i
  have he : E ((w i : ℂ) • vectorExpectation (u i)) = w i * E (vectorExpectation (u i)) := by
    change E (w i • vectorExpectation (u i)) = _
    rw [map_smul, smul_eq_mul]
  rw [he]
  exact congrArg (w i * ·) (cartesianNeumannFockProjection_complement_inner o hl P N (u i))

private theorem exists_neumannDefectThresholds (R K : ℝ) (hK : 0 ≤ K)
    {l : ℝ} (hl : 0 < l) {ε : ℝ} (hε : 0 < ε) :
    ∃ P N : ℕ, R * l ^ 3 / ((P + 1 : ℕ) : ℝ) +
      K / (Real.pi * ((N + 1 : ℕ) : ℝ) / l) ^ 2 ≤ ε := by
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨P, hP⟩ := exists_nat_gt (R * l ^ 3 / δ)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (K / δ) * l / Real.pi)
  refine ⟨P, N, ?_⟩
  have hP' : R * l ^ 3 / δ ≤ ((P + 1 : ℕ) : ℝ) := hP.le.trans (by exact_mod_cast Nat.le_succ P)
  have hNum : R * l ^ 3 / ((P + 1 : ℕ) : ℝ) ≤ δ := by
    apply (div_le_iff₀ (by positivity : 0 < ((P + 1 : ℕ) : ℝ))).2
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).1 hP'
  have hN' : Real.sqrt (K / δ) * l / Real.pi ≤ ((N + 1 : ℕ) : ℝ) := hN.le.trans
    (by exact_mod_cast Nat.le_succ N)
  have hOmega : Real.sqrt (K / δ) ≤ Real.pi * ((N + 1 : ℕ) : ℝ) / l := by
    apply (le_div_iff₀ hl).2
    rw [mul_comm Real.pi]
    exact (div_le_iff₀ Real.pi_pos).1 hN'
  have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg (K / δ)) hOmega 2
  rw [Real.sq_sqrt (div_nonneg hK hδ.le)] at hSq
  have hKin : K / (Real.pi * ((N + 1 : ℕ) : ℝ) / l) ^ 2 ≤ δ := by
    apply (div_le_iff₀ (by positivity : 0 < (Real.pi * ((N + 1 : ℕ) : ℝ) / l) ^ 2)).2
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).1 hSq
  exact (add_le_add hNum hKin).trans_eq (by dsimp [δ]; ring)

section Compactness

variable {α : Type*} (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l)
  (b : α → Box) (v : α → Interaction) (T : α → Temperature)
  (hSub : ∀ a, localHalfOpenCube o l ⊆ localHalfOpenCube 0 (b a).side.val)
  {J : (a : α) → Finset (Fin (b a).particles) → Type*}
  (B : ∀ a S, HilbertBasis (J a S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b a) S (localHalfOpenCube o l))))
  (hZ : ∀ a, 0 < interactionPartitionFunction (b a) (v a) (T a))

include hl hZ

set_option maxHeartbeats 1000000 in
/-- Uniform density and localized kinetic caps imply compact closure of the
actual canonical Gibbs reductions in the expectation norm on the common
Cartesian Fock space. The cutoff does not depend on the exterior basis, the
global particle count, or the interaction. -/
theorem isCompact_closure_range_canonicalCartesianCutExpectation_of_localCaps
    {R K : ℝ} (hK : 0 ≤ K)
    (hDensity : ∀ a, (b a).density ≤ R)
    (hKinetic : ∀ a, canonicalTerminalNeumannKineticMean (b a) (v a) (T a) o l ≤ K) :
    IsCompact (closure (range (fun a ↦ canonicalCartesianCutExpectation (b a)
      (measurableSet_localHalfOpenCube o l) (hSub a) (B a) (v a) (T a)))) := by
  let F (a : α) := canonicalCartesianCutExpectation (b a) (measurableSet_localHalfOpenCube o l) (hSub a) (B a) (v a) (T a)
  have hMix := fun a : α ↦ canonicalCartesianCutExpectation_exists_normalized_columnMixture
    (b a) o hl (hSub a) (B a) (v a) (T a) (hZ a)
  choose I w u hw hw1 hu hEq using hMix
  have hF : F = fun a ↦ mixedLocalExpectation (w a) (u a) := funext hEq
  change IsCompact (closure (range F))
  rw [hF]
  refine isCompact_closure_range_mixedLocalExpectation_of_cutoffs w u hw hw1 hu ?_
  intro ε hε
  obtain ⟨P, N, hPN⟩ := exists_neumannDefectThresholds R K hK hl hε
  refine ⟨cartesianNeumannFockCutoffSpace o (l := l) P N, inferInstance, fun a ↦ ?_⟩
  rw [← mixedLocalExpectation_neumannDefect_eq o hl P N (w a) (u a) (hw a) (hw1 a).summable (hu a),
    ← hEq a]
  refine (canonicalCartesianCutExpectation_neumannDefect_le (b a) o (hSub a) P N (B a) hl (v a) (T a) (hZ a)).trans ?_
  have hNumber := canonicalTerminalNumberLaw_tail_le (b a) (v a) (T a) (hZ a) o hl.le (hSub a) P
  have hNumber' := hNumber.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hDensity a) (pow_nonneg hl.le _)) (by positivity : 0 ≤ ((P + 1 : ℕ) : ℝ)))
  exact (add_le_add hNumber' (div_le_div_of_nonneg_right (hKinetic a) (sq_nonneg _))).trans hPN

set_option maxHeartbeats 1000000 in
/-- Fixed-width compact closure under a density cap and the two-temperature
bulk free-energy density cap. Both physical interactions are allowed in the
same family and no spectral cutoff assumption is needed. -/
theorem isCompact_closure_range_canonicalCartesianCutExpectation_of_bulkCaps
    {R C : ℝ} (hC : 0 ≤ C) (hDensity : ∀ a, (b a).density ≤ R)
    (hBulk : ∀ a, (2 * canonicalFreeEnergy (b a) (v a) (T a) -
      canonicalFreeEnergy (b a) (v a) (doubleTemperature (T a))) / (b a).volume ≤ C) :
    IsCompact (closure (range (fun a ↦ canonicalCartesianCutExpectation (b a)
      (measurableSet_localHalfOpenCube o l) (hSub a) (B a) (v a) (T a)))) :=
  isCompact_closure_range_canonicalCartesianCutExpectation_of_localCaps o hl b v T hSub B hZ
    (mul_nonneg (pow_nonneg hl.le _) hC) hDensity
    (fun a ↦ canonicalTerminalNeumannKineticMean_le_of_bulk_freeEnergy (b a) (T a) (v a)
      (hZ a) o hl.le (hSub a) (hBulk a))

end Compactness
end
end BoseEinstein
