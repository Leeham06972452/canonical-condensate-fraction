import BoseEinstein.DeletionTransportRouteAssembly

/-! # The variation bound for accepted mixtures of integrated route laws -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal

noncomputable section

variable {I E D Y : Type*} [Fintype I] [Fintype D]
  [MeasurableSpace E] [MeasurableSpace D] [MeasurableSingletonClass D] [MeasurableSpace Y]

theorem deletionTransport_finiteSum_toSignedMeasure (P : I → Measure Y) [∀ i, IsFiniteMeasure (P i)]
    [IsFiniteMeasure (∑ i, P i)] :
    (∑ i, P i).toSignedMeasure = ∑ i, (P i).toSignedMeasure := by
  ext A hA
  rw [Measure.toSignedMeasure_apply_measurable hA, Measure.real_def,
    Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ ↦ (measure_lt_top (P i) A).ne)]
  let ev : SignedMeasure Y →+ ℝ :=
    { toFun := fun μ ↦ μ A, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change (∑ i, (P i A).toReal) = ev (∑ i, (P i).toSignedMeasure)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (Measure.toSignedMeasure_apply_measurable hA).symm

/-- Separate integrated atom bounds add on the original finite positive mixture. -/
theorem deletionTransport_finiteSum_totalVariation_le (P Q : I → Measure Y)
    [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (Q i)]
    [IsFiniteMeasure (∑ i, P i)] [IsFiniteMeasure (∑ i, Q i)]
    (ε : I → ℝ≥0∞)
    (hε : ∀ i, ((P i).toSignedMeasure - (Q i).toSignedMeasure).totalVariation univ ≤ ε i) :
    ((∑ i, P i).toSignedMeasure - (∑ i, Q i).toSignedMeasure).totalVariation univ ≤ ∑ i, ε i := by
  rw [deletionTransport_finiteSum_toSignedMeasure P, deletionTransport_finiteSum_toSignedMeasure Q,
    ← Finset.sum_sub_distrib, SignedMeasure.totalVariation_eq_variation]
  have h := Measure.le_iff.mp
    (VectorMeasure.variation_finsetSum_le Finset.univ (fun i ↦ (P i).toSignedMeasure - (Q i).toSignedMeasure))
    univ MeasurableSet.univ
  rw [Measure.finsetSum_apply] at h
  exact h.trans (Finset.sum_le_sum fun i _ ↦ by
    simpa only [SignedMeasure.totalVariation_eq_variation] using hε i)

/-- Multiplying both unnormalized laws by the original branch weight
multiplies their variation by that weight. -/
theorem deletionTransport_smul_totalVariation (c : ℝ≥0) (P Q : Measure Y)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ((c • P).toSignedMeasure - (c • Q).toSignedMeasure).totalVariation univ =
      (c : ℝ≥0∞) * (P.toSignedMeasure - Q.toSignedMeasure).totalVariation univ := by
  rw [Measure.toSignedMeasure_smul, Measure.toSignedMeasure_smul]
  change ((c : ℝ) • P.toSignedMeasure - (c : ℝ) • Q.toSignedMeasure).totalVariation univ = _
  have hDiff : (c : ℝ) • P.toSignedMeasure - (c : ℝ) • Q.toSignedMeasure =
      (c : ℝ) • (P.toSignedMeasure - Q.toSignedMeasure) :=
    (smul_sub (c : ℝ) P.toSignedMeasure Q.toSignedMeasure).symm
  rw [hDiff,
    SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
    VectorMeasure.variation_smul, Measure.coe_nnreal_smul_apply]
  simp

instance isFiniteMeasure_deletionAcceptedRouteAtom (μ : Measure E) [IsFiniteMeasure μ]
    (R : Kernel E D) [IsMarkovKernel R] (A : Set (E × D)) (d : D) :
    IsFiniteMeasure (μ.withDensity (deletionAcceptedRouteAtom R A d)) := by
  apply isFiniteMeasure_of_le μ
  calc
    _ ≤ μ.withDensity (1 : E → ℝ≥0∞) := by
      apply withDensity_mono
      apply Filter.Eventually.of_forall
      intro e
      unfold deletionAcceptedRouteAtom
      by_cases h : (e, d) ∈ A
      · exact (indicator_of_mem (show e ∈ {z | (z, d) ∈ A} from h) _).trans_le prob_le_one
      · exact (indicator_of_notMem (show e ∉ {z | (z, d) ∈ A} from h) _).trans_le bot_le
    _ = μ := withDensity_one

/-- Compare each integrated accepted route readout under its exact original
atom measure, and then compare the full accepted readout mixtures. -/
theorem deletionRouteKernel_comp_accepted_totalVariation_le_of_atomVariation
    (μ : Measure E) [IsFiniteMeasure μ] (R : Kernel E D) [IsMarkovKernel R]
    {A : Set (E × D)} (hA : MeasurableSet A)
    (K L : D → Kernel E Y) [∀ d, IsMarkovKernel (K d)] [∀ d, IsMarkovKernel (L d)]
    (ε : D → ℝ≥0∞)
    (hε : ∀ d,
      (((K d ∘ₘ μ.withDensity (deletionAcceptedRouteAtom R A d))).toSignedMeasure -
        ((L d ∘ₘ μ.withDensity (deletionAcceptedRouteAtom R A d))).toSignedMeasure).totalVariation univ ≤ ε d) :
    ((deletionRouteKernel K ∘ₘ ((μ ⊗ₘ R).restrict A)).toSignedMeasure -
      (deletionRouteKernel L ∘ₘ ((μ ⊗ₘ R).restrict A)).toSignedMeasure).totalVariation univ ≤ ∑ d, ε d := by
  let P (d : D) := K d ∘ₘ μ.withDensity (deletionAcceptedRouteAtom R A d)
  let Q (d : D) := L d ∘ₘ μ.withDensity (deletionAcceptedRouteAtom R A d)
  let _ : ∀ d, IsFiniteMeasure (P d) := fun d ↦ inferInstanceAs (IsFiniteMeasure (_ ∘ₘ _))
  let _ : ∀ d, IsFiniteMeasure (Q d) := fun d ↦ inferInstanceAs (IsFiniteMeasure (_ ∘ₘ _))
  let _ : IsFiniteMeasure (∑ d, P d) := ⟨by
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun d _ ↦ measure_lt_top (P d) univ⟩
  let _ : IsFiniteMeasure (∑ d, Q d) := ⟨by
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun d _ ↦ measure_lt_top (Q d) univ⟩
  have hP : (deletionRouteKernel K ∘ₘ ((μ ⊗ₘ R).restrict A)).toSignedMeasure =
      (∑ d, P d).toSignedMeasure := by
    ext S hS
    rw [Measure.toSignedMeasure_apply_measurable hS, Measure.toSignedMeasure_apply_measurable hS,
      deletionRouteKernel_comp_accepted_eq_sum μ R hA K]
  have hQ : (deletionRouteKernel L ∘ₘ ((μ ⊗ₘ R).restrict A)).toSignedMeasure =
      (∑ d, Q d).toSignedMeasure := by
    ext S hS
    rw [Measure.toSignedMeasure_apply_measurable hS, Measure.toSignedMeasure_apply_measurable hS,
      deletionRouteKernel_comp_accepted_eq_sum μ R hA L]
  rw [hP, hQ]
  exact deletionTransport_finiteSum_totalVariation_le P Q ε hε

/-- A common bound on the integrated atom errors scales with accepted mass,
with each individual bound scaled by its original atom probability. -/
theorem deletionRouteKernel_comp_accepted_totalVariation_le_of_uniformAtomVariation
    (μ : Measure E) [IsFiniteMeasure μ] (R : Kernel E D) [IsMarkovKernel R]
    {A : Set (E × D)} (hA : MeasurableSet A)
    (K L : D → Kernel E Y) [∀ d, IsMarkovKernel (K d)] [∀ d, IsMarkovKernel (L d)]
    (ε : ℝ≥0∞)
    (hε : ∀ d,
      (((K d ∘ₘ μ.withDensity (deletionAcceptedRouteAtom R A d))).toSignedMeasure -
        ((L d ∘ₘ μ.withDensity (deletionAcceptedRouteAtom R A d))).toSignedMeasure).totalVariation univ ≤
          ε * (μ.withDensity (deletionAcceptedRouteAtom R A d)) univ) :
    ((deletionRouteKernel K ∘ₘ ((μ ⊗ₘ R).restrict A)).toSignedMeasure -
      (deletionRouteKernel L ∘ₘ ((μ ⊗ₘ R).restrict A)).toSignedMeasure).totalVariation univ ≤
        ε * ((μ ⊗ₘ R).restrict A) univ := by
  have hMass : ((μ ⊗ₘ R).restrict A) univ =
      ∑ d, (μ.withDensity (deletionAcceptedRouteAtom R A d)) univ := by
    simpa only [lintegral_one] using lintegral_restrict_compProd_eq_sum_routeAtoms μ R hA (fun _ ↦ 1)
  calc
    _ ≤ ∑ d, ε * (μ.withDensity (deletionAcceptedRouteAtom R A d)) univ :=
      deletionRouteKernel_comp_accepted_totalVariation_le_of_atomVariation μ R hA K L _ hε
    _ = _ := by rw [hMass, Finset.mul_sum]

end
end BoseEinstein
