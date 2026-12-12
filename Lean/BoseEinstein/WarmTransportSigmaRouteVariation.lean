import BoseEinstein.WarmTransportSigmaAcceptedDraw
import BoseEinstein.WarmTransportSigmaAcceptedVariation
import BoseEinstein.DeletionTransportRouteMixtureVariation

/-! # Compare accepted route atoms over dependent physical strata -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal

noncomputable section

variable {J Y : Type*} {E D : J → Type*}
  [Fintype J] [MeasurableSpace Y] [∀ j, MeasurableSpace (E j)] [∀ j, MeasurableSpace (D j)]

theorem deletionSigmaKernel_comp_environment {H : J → Type*} [∀ j, MeasurableSpace (H j)]
    (w : J → ℝ≥0∞) (ν : ∀ j, Measure (H j)) (K : ∀ j, Kernel (H j) Y) :
    deletionSigmaKernel K ∘ₘ deletionSigmaEnvironment w ν = ∑ j, w j • (K j ∘ₘ ν j) := by
  have h := deletionSigmaKernel_comp_withDensity w ν K (fun _ ↦ 1) (fun _ ↦ measurable_const)
  simp only [withDensity_one] at h
  change (deletionSigmaKernel K ∘ₘ
    (deletionSigmaEnvironment w ν).withDensity (1 : (Σ j, H j) → ℝ≥0∞)) = _ at h
  rwa [withDensity_one] at h

/-- The stratum weights multiply the integrated route variation estimates.
The route output and the held coordinates can have a different type on each stratum. -/
theorem warmTransportSigmaRoute_totalVariation_le
    (w : J → ℝ≥0) (ν : ∀ j, Measure (E j × D j)) [∀ j, IsFiniteMeasure (ν j)]
    (K L : ∀ j, Kernel (E j × D j) Y) [∀ j, IsMarkovKernel (K j)] [∀ j, IsMarkovKernel (L j)]
    (ε : J → ℝ≥0∞)
    (hε : ∀ j, ((K j ∘ₘ ν j).toSignedMeasure - (L j ∘ₘ ν j).toSignedMeasure).totalVariation univ ≤ ε j) :
    let G := deletionSigmaEnvironment (fun j ↦ (w j : ℝ≥0∞)) ν
    let _ : IsFiniteMeasure G := isFiniteMeasure_deletionSigmaEnvironment _ _ (fun _ ↦ ENNReal.coe_ne_top)
    ((deletionSigmaKernel K ∘ₘ G).toSignedMeasure -
      (deletionSigmaKernel L ∘ₘ G).toSignedMeasure).totalVariation univ ≤ ∑ j, (w j : ℝ≥0∞) * ε j := by
  intro G hG
  let P (j : J) := w j • (K j ∘ₘ ν j)
  let Q (j : J) := w j • (L j ∘ₘ ν j)
  let _ : ∀ j, IsFiniteMeasure (P j) := fun j ↦ inferInstanceAs (IsFiniteMeasure (_ • (_ ∘ₘ _)))
  let _ : ∀ j, IsFiniteMeasure (Q j) := fun j ↦ inferInstanceAs (IsFiniteMeasure (_ • (_ ∘ₘ _)))
  let _ : IsFiniteMeasure (∑ j, P j) := ⟨by
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun j _ ↦ measure_lt_top (P j) univ⟩
  let _ : IsFiniteMeasure (∑ j, Q j) := ⟨by
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun j _ ↦ measure_lt_top (Q j) univ⟩
  have hP : (deletionSigmaKernel K ∘ₘ G).toSignedMeasure = (∑ j, P j).toSignedMeasure := by
    ext U hU
    rw [Measure.toSignedMeasure_apply_measurable hU, Measure.toSignedMeasure_apply_measurable hU]
    exact congrArg (fun M : Measure Y ↦ M.real U) (deletionSigmaKernel_comp_environment _ _ K)
  have hQ : (deletionSigmaKernel L ∘ₘ G).toSignedMeasure = (∑ j, Q j).toSignedMeasure := by
    ext U hU
    rw [Measure.toSignedMeasure_apply_measurable hU, Measure.toSignedMeasure_apply_measurable hU]
    exact congrArg (fun M : Measure Y ↦ M.real U) (deletionSigmaKernel_comp_environment _ _ L)
  rw [hP, hQ]
  apply deletionTransport_finiteSum_totalVariation_le
  intro j
  exact (deletionTransport_smul_totalVariation (w j) (K j ∘ₘ ν j) (L j ∘ₘ ν j)).trans_le
    (mul_le_mul' le_rfl (hε j))

/-- Integrated comparisons on the original accepted strata also bound
the two threshold readouts from the common accepted held measure. -/
theorem warmTransportSigmaAcceptedReadout_totalVariation_le_of_strata
    (w : J → ℝ≥0) (ν : ∀ j, Measure (E j)) [∀ j, IsFiniteMeasure (ν j)]
    (R : ∀ j, Kernel (E j) (D j)) [∀ j, IsMarkovKernel (R j)]
    (A : ∀ j, Set (E j × D j)) (hA : ∀ j, MeasurableSet (A j))
    (K L : ∀ j, Kernel (E j × D j) Y) [∀ j, IsMarkovKernel (K j)] [∀ j, IsMarkovKernel (L j)]
    {e δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e)
    {a c : ∀ j, E j → ℝ} (ha : ∀ j, Measurable (a j)) (hc : ∀ j, Measurable (c j))
    (ε : J → ℝ≥0∞) :
    let w' (j : J) := (w j : ℝ≥0∞)
    let weight (j : J) (y : E j) := ENNReal.ofReal (commonDeletionWeight e δ (a j y) (c j y))
    let G (j : J) := (((ν j).withDensity (weight j)) ⊗ₘ R j).restrict (A j)
    ∀ [∀ j, IsFiniteMeasure (G j)],
    (∀ j, ((K j ∘ₘ G j).toSignedMeasure - (L j ∘ₘ G j).toSignedMeasure).totalVariation univ ≤ ε j) →
    let acc := deletionCommonAcceptedEnvironment (deletionSigmaEnvironment w' ν) e δ
      (fun y ↦ a y.1 y.2) (fun y ↦ c y.1 y.2) (fun y ↦ warmTransportRouteAcceptance (R y.1) (A y.1) y.2)
    let _ : IsFiniteMeasure acc := isFiniteMeasure_warmTransportSigmaAcceptedEnvironment w' ν
      (fun _ ↦ ENNReal.coe_ne_top) R A hδ₀ hδ a c
    let _ : IsMarkovKernel (warmTransportSigmaAcceptedReadout R A K) :=
      isMarkovKernel_warmTransportSigmaAcceptedReadout R A hA K
    let _ : IsMarkovKernel (warmTransportSigmaAcceptedReadout R A L) :=
      isMarkovKernel_warmTransportSigmaAcceptedReadout R A hA L
    ((warmTransportSigmaAcceptedReadout R A K ∘ₘ acc).toSignedMeasure -
      (warmTransportSigmaAcceptedReadout R A L ∘ₘ acc).toSignedMeasure).totalVariation univ ≤
        ∑ j, (w j : ℝ≥0∞) * ε j := by
  intro w' weight G hFinite hε acc hAcc hK hL
  let ξ := deletionSigmaEnvironment w' G
  let _ : IsFiniteMeasure ξ := isFiniteMeasure_deletionSigmaEnvironment w' G (fun _ ↦ ENNReal.coe_ne_top)
  have hK' : (warmTransportSigmaAcceptedReadout R A K ∘ₘ acc).toSignedMeasure =
      (deletionSigmaKernel K ∘ₘ ξ).toSignedMeasure := by
    ext U hU
    rw [Measure.toSignedMeasure_apply_measurable hU, Measure.toSignedMeasure_apply_measurable hU]
    exact congrArg (fun M : Measure Y ↦ M.real U)
      (warmTransportSigmaAcceptedReadout_comp w' ν R A hA K e δ ha hc)
  have hL' : (warmTransportSigmaAcceptedReadout R A L ∘ₘ acc).toSignedMeasure =
      (deletionSigmaKernel L ∘ₘ ξ).toSignedMeasure := by
    ext U hU
    rw [Measure.toSignedMeasure_apply_measurable hU, Measure.toSignedMeasure_apply_measurable hU]
    exact congrArg (fun M : Measure Y ↦ M.real U)
      (warmTransportSigmaAcceptedReadout_comp w' ν R A hA L e δ ha hc)
  rw [hK', hL']
  exact warmTransportSigmaRoute_totalVariation_le w G K L ε hε

/-- The full accepted joint draw costs at most the target intensity times
the original held mass. This bounds the contribution of a uniform route error. -/
theorem warmTransportSigmaAcceptedJoint_univ_le
    (w : J → ℝ≥0∞) (ν : ∀ j, Measure (E j)) [∀ j, IsFiniteMeasure (ν j)]
    (R : ∀ j, Kernel (E j) (D j)) [∀ j, IsMarkovKernel (R j)]
    (A : ∀ j, Set (E j × D j)) {e δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e)
    (a c : ∀ j, E j → ℝ) :
    warmTransportSigmaAcceptedJoint w ν R A e δ a c univ ≤
      ENNReal.ofReal e * deletionSigmaEnvironment w ν univ := by
  let weight (j : J) (y : E j) := ENNReal.ofReal (commonDeletionWeight e δ (a j y) (c j y))
  let G (j : J) := (((ν j).withDensity (weight j)) ⊗ₘ R j).restrict (A j)
  have hG (j : J) : G j univ ≤ ENNReal.ofReal e * ν j univ := by
    have hWeight : ∀ y, weight j y ≤ ENNReal.ofReal e := fun y ↦
      ENNReal.ofReal_le_ofReal (commonDeletionWeight_mem_Icc hδ₀ hδ (a j y) (c j y)).2
    have hBase : ((ν j).withDensity (weight j)) univ ≤ ENNReal.ofReal e * ν j univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← lintegral_const]
      exact lintegral_mono hWeight
    change (((ν j).withDensity (weight j)) ⊗ₘ R j).restrict (A j) univ ≤ _
    exact (Measure.restrict_le_self _).trans (Measure.compProd_apply_univ.trans_le hBase)
  change deletionSigmaEnvironment w G univ ≤ ENNReal.ofReal e * deletionSigmaEnvironment w ν univ
  rw [deletionSigmaEnvironment_univ, deletionSigmaEnvironment_univ, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ (mul_le_mul' le_rfl (hG j)).trans_eq (by ac_rfl)

end
end BoseEinstein
