import BoseEinstein.WarmTransportAcceptedReadoutTV
import BoseEinstein.DeletionTransportSigmaRefinement

/-! # Accepted warm route draws on measured retained strata -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

variable {J Y : Type*} {E D : J → Type*}
  [Fintype J] [∀ j, MeasurableSpace (E j)] [∀ j, MeasurableSpace (D j)] [MeasurableSpace Y]

/-- Condition on route acceptance separately in each retained stratum. -/
def warmTransportSigmaAcceptedReadout (R : ∀ j, Kernel (E j) (D j)) [∀ j, IsMarkovKernel (R j)]
    (A : ∀ j, Set (E j × D j))
    (L : ∀ j, Kernel (E j × D j) Y) : Kernel (Σ j, E j) Y :=
  deletionSigmaKernel (fun j ↦ warmTransportAcceptedReadout (R j) (A j) (L j))

omit [Fintype J] in
theorem isMarkovKernel_warmTransportSigmaAcceptedReadout (R : ∀ j, Kernel (E j) (D j))
    [∀ j, IsMarkovKernel (R j)] (A : ∀ j, Set (E j × D j)) (hA : ∀ j, MeasurableSet (A j))
    (L : ∀ j, Kernel (E j × D j) Y) [∀ j, IsMarkovKernel (L j)] :
    IsMarkovKernel (warmTransportSigmaAcceptedReadout R A L) := by
  let _ (j : J) := isMarkovKernel_warmTransportAcceptedReadout (R j) (A j) (hA j) (L j)
  unfold warmTransportSigmaAcceptedReadout
  infer_instance

/-- The actual accepted law retains the stratum, the held coordinates,
and the route outcome with its original joint weight. -/
def warmTransportSigmaAcceptedJoint (w : J → ℝ≥0∞) (ν : ∀ j, Measure (E j))
    (R : ∀ j, Kernel (E j) (D j)) (A : ∀ j, Set (E j × D j))
    (e δ : ℝ) (a c : ∀ j, E j → ℝ) : Measure (Σ j, E j × D j) :=
  deletionSigmaEnvironment w fun j ↦
    (((ν j).withDensity (fun y ↦ ENNReal.ofReal (commonDeletionWeight e δ (a j y) (c j y)))) ⊗ₘ R j).restrict (A j)

/-- Projecting the accepted joint law is exactly the same as first forming
the accepted held measure and drawing its conditional accepted route. -/
theorem warmTransportSigmaAcceptedReadout_comp (w : J → ℝ≥0∞) (ν : ∀ j, Measure (E j))
    [∀ j, IsFiniteMeasure (ν j)] (R : ∀ j, Kernel (E j) (D j)) [∀ j, IsMarkovKernel (R j)]
    (A : ∀ j, Set (E j × D j)) (hA : ∀ j, MeasurableSet (A j))
    (L : ∀ j, Kernel (E j × D j) Y) [∀ j, IsMarkovKernel (L j)] (e δ : ℝ)
    {a c : ∀ j, E j → ℝ} (ha : ∀ j, Measurable (a j)) (hc : ∀ j, Measurable (c j)) :
    let accept (z : Σ j, E j) := warmTransportRouteAcceptance (R z.1) (A z.1) z.2
    let μ := deletionSigmaEnvironment w ν
    let acc := deletionCommonAcceptedEnvironment μ e δ (fun z ↦ a z.1 z.2) (fun z ↦ c z.1 z.2) accept
    warmTransportSigmaAcceptedReadout R A L ∘ₘ acc =
      deletionSigmaKernel L ∘ₘ warmTransportSigmaAcceptedJoint w ν R A e δ a c := by
  intro accept μ acc
  let mass (j : J) (y : E j) :=
    ENNReal.ofReal (commonDeletionWeight e δ (a j y) (c j y) * warmTransportRouteAcceptance (R j) (A j) y)
  have hMass (j : J) : Measurable (mass j) :=
    ((measurable_commonDeletionWeight (ha j) (hc j)).mul
      (measurable_warmTransportRouteAcceptance (R j) (A j) (hA j))).ennreal_ofReal
  let G (j : J) := (((ν j).withDensity (fun y ↦ ENNReal.ofReal (commonDeletionWeight e δ (a j y) (c j y)))) ⊗ₘ
    R j).restrict (A j)
  change deletionSigmaKernel _ ∘ₘ (deletionSigmaEnvironment w ν).withDensity (fun z ↦ mass z.1 z.2) =
    deletionSigmaKernel L ∘ₘ deletionSigmaEnvironment w G
  have hG : deletionSigmaKernel L ∘ₘ deletionSigmaEnvironment w G = ∑ j, w j • (L j ∘ₘ G j) := by
    have h := deletionSigmaKernel_comp_withDensity w G L (fun _ ↦ 1) (fun _ ↦ measurable_const)
    simp only [withDensity_one] at h
    change (deletionSigmaKernel L ∘ₘ (deletionSigmaEnvironment w G).withDensity
      (1 : (Σ j, E j × D j) → ℝ≥0∞)) = _ at h
    rwa [withDensity_one] at h
  rw [deletionSigmaKernel_comp_withDensity w ν _ mass hMass, hG]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun μ ↦ w j • μ)
    (warmTransportAcceptedReadout_comp (R j) (A j) (ν j) (hA j) (L j) e δ (ha j) (hc j))

end
end BoseEinstein
