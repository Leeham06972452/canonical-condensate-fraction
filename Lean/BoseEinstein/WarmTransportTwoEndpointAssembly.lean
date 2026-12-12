import BoseEinstein.WarmTransportReserveMargin
import BoseEinstein.WarmTransportSigmaDeletionComparison

/-! # Global total variation from the two local warm comparisons -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

open private isFiniteMeasure_warmTransportAcceptedStratum
  from BoseEinstein.WarmTransportSigmaDeletionComparison

noncomputable section

variable {J Y : Type*} {E D : J → Type*}
  [Fintype J] [MeasurableSpace Y] [∀ j, MeasurableSpace (E j)] [∀ j, MeasurableSpace (D j)]

set_option maxHeartbeats 2100000 in
/-- Integrate the moving endpoint comparisons on the original held
probability, restore the reserved contributions, and compare the
two route readouts with their common accepted intensity. -/
theorem warmTransportTwoEndpoint_totalVariation_le
    (P reserve : Bool → Measure Y) [∀ b, IsFiniteMeasure (P b)]
    (w : J → ℝ≥0) (ν : ∀ j, Measure (E j)) [∀ j, IsFiniteMeasure (ν j)]
    (R : ∀ j, Kernel (E j) (D j)) [∀ j, IsMarkovKernel (R j)]
    (A : ∀ j, Set (E j × D j)) (hA : ∀ j, MeasurableSet (A j))
    (H : Bool → ∀ j, Kernel (E j) Y) [∀ b j, IsFiniteKernel (H b j)]
    (L : Bool → ∀ j, Kernel (E j × D j) Y) [∀ b j, IsMarkovKernel (L b j)]
    {G : Set (Σ j, E j)} (hG : MeasurableSet G)
    (c : Bool → ∀ j, E j → ℝ) (hc : ∀ b j, Measurable (c b j)) (hc₀ : ∀ b j x, 0 ≤ c b j x)
    {bound : ℝ} (hcBound : ∀ b j x, c b j x ≤ bound)
    {e δ loss errHit errUnary reject bad clear route change : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) (hLoss : 0 ≤ loss) (hHit : 0 ≤ errHit) (hUnary : 0 ≤ errUnary)
    (hReject₀ : 0 ≤ reject) (hBad₀ : 0 ≤ bad) (hClear : 0 ≤ clear) (hRoute : 0 ≤ route)
    (hChange : 0 ≤ change) :
    let w' (j : J) := (w j : ℝ≥0∞)
    let μ := deletionSigmaEnvironment w' ν
    ∀ [IsProbabilityMeasure μ],
    let accept (x : Σ j, E j) := warmTransportRouteAcceptance (R x.1) (A x.1) x.2
    let a (b : Bool) (x : Σ j, E j) := (H b x.1 x.2).real univ
    let c' (b : Bool) (x : Σ j, E j) := c b x.1 x.2
    (∀ b, P b = (deletionSigmaKernel (H b) ∘ₘ μ) + reserve b) →
    (∀ b, reserve b univ ≤ ENNReal.ofReal loss) →
    (∀ b, Integrable (a b) μ) → (∀ b, Integrable (c' b) μ) →
    (∀ b, (∫ x, |a b x - e| ∂μ) ≤ errHit) → (∀ b, (∫ x, |c' b x - e| ∂μ) ≤ errUnary) →
    (∫ x, 1 - accept x ∂μ) ≤ reject → μ.real Gᶜ ≤ bad →
    (∀ j, ∀ᵐ x ∂ν j, accept ⟨j, x⟩ = 0 ∨ accept ⟨j, x⟩ = 1) →
    (∀ b j, ∀ᵐ x ∂ν j, ⟨j, x⟩ ∈ G → accept ⟨j, x⟩ = 1 →
      let C := warmTransportAcceptedReadout (R j) (A j) (L b j)
      let _ : IsMarkovKernel C := isMarkovKernel_warmTransportAcceptedReadout (R j) (A j) (hA j) (L b j)
      let _ : IsFiniteKernel (warmTransportIntensityKernel C (hc b j)) :=
        isFiniteKernel_warmTransportIntensityKernel C (hc b j) (hcBound b j)
      ((H b j x).toSignedMeasure - (warmTransportIntensityKernel C (hc b j) x).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (clear + route * c b j x)) →
    let G₀ (j : J) := ((((ν j).withDensity fun y ↦ ENNReal.ofReal (commonDeletionWeight e δ (c false j y) (c true j y)))
      ⊗ₘ R j).restrict (A j))
    let _ : ∀ j, IsFiniteMeasure (G₀ j) := isFiniteMeasure_warmTransportAcceptedStratum ν R A hδ₀ hδ
      (c false) (c true)
    (∀ j, ((L false j ∘ₘ G₀ j).toSignedMeasure - (L true j ∘ₘ G₀ j).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal change * G₀ j univ) →
    ((P false).toSignedMeasure - (P true).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (2 * (loss + (clear + route * (e + errUnary) + errHit + errUnary + 2 * e * (reject + bad))) +
        change * e + 10 * errUnary + 2 * e * reject) := by
  intro w' μ hμ accept a c' hP hReserve haI hcI hErrA hErrC hReject hBad hBinary hLocal
    G₀ hG₀ hRoutes
  have he : 0 ≤ e := hδ₀.trans hδ
  let m := clear + route * (e + errUnary) + errHit + errUnary + 2 * e * (reject + bad)
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hMargins (b : Bool) :
      let C := warmTransportSigmaAcceptedReadout R A (L b)
      let _ : IsMarkovKernel C := isMarkovKernel_warmTransportSigmaAcceptedReadout R A hA (L b)
      let μC := μ.withDensity fun x ↦ ENNReal.ofReal (c' b x)
      let _ : IsFiniteMeasure μC := isFiniteMeasure_deletionIntensity μ (hcI b)
        (Eventually.of_forall fun y ↦ hc₀ b y.1 y.2)
      ((P b).toSignedMeasure - (C ∘ₘ μC).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal (loss + m) := by
    intro C hC μC hμC
    have hMoving := warmTransportSigmaEndpointMargin_totalVariation_le w' ν R A hA (H b) (L b) hG
      (hc b) (hc₀ b) (hcBound b) he hClear hRoute (haI b) (hcI b) (hErrA b) (hErrC b) hReject hBad
      hBinary (hLocal b)
    exact warmTransportMargin_totalVariation_le_add_reserved (P b) (deletionSigmaKernel (H b) ∘ₘ μ)
      (C ∘ₘ μC) (reserve b) (hP b) hLoss hm (hReserve b) hMoving
  have h := warmTransportSigmaDeletion_totalVariation_le (P false) (P true) w ν R A hA (L false) (L true)
    (hc false) (hc true)
    (fun j ↦ Eventually.of_forall (hc₀ false j)) (fun j ↦ Eventually.of_forall (hc₀ true j))
    hδ₀ hδ (add_nonneg hLoss hm) (add_nonneg hLoss hm) hChange (hcI false) (hcI true)
    (hErrC false) (hErrC true) hReject (hMargins false) (hMargins true) hRoutes
  refine h.trans_eq ?_
  dsimp only [m]
  congr 1
  ring

end
end BoseEinstein
