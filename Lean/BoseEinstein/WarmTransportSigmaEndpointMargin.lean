import BoseEinstein.WarmTransportMarginGoodHeldSet
import BoseEinstein.WarmTransportSigmaAcceptedDraw

/-! # The intensity-weighted endpoint margin on the original held strata -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {J Y : Type*} {E D : J → Type*}
  [Fintype J] [MeasurableSpace Y] [∀ j, MeasurableSpace (E j)] [∀ j, MeasurableSpace (D j)]

instance isFiniteKernel_deletionSigmaKernel (K : ∀ j, Kernel (E j) Y)
    [∀ j, IsFiniteKernel (K j)] : IsFiniteKernel (deletionSigmaKernel K) := by
  classical
  refine ⟨⟨∑ j, (K j).bound, ENNReal.sum_lt_top.mpr fun j _ ↦ Kernel.bound_lt_top _, ?_⟩⟩
  intro x
  exact ((K x.1).measure_le_bound x.2 univ).trans
    (Finset.single_le_sum (fun j _ ↦ bot_le (a := (K j).bound)) (Finset.mem_univ x.1))

omit [Fintype J] in
private theorem warmTransportRouteAcceptance_unit {G : Set (Σ j, E j)}
    (R : Kernel (Σ j, E j) Unit) (x : Σ j, E j) [IsMarkovKernel R] :
    warmTransportRouteAcceptance R (Prod.fst ⁻¹' G) x = G.indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ G
  · have h : (Prod.mk x : Unit → (Σ j, E j) × Unit) ⁻¹' (Prod.fst ⁻¹' G) = univ := by
      ext d
      simp [hx]
    rw [warmTransportRouteAcceptance, h, probReal_univ, indicator_of_mem hx]
  · have h : (Prod.mk x : Unit → (Σ j, E j) × Unit) ⁻¹' (Prod.fst ⁻¹' G) = ∅ := by
      ext d
      simp [hx]
    rw [warmTransportRouteAcceptance, h, measureReal_empty, indicator_of_notMem hx]

set_option maxHeartbeats 1550000 in
/-- A fixed endpoint orientation can have different held coordinates and
different route types in different strata. After summing their original
weights, the two exceptional costs are the actual route rejection integral
and the probability of the bad held set. -/
theorem warmTransportSigmaEndpointMargin_totalVariation_le
    (w : J → ℝ≥0∞) (ν : ∀ j, Measure (E j))
    (R : ∀ j, Kernel (E j) (D j)) [∀ j, IsMarkovKernel (R j)]
    (A : ∀ j, Set (E j × D j)) (hA : ∀ j, MeasurableSet (A j))
    (H : ∀ j, Kernel (E j) Y) [∀ j, IsFiniteKernel (H j)]
    (L : ∀ j, Kernel (E j × D j) Y) [∀ j, IsMarkovKernel (L j)]
    {G : Set (Σ j, E j)} (hG : MeasurableSet G)
    {c : ∀ j, E j → ℝ} (hc : ∀ j, Measurable (c j)) (hc₀ : ∀ j x, 0 ≤ c j x)
    {bound : ℝ} (hcBound : ∀ j x, c j x ≤ bound)
    {e errK errL reject bad clear route : ℝ} (he : 0 ≤ e) (hClear : 0 ≤ clear) (hRoute : 0 ≤ route) :
    let μ := deletionSigmaEnvironment w ν
    ∀ [IsProbabilityMeasure μ],
    let accept (x : Σ j, E j) := warmTransportRouteAcceptance (R x.1) (A x.1) x.2
    let a (x : Σ j, E j) := (H x.1 x.2).real univ
    let c' (x : Σ j, E j) := c x.1 x.2
    (haI : Integrable a μ) → (hcI : Integrable c' μ) →
    (∫ x, |a x - e| ∂μ) ≤ errK → (∫ x, |c' x - e| ∂μ) ≤ errL →
    (∫ x, 1 - accept x ∂μ) ≤ reject → μ.real Gᶜ ≤ bad →
    (∀ j, ∀ᵐ x ∂ν j, accept ⟨j, x⟩ = 0 ∨ accept ⟨j, x⟩ = 1) →
    (∀ j, ∀ᵐ x ∂ν j, ⟨j, x⟩ ∈ G → accept ⟨j, x⟩ = 1 →
      let C := warmTransportAcceptedReadout (R j) (A j) (L j)
      let _ : IsMarkovKernel C := isMarkovKernel_warmTransportAcceptedReadout (R j) (A j) (hA j) (L j)
      let _ : IsFiniteKernel (warmTransportIntensityKernel C (hc j)) :=
        isFiniteKernel_warmTransportIntensityKernel C (hc j) (hcBound j)
      ((H j x).toSignedMeasure - (warmTransportIntensityKernel C (hc j) x).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (clear + route * c j x)) →
    let μC := μ.withDensity fun x ↦ ENNReal.ofReal (c' x)
    let _ : IsFiniteMeasure μC := isFiniteMeasure_deletionIntensity μ hcI
      (Eventually.of_forall fun x ↦ hc₀ x.1 x.2)
    let C := warmTransportSigmaAcceptedReadout R A L
    let _ : IsMarkovKernel C := isMarkovKernel_warmTransportSigmaAcceptedReadout R A hA L
    ((deletionSigmaKernel H ∘ₘ μ).toSignedMeasure - (C ∘ₘ μC).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (clear + route * (e + errL) + errK + errL + 2 * e * (reject + bad)) := by
  intro μ hμ accept a c' haI hcI hErrK hErrL hReject hBad hBinary hLocal μC hMC C hC
  have hMeas : Measurable accept := measurable_deletionSigmaFamily fun j ↦
    measurable_warmTransportRouteAcceptance (R j) (A j) (hA j)
  let S := {x | accept x = 1}
  let R₀ : Kernel (Σ j, E j) Unit := Kernel.const _ (Measure.dirac ())
  let A₀ : Set ((Σ j, E j) × Unit) := Prod.fst ⁻¹' S
  have hA₀ : MeasurableSet A₀ := measurable_fst (measurableSet_eq_fun hMeas measurable_const)
  have hBinary' : ∀ᵐ x ∂μ, accept x = 0 ∨ accept x = 1 :=
    deletionSigmaEnvironment_ae (P := fun x ↦ accept x = 0 ∨ accept x = 1) hBinary
  have hEq : ∀ᵐ x ∂μ, warmTransportRouteAcceptance R₀ A₀ x = accept x := by
    filter_upwards [hBinary'] with x hx
    rw [warmTransportRouteAcceptance_unit]
    rcases hx with hx | hx
    · rw [indicator_of_notMem (show x ∉ S from fun h ↦ zero_ne_one (hx.symm.trans h)), hx]
    · exact (indicator_of_mem (show x ∈ S from hx) _).trans hx.symm
  have hReject₀ : (∫ x, 1 - warmTransportRouteAcceptance R₀ A₀ x ∂μ) ≤ reject := by
    rwa [integral_congr_ae (hEq.mono fun _ hx ↦ congrArg ((1 : ℝ) - ·) hx)]
  have hBinary₀ : ∀ᵐ x ∂μ, warmTransportRouteAcceptance R₀ A₀ x = 0 ∨ warmTransportRouteAcceptance R₀ A₀ x = 1 := by
    filter_upwards [hEq, hBinary'] with x heq hx
    rwa [heq]
  have hcM : Measurable c' := measurable_deletionSigmaFamily hc
  let _ : IsFiniteKernel (warmTransportIntensityKernel C hcM) :=
    isFiniteKernel_warmTransportIntensityKernel C hcM (fun x ↦ hcBound x.1 x.2)
  have hPoint' : ∀ᵐ x ∂μ, x ∈ G → accept x = 1 →
      ((deletionSigmaKernel H x).toSignedMeasure -
        (warmTransportIntensityKernel C hcM x).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (clear + route * c' x) := by
    apply deletionSigmaEnvironment_ae
    exact hLocal
  have hPoint : ∀ᵐ x ∂μ, x ∈ G → warmTransportRouteAcceptance R₀ A₀ x = 1 →
      ((deletionSigmaKernel H x).toSignedMeasure -
        (warmTransportIntensityKernel C hcM x).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (clear + route * c' x) := by
    filter_upwards [hEq, hPoint'] with x hx h hg ha
    exact h hg (hx.symm.trans ha)
  exact warmTransportMargin_comp_totalVariation_le μ R₀ hA₀ hG (deletionSigmaKernel H) C hcM
    (fun x ↦ hc₀ x.1 x.2) (fun x ↦ hcBound x.1 x.2) he hClear hRoute haI hcI hErrK hErrL
    hReject₀ hBad hBinary₀ hPoint

end
end BoseEinstein
