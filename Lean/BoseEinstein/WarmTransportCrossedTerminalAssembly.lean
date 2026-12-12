import BoseEinstein.WarmTransportHighIntensityAssembly
import BoseEinstein.WarmTransportCrossedHeldLabelledReadout
import BoseEinstein.WarmTransportCrossedHeldHitKernel

/-! # Variation of the two canonical deletion laws on a common crossed source -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal NNReal

noncomputable section

open private isFiniteMeasure_warmTransportAcceptedStratum
  from BoseEinstein.WarmTransportSigmaDeletionComparison

set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 6000000

variable {b : Box} {T : Temperature} {k base depth : ℕ}
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)
  (hb : 4 ≤ base) (x y : ℕ → Child base) (quota : ℕ)
  {α q : ℝ} (hα : 0 < α) (hq : 0 < q) (hq₁ : q ≤ 1)
  {sites : Set (Torus b.side)} (hSites : MeasurableSet sites)
  (region : Child (base ^ depth) → Set (Torus b.side)) (low : ℝ)

local notation "X" => Torus b.side
local notation "Y" => WholePeriodCanonicalRemainder b T k
local notation "Index" => WarmTransportCrossedHeldSourceIndex b T k
local notation "Fibre" => WarmTransportCrossedHeldSourceFibre (b := b) (T := T) (k := k)
local notation "ν" => warmTransportCrossedHeldSourceFibreMeasure (T := T) (k := k) v r reg clearance cap visitors q sites
local notation "μ" => warmTransportCrossedHeldSourceMeasure (T := T) (k := k) v r reg clearance cap visitors α q sites
local notation "Closed" => warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q
local notation "R" => warmTransportCrossedHeldSourceLabelledRoute (T := T) (k := k) hb x y quota
  v r reg clearance cap visitors α region hα.le
local notation "A" => warmTransportCrossedHeldSourceLabelledAcceptance (b := b) (T := T) (k := k) (depth := depth) x y
local notation "hA" => measurableSet_warmTransportCrossedHeldSourceLabelledAcceptance
  (b := b) (T := T) (k := k) (depth := depth) x y

omit hα hq hq₁ hSites in
theorem interactionPartitionFunction_pos_of_warmTransportClosedEnvironment
    (hProb : IsProbabilityMeasure Closed) : 0 < interactionPartitionFunction b v T := by
  have hMass := hProb.measure_univ
  by_contra! hZ
  have hz := le_antisymm hZ (interactionPartitionFunction_nonneg b v T)
  have hNorm : wholePeriodCanonicalNormalization b v T = ∞ := by
    have hFactorial : (b.particles.factorial : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    simp [wholePeriodCanonicalNormalization, hz, ENNReal.top_mul, hFactorial]
  unfold warmTransportClosedEnvironmentMeasure at hMass
  rw [deletionSigmaEnvironment_univ] at hMass
  simp_rw [mul_assoc] at hMass
  rw [← Finset.mul_sum, hNorm] at hMass
  replace hMass : ∃ m : ℝ≥0∞, ∞ * m = 1 := ⟨_, hMass⟩
  obtain ⟨m, hm⟩ := hMass
  by_cases h : m = 0
  · simp [h] at hm
  · simp [ENNReal.top_mul h] at hm

/-- Apply the warm total variation estimate directly to the original two
deletion laws, their exact labelled sampler and their original canonical
weights. The rejection input is measured on the physical closed law. -/
theorem warmTransportTerminalDeletionLaw_totalVariation_le_of_crossed
    (hProb : IsProbabilityMeasure Closed)
    (hLeft : torusMeshCell b.side (ancestor x depth) ⊆ sites) (hQuota : 1 < quota)
    (home U : Bool → Set X) (hHome : ∀ a, MeasurableSet (home a)) (hU : ∀ a, MeasurableSet (U a))
    (hVol : ∀ a, 0 < (volume : Measure X).real (U a)) (hSub : ∀ a, home a ⊆ sites)
    (fallback : Measure Y) [IsProbabilityMeasure fallback]
    (c : Bool → ∀ z : Index, Fibre z → ℝ) (hc : ∀ a z, Measurable (c a z))
    (hc₀ : ∀ a z s, 0 ≤ c a z s) {bound : ℝ} (hcBound : ∀ a z s, c a z s ≤ bound)
    {e error clear route errChange : ℝ} (he : 0 < e) (he₁ : e ≤ 1) (hError : 0 < error)
    (hClear₀ : 0 ≤ clear) (hRoute₀ : 0 ≤ route) (hChange₀ : 0 ≤ errChange) :
    let t := min 1 error / 64
    let d (a : Bool) := α * (volume : Measure X).real (U a)
    let P (a : Bool) := warmTransportTerminalDeletionLaw b T k v r reg clearance cap visitors α q (home a) (U a) 1
    ∀ [∀ a, IsFiniteMeasure (P a)],
    let H (a : Bool) := warmTransportCrossedHeldSourceHitKernel (T := T) (k := k) v r reg clearance cap visitors
      hq hq₁ (hHome a) hSites (hU a) (d a)
    let _ : ∀ a z, IsFiniteKernel (H a z) := fun a ↦
      isFiniteKernel_warmTransportCrossedHeldSourceHitKernel v r reg clearance cap visitors
        hq hq₁ (hHome a) hSites (hU a) (mul_pos hα (hVol a))
    let L := warmTransportCrossedHeldSourceLabelledReadout (T := T) (k := k) (depth := depth)
      x y v r reg clearance cap visitors hq hq₁ hSites low fallback
    let _ : ∀ a z, IsMarkovKernel (L a z) := isMarkovKernel_warmTransportCrossedHeldSourceLabelledReadout
      x y v r reg clearance cap visitors hq hq₁ hSites low fallback
    (∀ a, (d a)⁻¹ ≤ t) →
    (∀ a, (∫ z, |(H a z.1 z.2).real univ - e| ∂μ) ≤ t) →
    (∀ a, (∫ z, |c a z.1 z.2 - e| ∂μ) ≤ t) →
    (∫ z, 1 - warmTransportRouteAcceptance (warmTransportRetainedPhysicalKernel b T k r quota
      (depth := depth) hb x y) (Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ) z ∂Closed) ≤ t →
    (∀ a z, ∀ᵐ s ∂ν z, e / 2 ≤ c false z s → e / 2 ≤ c true z s →
      warmTransportRouteAcceptance (R z) (A z) s = 1 →
      let C := warmTransportAcceptedReadout (R z) (A z) (L a z)
      let _ : IsMarkovKernel C := isMarkovKernel_warmTransportAcceptedReadout (R z) (A z) (hA z) (L a z)
      let _ : IsFiniteKernel (warmTransportIntensityKernel C (hc a z)) :=
        isFiniteKernel_warmTransportIntensityKernel C (hc a z) (hcBound a z)
      ((H a z s).toSignedMeasure - (warmTransportIntensityKernel C (hc a z) s).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (clear + route * c a z s)) →
    let _ : ∀ z, IsFiniteMeasure (ν z) :=
      isFiniteMeasure_warmTransportCrossedHeldSourceFibreMeasure v r reg clearance cap visitors hq hq₁ sites
    let G (z : Index) := (((ν z).withDensity fun s ↦ ENNReal.ofReal (commonDeletionWeight e e (c false z s) (c true z s)))
      ⊗ₘ R z).restrict (A z)
    let _ : ∀ z, IsFiniteMeasure (G z) := isFiniteMeasure_warmTransportAcceptedStratum ν R A he.le le_rfl
      (c false) (c true)
    (∀ z, ((L false z ∘ₘ G z).toSignedMeasure - (L true z ∘ₘ G z).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal errChange * G z univ) →
    clear ≤ t → route ≤ t → errChange ≤ t →
    ((P false).toSignedMeasure - (P true).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal error := by
  intro t d P hPFin H hH L hL hLoss hHit hUnary hReject hLocal hν G hG hRoutes hClear hRoute hChange
  let w (z : Index) := (warmTransportCrossedHeldSourceWeight (T := T) (k := k)
    v r reg clearance cap visitors α q sites z).toNNReal
  have hZ := interactionPartitionFunction_pos_of_warmTransportClosedEnvironment v r reg clearance cap visitors hProb
  have hμ : deletionSigmaEnvironment (fun z ↦ (w z : ℝ≥0∞)) ν = μ :=
    deletionSigmaEnvironment_warmTransportCrossedHeldSourceWeight_toNNReal
      v r reg clearance cap visitors hZ α q sites
  let _ : IsProbabilityMeasure (deletionSigmaEnvironment (fun z ↦ (w z : ℝ≥0∞)) ν) :=
    hμ.symm ▸ isProbabilityMeasure_warmTransportCrossedHeldSourceMeasure v r reg clearance cap visitors
      α q hSites hProb
  let reserve (a : Bool) := warmTransportGlobalReservedNamedDeletion (T := T) (k := k)
    v r reg clearance cap visitors α q 1 (home a) (U a)
  have hP (a : Bool) : P a = (deletionSigmaKernel (H a) ∘ₘ μ) + reserve a :=
    warmTransportTerminalDeletionLaw_eq_crossedHeldHitKernel_add_reserved v r reg clearance cap visitors
      α hα hq hq₁ (hHome a) hSites (hU a) (hVol a) (hSub a)
  have hReserve (a : Bool) : reserve a univ ≤ ENNReal.ofReal t := by
    apply (warmTransportGlobalReservedNamedDeletion_univ_le v r reg clearance cap visitors
      hα q 1 (home a) (U a) hProb).trans
    rw [ENNReal.ofReal_one, inv_one, one_mul, ← ENNReal.mul_inv]
    · rw [mul_comm, ← ENNReal.ofReal_toReal (measure_ne_top (volume : Measure X) (U a)),
        ← ENNReal.ofReal_mul hα.le]
      change (ENNReal.ofReal (d a))⁻¹ ≤ ENNReal.ofReal t
      rw [← ENNReal.ofReal_inv_of_pos (show 0 < d a from mul_pos hα (hVol a))]
      exact ENNReal.ofReal_le_ofReal (hLoss a)
    · exact Or.inl (ne_of_gt (ENNReal.toReal_pos_iff.mp (hVol a)).1)
    · exact Or.inl (measure_ne_top _ _)
  have hReject' : (∫ z, 1 - warmTransportRouteAcceptance (R z.1) (A z.1) z.2 ∂μ) ≤ t := by
    rw [integral_one_sub_warmTransportCrossedHeldSourceLabelledRoute_acceptance_eq_original
      hb x y quota v r reg clearance cap visitors α region hα.le q hSites hLeft hQuota hProb]
    exact hReject
  exact warmTransportTwoEndpoint_totalVariation_le_of_highIntensity P reserve w ν R A hA H L c hc hc₀ hcBound
    he he₁ hError hClear₀ hRoute₀ hChange₀
    (fun a ↦ hμ.symm ▸ hP a) hReserve (fun a ↦ hμ.symm ▸ hHit a) (fun a ↦ hμ.symm ▸ hUnary a)
    (hμ.symm ▸ hReject') (fun z ↦ Eventually.of_forall
      (warmTransportCrossedHeldSourceLabelledRoute_acceptance_eq_zero_or_one hb x y quota v r reg clearance
        cap visitors α region hα.le z)) hLocal hRoutes hClear hRoute hChange

end
end BoseEinstein
