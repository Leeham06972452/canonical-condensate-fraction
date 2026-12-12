import BoseEinstein.CanonicalSubperiodTerminalAcceptedRectangle
import BoseEinstein.CanonicalSubperiodTerminalCellReplacement
import BoseEinstein.CanonicalSubperiodTerminalPhysicalSampler
import BoseEinstein.CanonicalSubperiodTerminalNativeRouteTV

/-! # The terminal rectangle bound on the physical cell environment -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "κ" => canonicalSubperiodRemainderReference b l hr v T
local notation "ν[" q "," hm "]" => canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity clearance
  anchorCap visitorCap baseline fill T q hm
local notation "E[" k "]" => CanonicalSubperiodPairCellFibre b (Sigma.fst k) (Sigma.snd k)
local notation "keep" => subperiodTerminalSiteRetention
local notation "retained" => canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "weight" => subperiodTerminalAssignmentWeight v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "prob" => subperiodTerminalActualCellProbability v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "unary" => subperiodTerminalRetainedUnaryDensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "intensity" => canonicalSubperiodTerminalIntensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "L[" hm "," α "," site "," Q "]" => intensity hm site (α * Measure.real (volume : Measure Pos) Q) Q
local notation "fixed" => canonicalSubperiodPairCellFixedRootEndpointLaw

/-- The profile bound and the per-label probability error at a terminal endpoint. -/
structure CanonicalSubperiodTerminalEndpointBounds {m : ℕ} (site : Child m) (Q : Set Pos)
    (q α profileCost cellError replacementCost : ℝ) : Prop where
  profile : ∀ᵐ p : Ω ∂κ, ∀ x ∈ Q, retained (keep site) q p x ≤
    profileCost * ∫ y, retained (keep site) q p y ∂terminalEndpointMeasure volume Q
  replacement : ∀ᵐ p : Ω ∂κ, ∀ a ∈ keep site p.1 p.2,
    (0 < ∫ x, (weight p.1 p.2 a q x).toReal) →
    |prob p.1 p.2 a q Q - ∫ x in Q, unary p.1 p.2 a (torusMeshWidth b.side m) x| ≤ cellError
  cost_nonneg : 0 ≤ replacementCost
  cost : cellError / (α * (volume : Measure Pos).real Q) *
    (∫ p, (∫ x, retained (keep site) q p x) ∂κ) ≤ replacementCost

set_option maxHeartbeats 1600000 in
/-- Bounds on the physical cell intensities and route samplers give a
rectangle inequality for the canonical open-cycle kernel. -/
theorem canonicalTerminalRectangle_ge_of_subperiodPhysicalSamplers
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    (hSide : r ≤ b.side.val ^ 2) (hN : 0 < b.particles)
    (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
      (root : Fin b.particles) (hRoot : root ∉ F) (x y : Pos),
      SubperiodSplitDeficitBoundAE b root v l hr τ σ F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill ε x y)
    {m : ℕ} (hm : 0 < m) (siteU siteV : Child m)
    {U V : Set Pos} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hvolU : 0 < (volume : Measure Pos).real U) (hvolV : 0 < (volume : Measure Pos).real V)
    {α D : ℝ} (hα : 0 < α) (hD : 0 < D)
    (accept : CanonicalSubperiodTerminalExterior b m → ℝ) (hAccept : Measurable accept)
    (hProb : ∀ᵐ e ∂ν[q,hm], accept e ∈ Icc (0 : ℝ) 1)
    {e δ errU errV reject routeError localU localV replU replV : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) (hRouteError : 0 ≤ routeError)
    (hErrU : (∫ y, |L[hm,α,siteU,U] y - e| ∂ν[q,hm]) ≤ errU)
    (hErrV : (∫ y, |L[hm,α,siteV,V] y - e| ∂ν[q,hm]) ≤ errV)
    (hReject : (∫ y, 1 - accept y ∂ν[q,hm]) ≤ reject)
    (hBoundsU : CanonicalSubperiodTerminalEndpointBounds b v T l hr radius regularity clearance anchorCap
      visitorCap baseline fill siteU U q α D localU replU)
    (hBoundsV : CanonicalSubperiodTerminalEndpointBounds b v T l hr radius regularity clearance anchorCap
      visitorCap baseline fill siteV V q α D localV replV) :
    let Γ (k : CanonicalSubperiodTerminalCellIndex b m) := canonicalSubperiodTerminalGibbsKernel b k.1 v l hr
      radius regularity clearance anchorCap visitorCap baseline fill hl hSide q hm k.2
    let _ : ∀ k, IsMarkovKernel (Γ k) := fun k ↦ isMarkovKernel_canonicalSubperiodTerminalGibbsKernel b k.1 v l hr
      radius regularity clearance anchorCap visitorCap baseline fill hl hSide q hm k.2
    (∀ k, ∀ᵐ x ∂canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance
      anchorCap visitorCap baseline fill q hm k,
      0 < commonDeletionWeight e δ (L[hm,α,siteU,U] ⟨k, x⟩) (L[hm,α,siteV,V] ⟨k, x⟩) * accept ⟨k, x⟩ →
        ∀ root, ((fixed b k.1 v hr radius regularity clearance anchorCap visitorCap baseline fill hm k.2
          (Γ k) siteU (α * (volume : Measure Pos).real U) U x root) -
          (fixed b k.1 v hr radius regularity clearance anchorCap visitorCap baseline fill hm k.2
            (Γ k) siteV (α * (volume : Measure Pos).real V) V x root)).totalVariation univ ≤ ENNReal.ofReal routeError) →
    let μ := uniformInsertedRoot b.side
    ENNReal.ofReal (α * ((e - 2 * (errU + errV) - e * reject - e * routeError / 2 - replU - replV) / D)) *
        (μ U * μ V) ≤ ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ := by
  intro Γ hΓ hTV μ
  let fallback := canonicalSubperiodZeroIntensityRemainder b hN
  let K (site : Child m) (Q : Set Pos) := canonicalSubperiodTerminalPhysicalSampler b v l hr radius regularity
    clearance anchorCap visitorCap baseline fill hl hSide q hm site (α * (volume : Measure Pos).real Q) Q fallback
  let K₁ := K siteU U
  let K₂ := K siteV V
  have hMarkovU : ∀ k, IsMarkovKernel (K₁ k) := isMarkovKernel_canonicalSubperiodTerminalPhysicalSampler b v l hr
    radius regularity clearance anchorCap visitorCap baseline fill hl hSide q hm siteU (mul_pos hα hvolU).le U fallback
  have hMarkovV : ∀ k, IsMarkovKernel (K₂ k) := isMarkovKernel_canonicalSubperiodTerminalPhysicalSampler b v l hr
    radius regularity clearance anchorCap visitorCap baseline fill hl hSide q hm siteV (mul_pos hα hvolV).le V fallback
  have hK₁ := canonicalSubperiodTerminalPhysicalSampler_matches b v l hr radius regularity clearance anchorCap
    visitorCap baseline fill hl hSide q hm siteU (mul_pos hα hvolU).le U (canonicalSubperiodZeroIntensityRemainder b hN)
  have hK₂ := canonicalSubperiodTerminalPhysicalSampler_matches b v l hr radius regularity clearance anchorCap
    visitorCap baseline fill hl hSide q hm siteV (mul_pos hα hvolV).le V (canonicalSubperiodZeroIntensityRemainder b hN)
  have hν : IsProbabilityMeasure ν[q,hm] :=
    isProbabilityMeasure_canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill T hl ht hZ hRange hRad hε hq hq₁ hScale hqSmall
      (fun τ σ F root hRoot x ↦ hMean τ σ F root hRoot x x) hm
  have hMarginal (x y : Pos) (root : Fin b.particles) (F : Finset (Fin b.particles))
      (hRoot : root ∉ F) (τ σ : Equiv.Perm (Fin b.particles)) :=
    SubperiodSplitDeficitBoundAE.projects b root v l hr τ σ F radius regularity clearance anchorCap
      visitorCap baseline fill hl hRoot x y hRange hRad hε hq hq₁ hScale hqSmall (hMean τ σ F root hRoot x y)
  have hμ₀ {Q : Set Pos} (hQ : 0 < (volume : Measure Pos).real Q) : μ Q ≠ 0 := by
    change uniformInsertedRoot b.side Q ≠ 0
    rw [uniformInsertedRoot, Measure.smul_apply, smul_eq_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (fun h ↦ hQ.ne' (by rw [measureReal_def, h, ENNReal.toReal_zero]))
  have hI (site : Child m) {Q : Set Pos} (hQ : 0 < (volume : Measure Pos).real Q) :=
    integrable_canonicalSubperiodTerminalIntensity v hr radius regularity clearance anchorCap visitorCap
      baseline fill hm site (mul_pos hα hQ) Q ν[q,hm]
  have h₀ (site : Child m) {Q : Set Pos} (hQ : 0 < (volume : Measure Pos).real Q) :
      ∀ᵐ y ∂ν[q,hm], 0 ≤ L[hm,α,site,Q] y := Filter.Eventually.of_forall fun y ↦
    (canonicalSubperiodTerminalIntensity_mem_Icc v hr radius regularity clearance anchorCap visitorCap
      baseline fill hm site (mul_pos hα hQ) Q y).1
  have hTV' : ∀ᵐ y ∂ν[q,hm], 0 < commonDeletionWeight e δ (L[hm,α,siteU,U] y) (L[hm,α,siteV,V] y) * accept y →
      (((deletionSigmaKernel K₁) y).toSignedMeasure - ((deletionSigmaKernel K₂) y).toSignedMeasure).totalVariation
        univ ≤ ENNReal.ofReal routeError := by
    rw [canonicalSubperiodTerminalCellEnvironment_eq_sigma]
    apply deletionSigmaEnvironment_ae
    intro k
    filter_upwards [hTV k] with x hx
    intro hp
    let a := L[hm,α,siteU,U] ⟨k, x⟩
    let c := L[hm,α,siteV,V] ⟨k, x⟩
    have hw₀ := (commonDeletionWeight_mem_Icc hδ₀ hδ a c).1
    have hw : 0 < commonDeletionWeight e δ a c := lt_of_le_of_ne hw₀ (fun hz ↦ by
      change 0 < commonDeletionWeight e δ a c * accept ⟨k, x⟩ at hp
      rw [← hz, zero_mul] at hp
      exact lt_irrefl 0 hp)
    have hpos : 0 < a ∧ 0 < c := by
      unfold commonDeletionWeight at hw
      split at hw
      · exact ⟨hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
          hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
      · exact (lt_irrefl 0 hw).elim
    exact canonicalSubperiodPairCellEndpointSampler_totalVariation_le_of_fixedRoots b k.1 v hr radius regularity
      clearance anchorCap visitorCap baseline fill hm k.2 (Γ k) siteU siteV (mul_pos hα hvolU).le
      (mul_pos hα hvolV).le U V fallback x hpos.1 hpos.2 (hx hp)
  have hError : ENNReal.ofReal e * (∫⁻ _, ENNReal.ofReal routeError ∂ν[q,hm]) ≤
      ENNReal.ofReal (e * routeError) := by
    rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul (hδ₀.trans hδ)]
  have hMeas (site : Child m) (Q : Set Pos) := measurable_canonicalSubperiodTerminalIntensity v hr
    radius regularity clearance anchorCap visitorCap baseline fill hm site (α * (volume : Measure Pos).real Q) Q
  exact canonicalTerminalRectangle_ge_of_subperiodAcceptedEnvironments b v T l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl ht hZ hq (hq₁.trans (by norm_num)) hU hV (hμ₀ hvolU) (hμ₀ hvolV)
    (fun _ _ _ _ i F hF τ σ x y _ ↦ hMarginal x y i F hF τ σ)
    (keep siteU) (keep siteV) (measurableSet_mem_subperiodTerminalSiteRetention siteU)
    (measurableSet_mem_subperiodTerminalSiteRetention siteV) hα hD ν[q,hm] (deletionSigmaKernel K₁) (deletionSigmaKernel K₂)
    (hMeas siteU U) (hMeas siteV V) hAccept (hI siteU hvolU) (hI siteV hvolV) (h₀ siteU hvolU) (h₀ siteV hvolV) hProb
    hδ₀ hδ hBoundsU.cost_nonneg hBoundsV.cost_nonneg (mul_nonneg (hδ₀.trans hδ) hRouteError)
    hErrU hErrV hReject (fun _ ↦ ENNReal.ofReal routeError) hError hTV'
    hBoundsU.profile hBoundsV.profile
    ((canonicalSubperiodTerminalCellKernel_totalVariation_le b v T l hr radius regularity clearance anchorCap
      visitorCap baseline fill hl hZ hq (hq₁.trans (by norm_num)) hm siteU hα U hvolU inferInstance K₁ hK₁
      hBoundsU.replacement).trans (ENNReal.ofReal_le_ofReal hBoundsU.cost))
    ((canonicalSubperiodTerminalCellKernel_totalVariation_le b v T l hr radius regularity clearance anchorCap
      visitorCap baseline fill hl hZ hq (hq₁.trans (by norm_num)) hm siteV hα V hvolV inferInstance K₂ hK₂
      hBoundsV.replacement).trans (ENNReal.ofReal_le_ofReal hBoundsV.cost))

end
end BoseEinstein
