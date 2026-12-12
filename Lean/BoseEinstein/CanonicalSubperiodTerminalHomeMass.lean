import BoseEinstein.CanonicalSubperiodTerminalHomeSupport
import BoseEinstein.CanonicalSubperiodTerminalUnaryIntegrability
import BoseEinstein.OpenArmCanonicalSubperiodDiagonalUpper
import BoseEinstein.OpenArmCanonicalSubperiodTaggedDeletionMass

/-! # Uniform integrated retained mass at one terminal home site -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "P" => Equiv.Perm (Fin b.particles)
local notation "Ω" => SubperiodRemainder b
local notation "κ" => canonicalSubperiodRemainderReference b l hr v T
local notation "retained" => canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "grouped" => canonicalSubperiodGroupedDensity b l hr v radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "affinity" => canonicalSubperiodRecordedAffinity b v l hr radius regularity clearance
  anchorCap visitorCap baseline fill T

set_option maxHeartbeats 1550000 in
/-- The integrated actual retained mass at one home site is bounded by
the full canonical phase-zero particle density times the volume of its
physical reach. The bound uses the real retained profile in the cost
term of the terminal cell rectangle. -/
theorem canonicalSubperiodTerminalRetainedHomeMass_le_of_marginals
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    (hRadius : 0 ≤ radius) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {m : ℕ} (hm : 0 < m) (site : Fin 3 → Fin m)
    (hMarginal : ∀ x ∈ subperiodTerminalHomeSupport b.side site radius,
      ∀ (i : Fin b.particles) (F : Finset (Fin b.particles)) (hF : i ∉ F) (τ σ : P),
      SubperiodSplitPositiveBranchProjects b i v l hr τ σ F hF radius regularity clearance
        anchorCap visitorCap baseline fill q x x) :
    (∫ p, (∫ x, retained (subperiodTerminalSiteRetention site) q p x) ∂κ) ≤
      ((b.particles : ℝ) / b.side.val ^ 3) * (4 * Real.pi * (6 * radius + torusMeshWidth b.side m) ^ 3) := by
  let A := subperiodTerminalHomeSupport b.side site radius
  let f (p : Ω × X) := retained (subperiodTerminalSiteRetention site) q p.1 p.2
  let g (p : Ω × X) := ENNReal.ofReal (f p)
  let ρ : ℝ := (b.particles : ℝ) / b.side.val ^ 3
  let _ : IsFiniteMeasure κ := isFiniteMeasure_canonicalSubperiodRemainderReference b l hr v T hl hZ
  have hA : MeasurableSet A := measurableSet_deletionTorusExclusionBall _ _ _
  have hf : Measurable f := measurable_canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance
    anchorCap visitorCap baseline fill _ (measurableSet_mem_subperiodTerminalSiteRetention site) q
  have h0 (p : Ω) (x : X) : 0 ≤ f (p, x) :=
    canonicalSubperiodTerminalRetainedDensity_nonneg v l hr radius regularity clearance anchorCap visitorCap
      baseline fill _ q p x
  have hZero (p : Ω) (x : X) (hx : x ∉ A) : f (p, x) = 0 :=
    canonicalSubperiodTerminalRetainedDensity_eq_zero_off_homeSupport v l hr radius regularity clearance anchorCap
      visitorCap baseline fill hm site q p x hx
  have hI := canonicalSubperiodTerminalRetainedDensity_integrable_measure b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl T hZ hq hq₁ (subperiodTerminalSiteRetention site)
    (measurableSet_mem_subperiodTerminalSiteRetention site) (volume : Measure X)
  have hInner (p : Ω) : ENNReal.ofReal (∫ x, f (p, x)) = ∫⁻ x in A, g (p, x) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hI.1 p) (Filter.Eventually.of_forall (h0 p)), ← lintegral_indicator hA]
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (f (p, x)) = A.indicator (fun x ↦ g (p, x)) x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hZero p x hx, ENNReal.ofReal_zero]
  have hOuter : ENNReal.ofReal (∫ p, (∫ x, f (p, x)) ∂κ) = ∫⁻ x in A, ∫⁻ p, g (p, x) ∂κ := by
    rw [ofReal_integral_eq_lintegral_ofReal hI.2 (Filter.Eventually.of_forall fun p ↦ integral_nonneg (h0 p))]
    change (∫⁻ p, ENNReal.ofReal (∫ x, f (p, x)) ∂κ) = _
    simp_rw [hInner]
    exact lintegral_lintegral_swap hf.ennreal_ofReal.aemeasurable
  have hDiag (x : X) : (∫⁻ p, g (p, x) ∂κ) ≤ affinity q x x := by
    rw [← lintegral_canonicalSubperiodGrouped_diagonal_eq b v l hr radius regularity clearance anchorCap visitorCap
      baseline fill T hl q x]
    exact lintegral_mono fun p ↦ ofReal_canonicalSubperiodTerminalRetainedDensity_le_grouped
      v l hr radius regularity clearance anchorCap visitorCap baseline fill _ q p x
  have hρ : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) (pow_nonneg b.side.property.le _)
  have hR : 0 ≤ ρ * (volume : Measure X).real A := mul_nonneg hρ measureReal_nonneg
  have hSupportMass : (∫ p, (∫ x, f (p, x)) ∂κ) ≤ ρ * (volume : Measure X).real A := by
    apply (ENNReal.ofReal_le_ofReal_iff hR).mp
    rw [hOuter]
    calc
      _ ≤ ∫⁻ x in A, affinity q x x := lintegral_mono hDiag
      _ ≤ ∫⁻ x in A, canonicalSubperiodSurvivingRootKernel b v T l hr x x radius regularity clearance
          anchorCap visitorCap baseline fill := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hA] with x hx
        exact canonicalSubperiodRecordedAffinity_diag_le_survivor_of_marginals b v T l hr radius regularity
          clearance anchorCap visitorCap baseline fill hl q x (hMarginal x hx)
      _ ≤ _ := lintegral_canonicalSubperiodSurvivingRootKernel_diag_le_density b v T l hr radius regularity
        clearance anchorCap visitorCap baseline fill hl ht hZ A hA
  have hReach : 0 ≤ 6 * radius + torusMeshWidth b.side m := by
    unfold torusMeshWidth
    exact add_nonneg (mul_nonneg (by norm_num) hRadius) (div_nonneg b.side.property.le (Nat.cast_nonneg _))
  exact hSupportMass.trans (mul_le_mul_of_nonneg_left
    (volume_deletionTorusExclusionBall_le b.side (torusMeshCenter b.side site) hReach)
    hρ)

set_option maxHeartbeats 1250000 in
/-- The actual almost-everywhere split mean hypotheses used by the
terminal rectangle imply the uniform upper bound on its retained mass. -/
theorem canonicalSubperiodTerminalRetainedHomeMass_le
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    (hRange : confinementRange v ≤ radius) (hRadius : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    {m : ℕ} (hm : 0 < m) (site : Fin 3 → Fin m)
    (hMean : ∀ (τ σ : P) (F : Finset (Fin b.particles)) (i : Fin b.particles) (hF : i ∉ F)
      (x : X), SubperiodSplitDeficitBoundAE b i v l hr τ σ F hF radius regularity clearance
        anchorCap visitorCap baseline fill ε x x) :
    (∫ p, (∫ x, retained (subperiodTerminalSiteRetention site) q p x) ∂κ) ≤
      ((b.particles : ℝ) / b.side.val ^ 3) * (4 * Real.pi * (6 * radius + torusMeshWidth b.side m) ^ 3) :=
  canonicalSubperiodTerminalRetainedHomeMass_le_of_marginals b v T l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl ht hZ hRadius hq (hq₁.trans (by norm_num)) hm site
    (fun x _ i F hF τ σ ↦ SubperiodSplitDeficitBoundAE.projects b i v l hr τ σ F radius regularity
      clearance anchorCap visitorCap baseline fill hl hF x x hRange hRadius hε hq hq₁ hScale hqSmall
      (hMean τ σ F i hF x))

end
end BoseEinstein
