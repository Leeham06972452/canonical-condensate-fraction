import BoseEinstein.CanonicalColdShiftedHeatAffine
import BoseEinstein.ColdNativeCloseProbeMoments

/-! # Exact cancellation of the cold chemical-potential shift -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Distributing the short-duration activity over the `k` selected arcs
cancels the strip power of the full-period bath shift. -/
theorem coldRemovedArc_shift_charge_cancel (μ s β : ℝ) (hβ : β ≠ 0) (q : ℝ≥0∞) (k : ℕ) :
    (ENNReal.ofReal (Real.exp (s * μ)) * q) ^ k *
      ENNReal.ofReal (Real.exp (-β * μ * k) ^ (s / β)) = q ^ k := by
  have hReal : Real.exp (s * μ) ^ k * Real.exp (-β * μ * k) ^ (s / β) = 1 := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    rw [show (k : ℝ) * (s * μ) + (-β * μ * k) * (s / β) = 0 by field_simp [hβ]; ring, Real.exp_zero]
  rw [mul_pow, mul_right_comm, ← ENNReal.ofReal_pow (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (pow_nonneg (Real.exp_nonneg _) _), hReal, ENNReal.ofReal_one, one_mul]

set_option maxHeartbeats 3100000 in
/-- The coefficient used by the physical close, visitor, and irregularity
probes has a shifted Gibbs bound with the original factorial. The charge
has only a short-duration exponential while the anti-normal bath uses the
full-period compensating factor. -/
theorem exists_canonicalColdCloseKernelCoefficient_le_shiftedAffine
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (k : ℕ) (hk : k ≤ b.particles)
    (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹) {h : ℝ} (hh : 0 < h)
    {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (hA : 0 < interactionPartitionFunction (b.withParticles (b.particles - k)) (.hardSphere a) T)
    (hB : 0 < interactionPartitionFunction b (.hardSphere a) T) (μ : ℝ) (q : ℝ≥0∞) :
    let χ := Real.exp (-T.val⁻¹ * μ * k)
    ∃ g : Torus b.side → ColdTorusL2 b.side,
      (∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) ∧
      canonicalColdCloseKernelCoefficient b (.hardSphere a) T s h ψ q k ≤
        (k.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (Real.exp (s * μ)) * q) ^ k *
          ∫⁻ z : Configuration (b.withParticles k),
            ENNReal.ofReal (coldSmearedProductShiftedAffineMoment b (b.particles - k) k a T s χ (fun i ↦ g (z i))) := by
  let m := b.particles - k
  intro χ
  have hN : m + k = b.particles := Nat.sub_add_cancel hk
  have hSelf : b.withParticles b.particles = b := by cases b; rfl
  have hFull : 0 < interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T := by
    rw [hN, hSelf]
    exact hB
  have hχ : 0 < χ := Real.exp_pos _
  obtain ⟨g, hg, hBound⟩ := exists_lintegral_coldLocalizedHeatProduct_le_shiftedAffine b m k a T s hs hShort
    hh hψ hψB hA hFull hχ
  dsimp only at hBound
  rw [hN, hSelf] at hBound
  refine ⟨g, hg, ?_⟩
  refine le_trans ?_ (mul_le_mul' le_rfl hBound)
  let Q := (ENNReal.ofReal (Real.exp (s * μ)) * q) ^ k
  let d := ENNReal.ofReal (χ ^ (s / T.val⁻¹))
  have hCancel : Q * d = q ^ k := coldRemovedArc_shift_charge_cancel μ s T.val⁻¹
    (inv_ne_zero T.property.ne') q k
  let n : ℝ≥0∞ := b.particles.descFactorial k
  let f : ℝ≥0∞ := (k.factorial : ℝ≥0∞)⁻¹
  let z₀ := (ENNReal.ofReal (interactionPartitionFunction b (.hardSphere a) T))⁻¹
  let L := ∫⁻ p, canonicalColdRemovedArcKernel b m k a s (T.val⁻¹ - s) p *
    (∏ i, coldSingletonLocalizedHeatTest b h ψ (coldSingletonEndpoint (b.withParticles k) p i))
    ∂EndpointVolume (b.withParticles k)
  change f * ((n * z₀) * (q ^ k * L)) ≤ f * Q * (d * ((n * z₀) * L))
  apply le_of_eq
  calc
    _ = f * ((Q * d) * ((n * z₀) * L)) := by rw [hCancel]; ac_rfl
    _ = f * Q * (d * ((n * z₀) * L)) := by ac_rfl
end
end BoseEinstein
