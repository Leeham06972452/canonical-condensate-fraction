import BoseEinstein.CanonicalColdShiftedKernelCoefficient
import BoseEinstein.ColdGraphGeometricRate

/-! # Geometric coefficients with the shifted physical bath normalization -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere
open scoped ENNReal

open private ofReal_weighted_add_le from BoseEinstein.CanonicalColdSingletonAffineHeat

noncomputable section

/-- The arbitrary nonnegative bath weight appears with the same
partition ratio in both the graph coefficient and the cut Laplace bound. -/
theorem coldGraphSpectralHeatCoefficient_weighted_le_exp (b : Box) (m k : ℕ)
    (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    {θ M A E χ : ℝ} (hθ : 0 ≤ θ) (hθSmall : θ ≤ 1 / 2) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hHeat : ∀ x y, freeTorusHeatKernel b.side (h + h) x y ≤ ENNReal.ofReal M)
    (hMass : (∫⁻ x, ENNReal.ofReal (Real.sqrt (ψ x))) ≤ ENNReal.ofReal A)
    (hCut :
      (ENNReal.ofReal χ * ((ENNReal.ofReal (interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T))⁻¹ *
        ENNReal.ofReal (interactionPartitionFunction (b.withParticles m) (.hardSphere a) T))) *
        (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ) * cutFieldSum (b.withParticles m) (fun x ↦ Real.sqrt (ψ x)) X))
          ∂canonicalCutLaw (b.withParticles m) (.hardSphere a) T) ≤ ENNReal.ofReal (Real.exp E)) :
    let U (p : Torus b.side × Torus b.side) := ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2)
    ENNReal.ofReal χ * ((k.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ ^ k *
      ((ENNReal.ofReal (interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T))⁻¹ *
        coldGraphDiagonalCoefficient b m k U (coldGraphBathSpectralDensity (b.withParticles m) a T))) ≤
      ENNReal.ofReal (Real.exp (θ * M * A + 2 * (θ * M) * (θ * A) + E)) := by
  intro U
  by_cases hχ : 0 < χ
  · let D := (ENNReal.ofReal (interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T))⁻¹ *
      ENNReal.ofReal (interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    let J := ∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ) * cutFieldSum (b.withParticles m) (fun x ↦ Real.sqrt (ψ x)) X))
      ∂canonicalCutLaw (b.withParticles m) (.hardSphere a) T
    have hCancel : (ENNReal.ofReal χ)⁻¹ * ENNReal.ofReal χ = 1 :=
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hχ).ne' ENNReal.ofReal_ne_top
    have hCut' : D * J ≤ ENNReal.ofReal (Real.exp (E - Real.log χ)) := by
      calc
        _ = (ENNReal.ofReal χ)⁻¹ * ((ENNReal.ofReal χ * D) * J) := by
          rw [← mul_assoc, ← mul_assoc, hCancel, one_mul]
        _ ≤ (ENNReal.ofReal χ)⁻¹ * ENNReal.ofReal (Real.exp E) := mul_le_mul' le_rfl hCut
        _ = _ := by
          rw [← ENNReal.ofReal_inv_of_pos hχ, ← ENNReal.ofReal_mul (inv_nonneg.mpr hχ.le),
            Real.exp_sub, Real.exp_log hχ]
          congr 1
          rw [div_eq_mul_inv, mul_comm]
    have hBound := coldGraphSpectralHeatCoefficient_le_exp b m k a T hZA hh hψ hψB
      hθ hθSmall hM hA hHeat hMass hCut'
    refine (mul_le_mul' le_rfl hBound).trans_eq ?_
    rw [← ENNReal.ofReal_mul hχ.le, ← Real.exp_log hχ, ← Real.exp_add]
    congr 2
    rw [Real.exp_log hχ]
    ring
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hχ), zero_mul]
    exact bot_le

set_option maxHeartbeats 2200000 in
/-- The chemical-potential shift weights the anti-normal endpoint only. -/
theorem lintegral_coldSmearedProductShiftedAffineMoment_le_coldGraph
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T)
    {s χ : ℝ} (hs : 0 ≤ s) (hShort : s ≤ T.val⁻¹) (hχ : 0 ≤ χ)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    let τ := s / T.val⁻¹
    let U (p : Torus b.side × Torus b.side) := ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2)
    (∫⁻ z : Configuration (b.withParticles k),
      ENNReal.ofReal (coldSmearedProductShiftedAffineMoment b m k a T s χ (fun i ↦ g (z i)))) ≤
      ENNReal.ofReal (1 - τ) *
        (∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight B k (fun x ↦ Real.sqrt (ψ x)) X)
          ∂canonicalCutLaw B (.hardSphere a) T) +
        ENNReal.ofReal τ * (ENNReal.ofReal χ * ((ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹ *
          coldGraphDiagonalCoefficient b m k U (coldGraphBathSpectralDensity A a T))) := by
  intro A B τ U
  obtain ⟨N, hNm, hNb, hNe⟩ :=
    exists_coldSmearedProductNormalMoment_measurable_bound b m k a T hZ hh hψ hψB g hg
  obtain ⟨G, hGm, hGb, hGe⟩ :=
    exists_coldSmearedProductAntiNormalMoment_measurable_bound_graph b m k a T hZ hh hψ hψB g hg
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hτ : 0 ≤ τ := div_nonneg hs hβ.le
  have hτ₁ : τ ≤ 1 := (div_le_one₀ hβ).mpr hShort
  let W := ENNReal.ofReal χ
  have hWG : Measurable (fun z ↦ W * G z) := hGm.const_mul W
  have hNN : Measurable (fun z ↦ ENNReal.ofReal (1 - τ) * N z) := hNm.const_mul _
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (1 - τ) * N z + ENNReal.ofReal τ * (W * G z) := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (coldSmearedProductShiftedAffineMoment b m k a T s χ (fun i ↦ g (z i))) ≤
        ENNReal.ofReal (1 - τ) * N z + ENNReal.ofReal τ * (W * G z)
      unfold coldSmearedProductShiftedAffineMoment
      apply ofReal_weighted_add_le hτ hτ₁ (hNb z)
      rw [ENNReal.ofReal_mul hχ]
      exact mul_le_mul' le_rfl (hGb z)
    _ ≤ _ := by
      rw [lintegral_add_left hNN, lintegral_const_mul _ hNm, lintegral_const_mul _ hWG,
        lintegral_const_mul _ hGm, hNe]
      exact add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hGe))

set_option maxHeartbeats 2300000 in
/-- The actual localized kernel coefficient in a hard-sphere sector
has geometric decay with the short-arc charge and the shifted bath cut. -/
theorem canonicalColdCloseKernelCoefficient_le_shifted_geometric
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (k : ℕ) (hk : k ≤ b.particles)
    {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹) {h : ℝ} (hh : 0 < h)
    {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1) (μ : ℝ) (q : ℝ≥0∞)
    {θ M A E_N E_A : ℝ} (hθ : 0 ≤ θ) (hθSmall : θ ≤ 1 / 2) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hCharge : ENNReal.ofReal (Real.exp (s * μ)) * q ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ)
    (hHeat : ∀ x y, freeTorusHeatKernel b.side (h + h) x y ≤ ENNReal.ofReal M)
    (hMass : (∫⁻ x, ENNReal.ofReal (Real.sqrt (ψ x))) ≤ ENNReal.ofReal A)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hBath : 0 < interactionPartitionFunction (b.withParticles (b.particles - k)) (.hardSphere a) T)
    (hCutN : (∫⁻ X, ENNReal.ofReal (Real.exp (θ * cutFieldSum b (fun x ↦ Real.sqrt (ψ x)) X))
       ∂canonicalCutLaw b (.hardSphere a) T) ≤ ENNReal.ofReal (Real.exp E_N))
    (hCutA :
      let B := b.withParticles (b.particles - k)
      (ENNReal.ofReal (Real.exp (-T.val⁻¹ * μ * k)) *
        ((ENNReal.ofReal (interactionPartitionFunction b (.hardSphere a) T))⁻¹ *
          ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))) *
        (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ) * cutFieldSum B (fun x ↦ Real.sqrt (ψ x)) X))
          ∂canonicalCutLaw B (.hardSphere a) T) ≤ ENNReal.ofReal (Real.exp E_A)) :
    canonicalColdCloseKernelCoefficient b (.hardSphere a) T s h ψ q k ≤
      ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp (max E_N (θ * M * A + 2 * (θ * M) * (θ * A) + E_A))) := by
  let m := b.particles - k
  let χ := Real.exp (-T.val⁻¹ * μ * k)
  let Y := max E_N (θ * M * A + 2 * (θ * M) * (θ * A) + E_A)
  let B := b.withParticles (m + k)
  let U (p : Torus b.side × Torus b.side) := ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2)
  let τ := s / T.val⁻¹
  let Fk := (k.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ ^ k
  let H := ENNReal.ofReal (Real.exp Y)
  let G := ENNReal.ofReal χ * ((ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹ *
    coldGraphDiagonalCoefficient b m k U (coldGraphBathSpectralDensity (b.withParticles m) a T))
  let N := ∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight B k (fun x ↦ Real.sqrt (ψ x)) X)
    ∂canonicalCutLaw B (.hardSphere a) T
  have hN : m + k = b.particles := Nat.sub_add_cancel hk
  have hB : B = b := by simp only [B, hN]
  have hZB : 0 < interactionPartitionFunction B (.hardSphere a) T := hB ▸ hZ
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hτ₀ : 0 ≤ τ := div_nonneg hs.le hβ.le
  have hτ₁ : τ ≤ 1 := (div_le_one₀ hβ).mpr hShort.le
  have hSum : ENNReal.ofReal (1 - τ) + ENNReal.ofReal τ = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hτ₁) hτ₀, sub_add_cancel, ENNReal.ofReal_one]
  obtain ⟨g, hg, hUpper⟩ := exists_canonicalColdCloseKernelCoefficient_le_shiftedAffine b a T k hk s
    hs hShort hh hψ hψB hBath hZ μ q
  have hMoment := lintegral_coldSmearedProductShiftedAffineMoment_le_coldGraph b m k a T hZB (χ := χ) hs.le hShort.le
    (Real.exp_nonneg _) hh hψ hψB g hg
  have hNormalAt (n : ℕ) (hn : n = b.particles) :
      Fk * (∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight (b.withParticles n) k
        (fun x ↦ Real.sqrt (ψ x)) X) ∂canonicalCutLaw (b.withParticles n) (.hardSphere a) T) ≤ H := by
    subst n
    exact (scaled_coldOrderedPositionWeight_le_canonicalCutLaplace b (.hardSphere a) T
      (Real.continuous_sqrt.measurable.comp hψ) (fun _ ↦ Real.sqrt_nonneg _) hθ hk).trans
      (hCutN.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_max_left _ _))))
  have hNormal : Fk * N ≤ H := hNormalAt _ hN
  have hCutA' : (ENNReal.ofReal χ * ((ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹ *
      ENNReal.ofReal (interactionPartitionFunction (b.withParticles m) (.hardSphere a) T))) *
      (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ) * cutFieldSum (b.withParticles m) (fun x ↦ Real.sqrt (ψ x)) X))
        ∂canonicalCutLaw (b.withParticles m) (.hardSphere a) T) ≤ ENNReal.ofReal (Real.exp E_A) := by
    rw [hB]
    exact hCutA
  have hAnti : Fk * G ≤ H := by
    have hBound := coldGraphSpectralHeatCoefficient_weighted_le_exp b m k a T hBath hh hψ hψB
      hθ hθSmall hM hA hHeat hMass hCutA'
    change ENNReal.ofReal χ * (Fk * ((ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹ *
      coldGraphDiagonalCoefficient b m k U (coldGraphBathSpectralDensity (b.withParticles m) a T))) ≤ _ at hBound
    rw [mul_left_comm (ENNReal.ofReal χ)] at hBound
    exact hBound.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_max_right _ _)))
  have hComb : Fk * (ENNReal.ofReal (1 - τ) * N + ENNReal.ofReal τ * G) ≤ H := by
    calc
      _ = ENNReal.ofReal (1 - τ) * (Fk * N) + ENNReal.ofReal τ * (Fk * G) := by
        rw [mul_add, mul_left_comm Fk, mul_left_comm Fk]
      _ ≤ ENNReal.ofReal (1 - τ) * H + ENNReal.ofReal τ * H :=
        add_le_add (mul_le_mul' le_rfl hNormal) (mul_le_mul' le_rfl hAnti)
      _ = _ := by rw [← add_mul, hSum, one_mul]
  refine hUpper.trans (le_trans (mul_le_mul' le_rfl hMoment) ?_)
  change (k.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (Real.exp (s * μ)) * q) ^ k *
    (ENNReal.ofReal (1 - τ) * N + ENNReal.ofReal τ * G) ≤ _
  calc
    _ ≤ (k.factorial : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞)⁻¹) * ENNReal.ofReal θ) ^ k *
      (ENNReal.ofReal (1 - τ) * N + ENNReal.ofReal τ * G) :=
      mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hCharge k)) le_rfl
    _ = ((2 : ℝ≥0∞)⁻¹) ^ k * (Fk * (ENNReal.ofReal (1 - τ) * N + ENNReal.ofReal τ * G)) := by
      rw [mul_pow]
      unfold Fk
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl hComb

end
end BoseEinstein
