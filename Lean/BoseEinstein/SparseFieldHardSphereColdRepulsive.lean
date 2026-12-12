import BoseEinstein.SparseFieldColdSmoothingStep
import BoseEinstein.SparseFieldColdRepulsivePairing

/-! The hard-sphere cold smoothing bound for a physical nonnegative potential. -/

namespace BoseEinstein
open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 5500000 in
/-- A constant complement moves the two physical endpoint tests together, with net
fugacity `exp(μ s)` in the repulsive smoothing bound. -/
theorem ae_hardSphereColdRepulsiveWeightedOneBody_le_adjacentGaussian (b : Box) {m : ℕ}
    (hm : m + 1 ≤ b.particles) (a : {a : ℝ // 0 < a}) (T : Temperature) (p : ℕ)
    (hSectors : ∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) (.hardSphere a) T)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hwc : ∀ᵐ x ∂volume, ContinuousAt w x)
    {C : ℝ} (hw₀ : ∀ x, 0 ≤ w x) (hwC : ∀ x, w x ≤ C) (μ : ℝ) :
    let i : Fin (b.particles + 1) := ⟨m, by omega⟩
    let j : Fin (b.particles + 1) := ⟨m + 1, by omega⟩
    let q := staticFieldSectorWeight b (.hardSphere a) T w (-1) μ
    let ρ (k : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q k) *
      canonicalStaticFieldCutOneBodyDensity (b.withParticles k) (.hardSphere a) T w (-1) x
    let s := coldDyadicWindow T p
    let l := s / 2
    ∀ᵐ z : Torus b.side ∂volume,
      ρ j z ≤ ENNReal.ofReal (Real.exp (μ * s)) *
        (freeTorusHeatKernel b.side s 0 0 + (∫⁻ x, freeTorusHeatKernel b.side l z x * ρ j x) +
          (∫⁻ x, freeTorusHeatKernel b.side l z x * ρ i x)) := by
  intro i j q ρ s l
  let v := Interaction.hardSphere a
  let B := b.withParticles (m + 1)
  let f (x : Torus b.side) := C - w x
  let q' := staticFieldSectorWeight b v T f 1 (μ - C)
  let ρ' (k : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q' k) *
    canonicalStaticFieldCutOneBodyDensity (b.withParticles k) v T f 1 x
  let split : Fin m ⊕ Fin 1 ≃ Fin B.particles := finSumFinEquiv
  let YA := canonicalStaticFieldLoopMeasure B v T f 1 univ
  let YR := canonicalStaticFieldLoopMeasure B v T w (-1) univ
  let A := staticFieldColdOneBodyPairing B v T split l (fun x ↦ -f x)
  let R := staticFieldColdOneBodyPairing B v T split l w
  let c := ENNReal.ofReal (Real.exp (C * s))
  let d := ENNReal.ofReal (Real.exp (-C * s))
  have hZ : 0 < interactionPartitionFunction b v T := by
    have hSame : b.withParticles b.particles = b := by cases b; rfl
    simpa only [hSame] using hSectors b.particles le_rfl
  have hZA := hSectors m (by omega)
  have hZB := hSectors (m + 1) hm
  have hf : Measurable f := measurable_const.sub hw
  have hfc : ∀ᵐ x ∂volume, ContinuousAt f x := hwc.mono (fun _ hx ↦ continuousAt_const.sub hx)
  have hf₀ (x : Torus b.side) : 0 ≤ f x := sub_nonneg.mpr (hwC x)
  have hfC (x : Torus b.side) : f x ≤ C := sub_le_self _ (hw₀ x)
  have hComp : (fun x : Torus b.side ↦ C - f x) = w := funext (fun x ↦ sub_sub_cancel _ _)
  have hQA (k : Fin (b.particles + 1)) : q' k = q k := by
    have h := staticFieldSectorWeight_complement_shift b v T hf hf₀ hfC μ k
    rw [hComp] at h
    exact h
  have hD (k : Fin (b.particles + 1)) :
      canonicalStaticFieldCutOneBodyDensity (b.withParticles k) v T w (-1) =ᵐ[volume]
        canonicalStaticFieldCutOneBodyDensity (b.withParticles k) v T f 1 := by
    have h := ae_canonicalStaticFieldCutOneBodyDensity_complement (b.withParticles k) v T
      (hSectors k (Nat.le_of_lt_succ k.isLt)) hf hf₀ hfC
    rwa [hComp] at h
  have hρ (k : Fin (b.particles + 1)) : ρ k =ᵐ[volume] ρ' k := by
    filter_upwards [hD k] with x hx
    change ENNReal.ofReal (q k) * _ = ENNReal.ofReal (q' k) * _
    rw [hx, hQA]
  have hConvolution (k : Fin (b.particles + 1)) (z : Torus b.side) :
      (∫⁻ x, freeTorusHeatKernel b.side l z x * ρ k x) = ∫⁻ x, freeTorusHeatKernel b.side l z x * ρ' k x :=
    lintegral_congr_ae ((hρ k).mono fun x h ↦ congrArg (freeTorusHeatKernel b.side l z x * ·) h)
  have hl : 0 < l := half_pos (coldDyadicWindow_pos T p)
  have hShort : l < T.val⁻¹ / 2 := div_lt_div_of_pos_right (coldDyadicWindow_lt_period T p) (by norm_num)
  have hMul : c * d = 1 := by
    dsimp only [c, d]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  have hPair (z : Torus b.side) : YA⁻¹ * A z = d * (YR⁻¹ * R z) := by
    have h := normalized_staticFieldColdOneBodyPairing_complement b m v T l hf hf₀ hfC z
    dsimp only at h
    rw [hComp, add_halves s] at h
    exact h
  have hRep := ae_canonicalStaticFieldCutOneBodyDensity_repulsive_le_coldPairing b m v T hZB hl hShort hw hw₀ hwC
  have hAttr : ∀ᵐ z : Torus b.side ∂volume, canonicalStaticFieldCutOneBodyDensity B v T f 1 z ≤
      ((m + 1 : ℕ) : ℝ≥0∞) * YA⁻¹ * c * A z := by
    filter_upwards [hRep, hD j] with z hz hEq
    change canonicalStaticFieldCutOneBodyDensity B v T w (-1) z =
      canonicalStaticFieldCutOneBodyDensity B v T f 1 z at hEq
    change canonicalStaticFieldCutOneBodyDensity B v T w (-1) z ≤ _ at hz
    rw [hEq] at hz
    refine hz.trans_eq ?_
    change ((m + 1 : ℕ) : ℝ≥0∞) * YR⁻¹ * R z = _
    calc
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * (c * (d * (YR⁻¹ * R z))) := by
        rw [← mul_assoc c d, hMul, one_mul, mul_assoc]
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * (c * (YA⁻¹ * A z)) := by rw [hPair]
      _ = _ := by ac_rfl
  have hSmooth := ae_hardSphereColdWeightedOneBody_le_adjacentGaussian_of_pairing b hm a T p hZ hZA hZB
    hf hfc hf₀ hfC (μ - C) c hAttr
  have hScale : c * ENNReal.ofReal (Real.exp ((μ - C) * s)) = ENNReal.ofReal (Real.exp (μ * s)) := by
    dsimp only [c]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← add_mul]
    congr 3
    ring
  filter_upwards [hSmooth, hρ j] with z hz hEq
  change ρ' j z ≤ c * ENNReal.ofReal (Real.exp ((μ - C) * s)) *
    (freeTorusHeatKernel b.side s 0 0 + (∫⁻ x, freeTorusHeatKernel b.side l z x * ρ' j x) +
      ∫⁻ x, freeTorusHeatKernel b.side l z x * ρ' i x) at hz
  rwa [hScale, ← hEq, ← hConvolution j z, ← hConvolution i z] at hz

end
end BoseEinstein
