import BoseEinstein.HardSphereFactorialBuffers
import BoseEinstein.HardSphereMarkedSpectralTrace

/-!
# Uniform domination of physical factorial half-path measures
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal InnerProductSpace

noncomputable section

set_option maxHeartbeats 1450000 in
/-- At dilute bounded density, the canonical measure of ordered distinct
half paths is dominated by a constant per path times the free Wiener law
with Lebesgue starting positions. -/
theorem exists_uniform_canonicalHardSphereHalfFactorialPathMeasure_le_free
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D : ℝ}
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      ∀ m k : ℕ, ((m + k : ℕ) : ℝ) ≤ D * b.volume →
        canonicalHalfFactorialPathMeasure (b.withParticles (m + k)) (.hardSphere a) T k ≤
          ENNReal.ofReal (C ^ k) • freePathLaw k b.side (T.val⁻¹ / 2) := by
  obtain ⟨C, hC, hBound⟩ := exists_uniform_hardSphereBufferedTrace_le a T hD hDilute
  refine ⟨C, hC, fun b hSide hL m k hN ↦ ?_⟩
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  let e : Fin m ⊕ Fin k ≃ Fin B.particles := finSumFinEquiv
  let h := T.val⁻¹ / 8
  let t := T.val⁻¹ / 2
  let c := T.val⁻¹ / 4
  have hh : 0 < h := div_pos (inv_pos.mpr T.property) (by norm_num)
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hc : 0 < c := div_pos (inv_pos.mpr T.property) (by norm_num)
  let Z := partitionFunction (hardSphereEigenenergy B a) T
  let n := (m + k).descFactorial k
  let K := hardSphereMarkedBufferKernel B e a h t c
  let R := pathEndpoints (b.withParticles k)
  let μ := freePathLaw k b.side t
  let p := (n : ℝ≥0∞) * (ENNReal.ofReal Z)⁻¹
  let Q := ENNReal.ofReal (C ^ k)
  have hZA : 0 < partitionFunction (hardSphereEigenenergy A a) T :=
    hardSpherePartitionFunction_pos_of_dilute_density A a T hDilute hSide
      ((Nat.cast_le.mpr (Nat.le_add_right m k)).trans hN)
  have hZ : 0 < Z := hardSpherePartitionFunction_pos_of_dilute_density B a T hDilute hSide hN
  have hp : p ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZ).ne')
  have hK (q : LabelledEndpoints (b.withParticles k)) : p * K q ≤ Q := by
    have hFin : K q ≠ ∞ := (hardSphereMarkedBufferKernel_ne_top_and_toComplex B e a hh ht hc q).1
    have hTrace := descFactorial_mul_hardSphereMarkedBufferKernel_eq_bufferedTrace b m k a T hL q hZA hZ
    have hSpec := hBound b hSide hL m k q.2 q.1 hN
    dsimp only at hTrace hSpec
    change ‖_‖ / Z ≤ C ^ k at hSpec
    rw [← hTrace] at hSpec
    have hReal : (n : ℝ) * (K q).toReal / Z ≤ C ^ k := by
      simpa only [norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg] using hSpec
    apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hp hFin) ENNReal.ofReal_ne_top).mp
    change (((n : ℝ≥0∞) * (ENNReal.ofReal Z)⁻¹) * K q).toReal ≤ (ENNReal.ofReal (C ^ k)).toReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hZ.le, ENNReal.toReal_ofReal (pow_nonneg hC.le _)]
    calc
      _ = (n : ℝ) * (K q).toReal / Z := by rw [div_eq_mul_inv]; ac_rfl
      _ ≤ _ := hReal
  apply Measure.le_iff.2
  intro S hS
  let f : ConfigurationPath k b.side → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  have hFact := lintegral_canonicalHalfFactorialPathMeasure_le_markedBufferKernel b m k a T hf
  have hKf : Measurable (fun η ↦ K (R η) * f η) :=
    ((measurable_hardSphereMarkedBufferKernel B e a h t c).comp
      (measurable_pathEndpoints (b.withParticles k))).mul hf
  change canonicalHalfFactorialPathMeasure B (.hardSphere a) T k S ≤ (Q • μ) S
  calc
    _ = ∫⁻ η, f η ∂canonicalHalfFactorialPathMeasure B (.hardSphere a) T k :=
      (lintegral_indicator_one hS).symm
    _ ≤ p * ∫⁻ η, K (R η) * f η ∂μ := hFact
    _ = ∫⁻ η, (p * K (R η)) * f η ∂μ := by rw [← lintegral_const_mul p hKf]; simp only [mul_assoc]
    _ ≤ ∫⁻ η, Q * f η ∂μ := lintegral_mono (fun η ↦ mul_le_mul' (hK (R η)) le_rfl)
    _ = _ := by rw [lintegral_const_mul Q hf, lintegral_indicator_one hS, Measure.smul_apply, smul_eq_mul]

/-- The uniform factorial bound also applies when the requested tuple
length exceeds the number of labels, in which case its measure is zero. -/
theorem exists_uniform_hardSphereHalfFactorialDomination
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D : ℝ}
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      (b.particles : ℝ) ≤ D * b.volume → ∀ k : ℕ,
        canonicalHalfFactorialPathMeasure b (.hardSphere a) T k ≤
          (ENNReal.ofReal C) ^ k • freePathLaw k b.side (T.val⁻¹ / 2) := by
  obtain ⟨C, hC, hBound⟩ := exists_uniform_canonicalHardSphereHalfFactorialPathMeasure_le_free a T hD hDilute
  refine ⟨C, hC, fun b hSide hL hN k ↦ ?_⟩
  by_cases hk : k ≤ b.particles
  · let m := b.particles - k
    have hm : m + k = b.particles := Nat.sub_add_cancel hk
    have h := hBound b hSide hL m k (by rwa [hm])
    rw [← ENNReal.ofReal_pow hC.le]
    change canonicalHalfFactorialPathMeasure (⟨m + k, b.side⟩ : Box) (.hardSphere a) T k ≤ _ at h
    rw [hm] at h
    exact h
  · let _ : IsEmpty (Fin k ↪ Fin b.particles) := ⟨fun e ↦ hk (by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective)⟩
    rw [canonicalHalfFactorialPathMeasure, Finset.univ_eq_empty, Finset.sum_empty]
    apply Measure.le_iff.mpr
    intro S _
    simp only [Measure.coe_zero, Pi.zero_apply, zero_le]

end
end BoseEinstein
