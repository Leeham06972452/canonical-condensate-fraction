import BoseEinstein.CanonicalCloseChainContinuity
import BoseEinstein.SingletonMeshTailLimit

/-!
# Vanishing probability of a close chain during the whole half-period
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal Topology

noncomputable section

private theorem torusCloseChainRegion_mono (L : SideLength) (z : Torus L) (a : ℝ)
    {R₁ R₂ r₁ r₂ : ℝ} (hR : R₁ ≤ R₂) (hr : r₁ ≤ r₂) (n : ℕ) :
    torusCloseChainRegion L z a R₁ r₁ n ⊆ torusCloseChainRegion L z a R₂ r₂ n := by
  intro p hp
  refine ⟨hp.1.trans hr, fun i ↦ ?_, hp.2.2.trans hR⟩
  exact ⟨(hp.2.1 i).1, (hp.2.1 i).2.trans (add_le_add_right hR a)⟩

private theorem canonicalCloseChainAt_mono (b : Box) (z : Torus b.side) (a : ℝ)
    {R₁ R₂ r₁ r₂ : ℝ} (hR : R₁ ≤ R₂) (hr : r₁ ≤ r₂) (n : ℕ) (u : Time) :
    canonicalCloseChainAt b z a R₁ r₁ n u ⊆ canonicalCloseChainAt b z a R₂ r₂ n u := by
  apply iUnion_mono
  intro e
  exact preimage_mono (preimage_mono (torusCloseChainRegion_mono b.side z a hR hr n))

set_option maxHeartbeats 900000 in
private theorem measureReal_canonicalLocalMeshOscillation_le (b : Box) (v : Interaction) (T : Temperature)
    (z : Torus b.side) (R δ : ℝ) (m : ℕ) (C : ℝ)
    (hF : canonicalHalfFactorialPathMeasure b v T 1 ≤
      ENNReal.ofReal C • freePathLaw 1 b.side (T.val⁻¹ / 2)) :
    (canonicalHalfPathMeasure b v T).real (canonicalLocalMeshOscillation b z R δ m) ≤
      max C 0 * (freePathLaw 1 b.side (T.val⁻¹ / 2)).real
        ({ω | pathVisitsBall b.side R z 0 ω} ∩ singletonMeshOscillation b.side m δ) := by
  let μ := freePathLaw 1 b.side (T.val⁻¹ / 2)
  let _ : IsFiniteMeasure μ := by unfold μ freePathLaw; infer_instance
  let S : Set (ConfigurationPath 1 b.side) := {ω | pathVisitsBall b.side R z 0 ω} ∩
    singletonMeshOscillation b.side m δ
  have hS : MeasurableSet S := (pathVisitsBall_isClosed b.side R z 0).measurableSet.inter
    (measurableSet_singletonMeshOscillation b.side m δ)
  have h := (measure_canonicalHalfPath_orderedEvent_le b v T 1 hS).trans (hF S)
  change canonicalHalfPathMeasure b v T (canonicalLocalMeshOscillation b z R δ m) ≤ (ENNReal.ofReal C • μ) S at h
  rw [Measure.smul_apply, smul_eq_mul] at h
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ S)) h
  simpa only [Measure.real_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal'] using hr

set_option maxHeartbeats 1400000 in
/-- With the one-path and chain factorial estimates, the probability
of a close chain anywhere in the hard-sphere half-period tends to zero. -/
theorem eventually_uniform_canonicalHardSphereCloseChainDuring_small (a : {a : ℝ // 0 < a})
    (T : Temperature) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (b : Box) (z : Torus b.side),
      0 < interactionPartitionFunction b (.hardSphere a) T →
      (canonicalHalfFactorialPathMeasure b (.hardSphere a) T 1 ≤
        ENNReal.ofReal C • freePathLaw 1 b.side (T.val⁻¹ / 2)) →
      (canonicalHalfFactorialPathMeasure b (.hardSphere a) T (n + 1) ≤
        (ENNReal.ofReal C) ^ (n + 1) • freePathLaw (n + 1) b.side (T.val⁻¹ / 2)) →
      (canonicalHalfPathMeasure b (.hardSphere a) T).real
        (canonicalCloseChainDuring b z a.val (6 * a.val) (3 * a.val) n) < ε := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have ha₄ : 0 < a.val / 4 := div_pos a.property (by norm_num)
  have ha₇ : 0 ≤ 7 * a.val := mul_nonneg (by norm_num) a.property.le
  have hAR : 0 ≤ a.val + 6 * a.val := add_nonneg a.property.le (mul_nonneg (by norm_num) a.property.le)
  have hMesh := eventually_uniform_canonicalCloseChainMesh_small
    (a := a.val) (R := 7 * a.val) (r₀ := 4 * a.val) a.property.le
    (mul_pos (by norm_num) a.property) (mul_nonneg (by norm_num) a.property.le) hC (half_pos hε)
  have hOsc := eventually_uniform_freeSingletonPathLaw_localMeshOscillation_small
    (D := 7 * a.val) (d := a.val / 4) ht ha₄ ha₇
    (div_pos (half_pos hε) hC)
  filter_upwards [hMesh, hOsc] with n hn ho
  intro b z hZ hOne hFactor
  let μ := canonicalHalfPathMeasure b (.hardSphere a) T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalHalfPathMeasure b (.hardSphere a) T hZ
  let N := (n + 1 : ℝ)
  let m := (n + 1) ^ 5
  let δ := a.val / 4 / N
  let R₀ := 3 * a.val + n * (a.val + 6 * a.val)
  let A := ⋃ j : Fin m, canonicalCloseChainAt b z a.val (6 * a.val + 2 * n * δ) (3 * a.val + δ) n (meshTime j 0)
  let A' := ⋃ j : Fin m, canonicalCloseChainAt b z a.val (7 * a.val) (4 * a.val) n (meshTime j 0)
  let B := canonicalLocalMeshOscillation b z R₀ δ m
  have hm : 0 < m := pow_pos (Nat.succ_pos n) _
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hδ : δ ≤ a.val / 4 := div_le_self ha₄.le hN
  have hδn : 2 * (n : ℝ) * δ ≤ a.val / 2 := by
    change 2 * (n : ℝ) * (a.val / 4 / N) ≤ a.val / 2
    calc
      _ = (2 * (n : ℝ) * (a.val / 4)) / N := by ring
      _ ≤ _ := (div_le_iff₀ hN₀).mpr (by dsimp only [N]; nlinarith [a.property])
  have hSub : A ⊆ A' := iUnion_mono (fun j ↦ canonicalCloseChainAt_mono b z a.val
    (by linarith [hδn, a.property]) (by linarith [hδ, a.property]) n (meshTime j 0))
  have hA : μ.real A < ε / 2 :=
    (measureReal_mono hSub).trans_lt (hn b (.hardSphere a) T z (fun j ↦ meshTime j 0) hZ hFactor)
  have hR₀ : 0 ≤ R₀ := add_nonneg (mul_nonneg (by norm_num) a.property.le)
    (mul_nonneg (Nat.cast_nonneg n) hAR)
  have hR₀' : R₀ ≤ 7 * a.val * N := by dsimp only [R₀, N]; nlinarith [a.property]
  have hδ' : a.val / 4 / N ^ 2 ≤ δ :=
    div_le_div_of_nonneg_left ha₄.le hN₀
      (by rw [pow_two]; exact le_mul_of_one_le_right hN₀.le hN)
  have hErr := ho b.side z hR₀ hR₀' hδ'
  have hB : μ.real B < ε / 2 := by
    have h := measureReal_canonicalLocalMeshOscillation_le b (.hardSphere a) T z R₀ δ m C hOne
    rw [max_eq_left hC.le] at h
    exact h.trans_lt ((mul_lt_mul_of_pos_left hErr hC).trans_eq (mul_div_cancel₀ _ hC.ne'))
  have hTotal : μ (canonicalCloseChainDuring b z a.val (6 * a.val) (3 * a.val) n) ≤ μ A + μ B :=
    measure_canonicalCloseChainDuring_le_mesh_add_oscillation b a T z hAR hm
  have hTotalR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A, measure_ne_top μ B⟩) hTotal
  rw [ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B)] at hTotalR
  change μ.real (canonicalCloseChainDuring b z a.val (6 * a.val) (3 * a.val) n) ≤ μ.real A + μ.real B at hTotalR
  exact hTotalR.trans_lt (by linarith)

end
end BoseEinstein
