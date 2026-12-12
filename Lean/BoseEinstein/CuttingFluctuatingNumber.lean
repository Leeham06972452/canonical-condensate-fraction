import BoseEinstein.CuttingFiniteMixture
import BoseEinstein.FockNumberEntropy

/-!
# Large-box cutting at fluctuating particle number
-/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

set_option maxHeartbeats 1900000 in
/-- A countable distribution of canonical particle sectors yields finite
Dirichlet cell mixtures. The specific bounds include the entropy of the
original number distribution. -/
theorem eventually_cuttingFiniteMixture_of_numberMixtures {α : Type*} {l : Filter α}
    (L : α → SideLength) (p : α → ℕ → ℝ) (m E : α → ℝ)
    (v : Interaction) (T : Temperature) {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε)
    (hL : Tendsto (fun a ↦ (L a).val) l atTop)
    (hBound : ∀ᶠ a in l, m a ≤ D * (L a).val ^ 3)
    (hState : ∀ᶠ a in l, (∀ n, 0 ≤ p a n) ∧ HasSum (p a) 1 ∧
      HasSum (fun n ↦ p a n * (n : ℝ)) (m a) ∧
      HasSum (fun n ↦ p a n * canonicalFreeEnergy ⟨n, L a⟩ v T) (E a) ∧
      (∀ n, 0 < p a n → 0 < interactionPartitionFunction ⟨n, L a⟩ v T)) :
    ∀ᶠ a in l, ∃ r : CuttingFiniteMixture (L a) v T (Real.sqrt (L a).val),
      |r.mean / (L a).val ^ 3 - m a / (L a).val ^ 3| ≤ ε ∧
      r.freeEnergy / (L a).val ^ 3 ≤
        (E a - T.val * ∑' n, Real.negMulLog (p a n)) / (L a).val ^ 3 + ε := by
  classical
  obtain ⟨C, hC, hFinite⟩ := exists_cuttingFiniteMixture_of_canonicalSectors
  let B (a : α) : Box := ⟨⌈m a⌉₊ + 2, L a⟩
  let V (a : α) : ℝ := (B a).volume
  have hMnon : ∀ᶠ a in l, 0 ≤ m a := hState.mono (fun a h ↦ h.2.2.1.tsum_eq ▸
    tsum_nonneg (fun n ↦ mul_nonneg (h.1 n) (Nat.cast_nonneg n)))
  have hB : ∀ᶠ a in l, ((B a).particles : ℝ) ≤ (D + 3) * V a := by
    filter_upwards [hBound, hMnon, (tendsto_atTop.1 hL) 1] with a ha ha₀ hSide
    have hV₁ : 1 ≤ V a := by
      change 1 ≤ (L a).val ^ 3
      exact (one_pow 3).symm.le.trans (pow_le_pow_left₀ zero_le_one hSide 3)
    have hceil := Nat.ceil_lt_add_one ha₀
    change ((⌈m a⌉₊ + 2 : ℕ) : ℝ) ≤ (D + 3) * V a
    push_cast
    change m a ≤ D * V a at ha
    nlinarith only [ha, hceil, mul_le_mul_of_nonneg_left hV₁ (by norm_num : (0 : ℝ) ≤ 3)]
  obtain ⟨penalty, hPenalty, hErr⟩ := exists_eventually_cuttingCanonical_cost_small B T hC.le
    (show 0 ≤ D + 3 by linarith) hL hB (show 0 < ε / 4 by positivity)
  have hInv : Tendsto (fun a ↦ (1 + T.val) / V a) l (𝓝 0) := by
    have hV : Tendsto V l atTop := (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hL
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      ((tendsto_inv_atTop_zero.comp hV).const_mul (1 + T.val))
  filter_upwards [hState, hMnon, hErr, (tendsto_order.1 hInv).2 _ (show 0 < ε / 4 by positivity)]
    with a ha ha₀ hE hSmall
  rcases ha with ⟨hp, hP, hm, hF, hZ⟩
  obtain ⟨M, q, _, hq, hQ, hNearN, hNearF, hSupport⟩ :=
    exists_numberSector_truncation_with_support hp hP zero_lt_one hm hF
  let I := {i : Fin M // 0 < q i}
  let _ : Fintype I := by dsimp only [I]; infer_instance
  let number (i : I) := i.val.val
  let prob (i : I) := q i.val
  let w := Real.sqrt (L a).val
  have hw : 0 < w := Real.sqrt_pos.2 (L a).property
  have hFactor : 0 ≤ 6 * w / (L a).val :=
    div_nonneg (mul_nonneg (by norm_num) hw.le) (L a).property.le
  let N := ((B a).particles : ℝ)
  let m' := ∑ i : I, prob i * (number i : ℝ)
  have hProb : (∑ i : I, prob i) = 1 := by
    have h := sum_positive_sectorWeights hq (fun _ ↦ 1)
    simpa only [mul_one] using h.trans (show (∑ j, q j * 1) = 1 by simpa only [mul_one] using hQ)
  have hmEq : m' = ∑ i, q i * (i.val : ℝ) := sum_positive_sectorWeights hq (fun i ↦ (i.val : ℝ))
  have hm'₀ : 0 ≤ m' := Finset.sum_nonneg (fun i _ ↦ mul_nonneg i.property.le (Nat.cast_nonneg _))
  have hN : m a + 2 ≤ N := by
    dsimp only [N, B]
    push_cast
    exact add_le_add (Nat.le_ceil _) le_rfl
  have hMle : m' ≤ N := by
    have hM' : |m' - m a| < 1 := hmEq.symm ▸ hNearN
    linarith only [(abs_lt.1 hM').2, hN]
  obtain ⟨r, hLo, hHi, hCost⟩ := hFinite (I := I) (L a) v T w penalty number prob
    hw hPenalty (fun i ↦ i.property) hProb
    (fun i ↦ hZ i.val.val (hSupport i.val i.property))
  have hV : 0 < V a := (B a).volume_pos
  have hSmall' : 1 / V a ≤ ε / 4 :=
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right T.property.le) hV.le).trans hSmall.le
  refine ⟨r, ?_, ?_⟩
  · change |r.mean / V a - m a / V a| ≤ ε
    rw [← sub_div, abs_div, abs_of_pos hV]
    have hDiff : |r.mean - m'| ≤ cuttingCanonicalLossBound (B a) := by
      rw [abs_sub_comm, abs_of_nonneg hLo]
      exact hHi.trans (add_le_add (mul_le_mul_of_nonneg_right hMle hFactor) le_rfl)
    have hOrig : |m' - m a| ≤ 1 := by rw [hmEq]; exact hNearN.le
    have h := div_le_div_of_nonneg_right ((abs_sub_le _ m' _).trans (add_le_add hDiff hOrig)) hV.le
    rw [add_div] at h
    have hLossScaled : cuttingCanonicalLossBound (B a) / V a ≤ ε / 4 := hE.1
    exact h.trans ((add_le_add hLossScaled hSmall').trans (by linarith))
  · let err := cuttingMixtureSeamCost (L a) T w penalty C N + T.val * Real.log (N + 1)
    have hqF := sum_positive_sectorWeights hq (fun i ↦ canonicalFreeEnergy ⟨i.val, L a⟩ v T)
    have hUpper : (∑ i : I, prob i * canonicalFreeEnergy ⟨number i, L a⟩ v T) ≤ E a + 1 := by
      change (∑ i : I, q i.val * canonicalFreeEnergy ⟨i.val.val, L a⟩ v T) ≤ _
      rw [hqF]
      linarith only [(abs_lt.1 hNearF).2]
    have hCoeff : 0 ≤ penalty + Real.log (2 * oneParticleHeatTrace (L a) T) :=
      add_nonneg hPenalty (Real.log_nonneg (by linarith [one_le_oneParticleHeatTrace (L a) T]))
    have hPenLog : 0 ≤ Real.log (1 + Real.exp (-penalty)) :=
      Real.log_nonneg (by linarith [Real.exp_pos (-penalty)])
    have hMono : cuttingMixtureSeamCost (L a) T w penalty C m' ≤
        cuttingMixtureSeamCost (L a) T w penalty C N := by
      unfold cuttingMixtureSeamCost
      refine add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMle hC.le) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left ?_ T.property.le)
      exact add_le_add (mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right hMle hFactor) le_rfl) hCoeff)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hMle hPenLog))
    have hErr₀ : 0 ≤ cuttingMixtureSeamCost (L a) T w penalty C N := by
      have hN₀ : 0 ≤ N := Nat.cast_nonneg _
      unfold cuttingMixtureSeamCost
      exact add_nonneg (div_nonneg (mul_nonneg hC.le hN₀) (sq_nonneg _))
        (mul_nonneg T.property.le (add_nonneg (mul_nonneg (add_nonneg (mul_nonneg hN₀ hFactor) zero_le_one) hCoeff)
          (add_nonneg (Real.log_nonneg (by norm_num)) (mul_nonneg hN₀ hPenLog))))
    have hLog := Real.log_le_log (show 0 < m' + 1 by linarith) (add_le_add hMle le_rfl)
    have hCost' : r.freeEnergy ≤ E a + 1 + err := by
      exact hCost.trans (by unfold err; linarith only [hUpper, hMono, mul_le_mul_of_nonneg_left hLog T.property.le])
    let S := ∑' n, Real.negMulLog (p a n)
    have hEntropy : T.val * S ≤ err + T.val := by
      have hS := (particleNumber_entropy_le_log_mean hp hP hm).2
      have hLog₁ := Real.log_le_log (show 0 < 2 + m a by linarith) (show 2 + m a ≤ N + 1 by linarith)
      have hT := mul_le_mul_of_nonneg_left (hS.trans (add_le_add hLog₁ le_rfl)) T.property.le
      dsimp only [err, S] at *
      rw [mul_add, mul_one] at hT
      linarith only [hT, hErr₀]
    have hTotal : r.freeEnergy ≤ (E a - T.val * S) + (1 + T.val) + 2 * err := by
      linarith only [hCost', hEntropy]
    change r.freeEnergy / V a ≤ (E a - T.val * S) / V a + ε
    have hScaled := div_le_div_of_nonneg_right hTotal hV.le
    rw [add_div, add_div, mul_div_assoc] at hScaled
    have hErrScaled : err / V a ≤ ε / 4 := hE.2
    have hDouble : 2 * (err / V a) ≤ 2 * (ε / 4) := mul_le_mul_of_nonneg_left hErrScaled (by norm_num)
    have hSum : (1 + T.val) / V a + 2 * (err / V a) ≤ ε :=
      (add_le_add hSmall.le hDouble).trans (by linarith)
    exact hScaled.trans (by rw [add_assoc]; exact add_le_add le_rfl hSum)

end
end BoseEinstein
