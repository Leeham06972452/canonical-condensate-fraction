import BoseEinstein.CuttingNumberSectors
import BoseEinstein.CuttingCollarAsymptotics
import BoseEinstein.CuttingCanonicalTrial

/-!
# Subextensive canonical cutting errors
-/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

/-- The loss bound for a seam of root-side width, with unit tolerance. -/
def cuttingCanonicalLossBound (b : Box) : ℝ :=
  (b.particles : ℝ) * (6 * Real.sqrt b.side.val / b.side.val) + 1

/-- The seam and collar errors in cutting depend affinely on mean number. -/
def cuttingMixtureSeamCost (L : SideLength) (T : Temperature) (w penalty C m : ℝ) : ℝ :=
  C * m / w ^ 2 +
    T.val * ((m * (6 * w / L.val) + 1) * (penalty + Real.log (2 * oneParticleHeatTrace L T)) +
      (Real.log 2 + m * Real.log (1 + Real.exp (-penalty))))

private theorem cuttingCanonicalLossBound_nonneg (b : Box) : 0 ≤ cuttingCanonicalLossBound b := by
  unfold cuttingCanonicalLossBound
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) b.side.property.le)) zero_le_one

private theorem cuttingCanonicalLossBound_le (b : Box) {D : ℝ}
    (hN : (b.particles : ℝ) ≤ D * b.volume) (hL : 1 ≤ b.side.val) :
    cuttingCanonicalLossBound b ≤ (6 * D + 1) * b.volume / Real.sqrt b.side.val := by
  let S := Real.sqrt b.side.val
  have hS : 0 < S := Real.sqrt_pos.2 b.side.property
  have hS₂ : S ^ 2 = b.side.val := Real.sq_sqrt b.side.property.le
  have hs : S ≤ b.side.val := Real.sqrt_le_self_iff.2 (Or.inr hL)
  have hV : b.side.val ≤ b.volume := by
    rw [Box.volume, pow_three]
    have h₁ := mul_le_mul_of_nonneg_left hL b.side.property.le
    have h₂ := mul_le_mul_of_nonneg_left hL (mul_nonneg b.side.property.le b.side.property.le)
    nlinarith [h₁, h₂]
  have hOne : 1 ≤ b.volume / S := (le_div_iff₀ hS).2 (by simpa only [one_mul] using hs.trans hV)
  have hR : 6 * S / b.side.val = 6 / S := by
    rw [← hS₂]
    field_simp [hS.ne']
  unfold cuttingCanonicalLossBound
  change (b.particles : ℝ) * (6 * S / b.side.val) + 1 ≤ (6 * D + 1) * b.volume / S
  rw [hR]
  calc
    _ ≤ (D * b.volume) * (6 / S) + (b.volume / S) :=
      add_le_add (mul_le_mul_of_nonneg_right hN (by positivity)) hOne
    _ = _ := by ring

private theorem tendsto_cuttingCanonical_seamCost {α : Type*} {l : Filter α} (b : α → Box)
    {C D : ℝ} (hC : 0 ≤ C)
    (hL : Tendsto (fun a ↦ (b a).side.val) l atTop)
    (hN : ∀ᶠ a in l, ((b a).particles : ℝ) ≤ D * (b a).volume) :
    Tendsto (fun a ↦ (C * (b a).particles / (Real.sqrt (b a).side.val) ^ 2) / (b a).volume) l (𝓝 0) := by
  have hB : Tendsto (fun a ↦ (C * D) / (b a).side.val) l (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp hL).const_mul (C * D)
  refine squeeze_zero' (Eventually.of_forall fun a ↦ div_nonneg
    (div_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (sq_nonneg _)) (b a).volume_pos.le) ?_ hB
  filter_upwards [hN] with a ha
  have hV := (b a).volume_pos
  have hS := (b a).side.property
  rw [Real.sq_sqrt hS.le]
  calc
    _ = (C * (b a).particles / (b a).volume) / (b a).side.val := by ring
    _ ≤ (C * D) / (b a).side.val := by
      apply div_le_div_of_nonneg_right _ hS.le
      apply (div_le_iff₀ hV).2
      exact (mul_le_mul_of_nonneg_left ha hC).trans_eq (by ring)

private theorem tendsto_cuttingCanonical_numberEntropy {α : Type*} {l : Filter α} (b : α → Box)
    {D : ℝ} (hD : 0 ≤ D) (hL : Tendsto (fun a ↦ (b a).side.val) l atTop)
    (hN : ∀ᶠ a in l, ((b a).particles : ℝ) ≤ D * (b a).volume) :
    Tendsto (fun a ↦ Real.log ((b a).particles + 1 : ℝ) / (b a).volume) l (𝓝 0) := by
  have hV : Tendsto (fun a ↦ (b a).volume) l atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hL
  have hLog : Tendsto (fun a ↦ Real.log (b a).side.val / (b a).volume) l (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : 0 < (3 : ℝ))).tendsto_div_nhds_zero.comp hL
    change Tendsto (fun a ↦ Real.log (b a).side.val / (b a).side.val ^ ((3 : ℕ) : ℝ)) l (𝓝 0) at h
    simpa only [Box.volume, Real.rpow_natCast] using h
  have hBoundLim : Tendsto
      (fun a ↦ (Real.log (D + 1) + 3 * Real.log (b a).side.val) / (b a).volume) l (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp hV).const_mul (Real.log (D + 1))).add (hLog.const_mul 3)
    simpa only [div_eq_mul_inv, add_mul, mul_assoc, Function.comp_def, mul_zero, add_zero] using h
  refine squeeze_zero' (Eventually.of_forall fun a ↦
    div_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))) (b a).volume_pos.le) ?_ hBoundLim
  filter_upwards [hN, (tendsto_atTop.1 hL) 1] with a hn ha
  have hVol := (b a).volume_pos
  have h1 : 1 ≤ (b a).volume := by
    rw [Box.volume, ← one_pow (n := 3)]
    exact pow_le_pow_left₀ zero_le_one ha _
  have hLe : ((b a).particles : ℝ) + 1 ≤ (D + 1) * (b a).volume := by
    rw [add_mul, one_mul]
    exact add_le_add hn h1
  have hLogLe := Real.log_le_log (by positivity : 0 < ((b a).particles : ℝ) + 1) hLe
  rw [Real.log_mul (by positivity : D + 1 ≠ 0) hVol.ne', Box.volume, Real.log_pow, Nat.cast_ofNat] at hLogLe
  exact div_le_div_of_nonneg_right hLogLe hVol.le

private theorem large_cuttingAssignmentPenalty (T : Temperature) {D ε : ℝ}
    (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ penalty : ℝ, 0 ≤ penalty ∧ T.val * D * Real.log (1 + Real.exp (-penalty)) ≤ ε / 2 := by
  let p := 2 * T.val * D / ε + 1
  have hp : 0 ≤ p := add_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) T.property.le) hD) hε.le) zero_le_one
  refine ⟨p, hp, ?_⟩
  have h1 : 0 < 1 + p := by linarith
  have hExp : Real.exp (-p) ≤ (1 + p)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos p) h1).2 (by simpa only [add_comm] using Real.add_one_le_exp p)
  have hLog : Real.log (1 + Real.exp (-p)) ≤ Real.exp (-p) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-p))
    linarith
  calc
    _ ≤ (T.val * D) * Real.exp (-p) := mul_le_mul_of_nonneg_left hLog (mul_nonneg T.property.le hD)
    _ ≤ (T.val * D) * (1 + p)⁻¹ := mul_le_mul_of_nonneg_left hExp (mul_nonneg T.property.le hD)
    _ = (T.val * D) / (1 + p) := rfl
    _ ≤ ε / 2 := by
      apply (div_le_iff₀ h1).2
      have h : (ε / 2) * (1 + p) = T.val * D + ε := by
        unfold p
        field_simp [hε.ne']
        ring
      rw [h]
      linarith

set_option maxHeartbeats 850000 in
/-- At bounded density a fixed penalty makes the scaled numerical costs of
cutting and number dephasing arbitrarily small for large boxes. -/
theorem exists_eventually_cuttingCanonical_cost_small {α : Type*} {l : Filter α}
    (b : α → Box) (T : Temperature) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hL : Tendsto (fun a ↦ (b a).side.val) l atTop)
    (hN : ∀ᶠ a in l, ((b a).particles : ℝ) ≤ D * (b a).volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ penalty ≥ (0 : ℝ), ∀ᶠ a in l, cuttingCanonicalLossBound (b a) / (b a).volume ≤ ε ∧
      (cuttingMixtureSeamCost (b a).side T (Real.sqrt (b a).side.val) penalty C (b a).particles +
        T.val * Real.log ((b a).particles + 1 : ℝ)) / (b a).volume ≤ ε := by
  obtain ⟨penalty, hpen, hPenCost⟩ := large_cuttingAssignmentPenalty T hD hε
  refine ⟨penalty, hpen, ?_⟩
  let M := cuttingCanonicalLossBound ∘ b
  let A := 6 * D + 1
  let V (a : α) := (b a).volume
  let w (a : α) := Real.sqrt (b a).side.val
  have hA : 0 ≤ A := by dsimp only [A]; linarith
  have hM : ∀ᶠ a in l, 0 ≤ M a ∧ M a ≤ A * V a / w a := by
    filter_upwards [hN, (tendsto_atTop.1 hL) 1] with a hn hLarge
    exact ⟨cuttingCanonicalLossBound_nonneg (b a), cuttingCanonicalLossBound_le (b a) hn hLarge⟩
  have hLT : Tendsto (fun a ↦ M a / V a) l (𝓝 0) := by
    have hW := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hL)).const_mul A
    have hWT : Tendsto (fun a ↦ A / w a) l (𝓝 0) := by
      simpa only [w, div_eq_mul_inv, Function.comp_def, mul_zero] using hW
    refine squeeze_zero' (hM.mono (fun a ha ↦ div_nonneg ha.1 (b a).volume_pos.le)) ?_ hWT
    filter_upwards [hM] with a ha
    apply (div_le_iff₀ (b a).volume_pos).2
    exact ha.2.trans_eq (by ring)
  have hCollar := tendsto_cuttingCollar_entropy_penalty b T M hA hL hM
  have hSeam := tendsto_cuttingCanonical_seamCost b hC hL hN
  have hNumber := tendsto_cuttingCanonical_numberEntropy b hD hL hN
  let err (a : α) := (C * (b a).particles / (w a) ^ 2 +
    T.val * (M a * (penalty + Real.log (2 * oneParticleHeatTrace (b a).side T)) + Real.log 2) +
    T.val * Real.log ((b a).particles + 1 : ℝ)) / V a
  have hErr : Tendsto err l (𝓝 0) := by
    have h := (hSeam.add (((hLT.const_mul penalty).add hCollar).const_mul T.val)).add
      (hNumber.const_mul T.val)
    simp only [mul_zero, add_zero] at h
    refine h.congr (fun a ↦ ?_)
    dsimp only [err, w, V]
    ring
  have hSmall := (tendsto_order.1 hErr).2 _ (by linarith : 0 < ε / 2)
  have hLoss := (tendsto_order.1 hLT).2 _ hε
  filter_upwards [hN, hSmall, hLoss] with a hn he hm
  refine ⟨hm.le, ?_⟩
  have hNP : (((b a).particles : ℝ) / V a) ≤ D := (div_le_iff₀ (b a).volume_pos).2 hn
  have hPen : (T.val * (b a).particles * Real.log (1 + Real.exp (-penalty))) / V a ≤ ε / 2 := by
    rw [show (T.val * (b a).particles * Real.log (1 + Real.exp (-penalty))) / V a =
      (T.val * (((b a).particles : ℝ) / V a)) * Real.log (1 + Real.exp (-penalty)) by ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNP T.property.le)
      (Real.log_nonneg (by linarith [Real.exp_pos (-penalty)]))).trans hPenCost
  calc
    _ = err a + (T.val * (b a).particles * Real.log (1 + Real.exp (-penalty))) / V a := by
      dsimp only [err, M, Function.comp_apply, cuttingCanonicalLossBound, w, V, cuttingMixtureSeamCost]
      ring
    _ ≤ _ := by linarith only [he.le, hPen]

set_option maxHeartbeats 850000 in
/-- Large periodic Gibbs boxes give fixed-number Dirichlet sector mixtures
with vanishing density loss and specific free-energy excess. -/
theorem eventually_canonical_dirichletSectors_of_large_box {α : Type*} {l : Filter α}
    (b : α → Box) (v : Interaction) (T : Temperature) {D : ℝ} (hD : 0 ≤ D)
    (hL : Tendsto (fun a ↦ (b a).side.val) l atTop)
    (hN : ∀ᶠ a in l, ((b a).particles : ℝ) ≤ D * (b a).volume)
    (hZ : ∀ᶠ a in l, 0 < interactionPartitionFunction (b a) v T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in l, ∃ p : Fin ((b a).particles + 1) → ℝ,
      (∀ n, 0 ≤ p n) ∧ (∑ n, p n) = 1 ∧
      (∀ n, 0 < p n → 0 < cuttingDirichletPartitionFunction ⟨n.val, (b a).side⟩ v (Real.sqrt (b a).side.val) T) ∧
      0 ≤ (((b a).particles : ℝ) - ∑ n, p n * (n.val : ℝ)) / (b a).volume ∧
      (((b a).particles : ℝ) - ∑ n, p n * (n.val : ℝ)) / (b a).volume ≤ ε ∧
      (∑ n, p n * cuttingDirichletFreeEnergy ⟨n.val, (b a).side⟩ v (Real.sqrt (b a).side.val) T) /
        (b a).volume ≤ canonicalFreeEnergy (b a) v T / (b a).volume + ε := by
  obtain ⟨C, hC, hTrial⟩ := exists_cuttingRetainedTrial_of_canonical
  obtain ⟨penalty, hpen, hBounds⟩ := exists_eventually_cuttingCanonical_cost_small b T hC.le hD hL hN hε
  let w (a : α) := Real.sqrt (b a).side.val
  filter_upwards [hZ, hBounds] with a hz hB
  obtain ⟨r, hLo, hHi, hf⟩ := hTrial (b a) v T (w a) 1 penalty (Real.sqrt_pos.2 (b a).side.property)
    zero_lt_one hpen hz
  have hMean := r.meanParticles_eq_sum
  have hFree := r.sum_dirichletFreeEnergy_le T
  refine ⟨r.numberWeight, r.numberWeight_nonneg, r.sum_numberWeight,
    r.dirichletPartition_pos_of_numberWeight_pos T, ?_, ?_, ?_⟩
  · rw [← hMean]
    exact div_nonneg hLo (b a).volume_pos.le
  · rw [← hMean]
    exact (div_le_div_of_nonneg_right hHi (b a).volume_pos.le).trans hB.1
  · have hE : r.freeEnergy T ≤ canonicalFreeEnergy (b a) v T +
        cuttingMixtureSeamCost (b a).side T (w a) penalty C (b a).particles := by
      dsimp only [cuttingMixtureSeamCost]
      linarith only [hf]
    have hF := div_le_div_of_nonneg_right (hFree.trans (add_le_add_left hE _)) (b a).volume_pos.le
    refine hF.trans ?_
    rw [add_assoc, add_div]
    exact add_le_add le_rfl hB.2

end
end BoseEinstein
