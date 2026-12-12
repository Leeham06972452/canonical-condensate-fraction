import BoseEinstein.CuttingBulkLimit
import BoseEinstein.CuttingFluctuatingNumber

/-!
# Bulk comparison with fluctuating-number trials
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

private theorem eventually_canonicalFreeEnergy_le_singleCellMixture
    (v : Interaction) (T : Temperature) (L R : SideLength) {w gap d D ξ ε : ℝ}
    (r : CuttingFiniteMixture L v T w) (hw : 0 < w) (hGap : confinementRange v < gap)
    (hd : 0 < d) (hD : d ≤ D) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hε : 0 < ε)
    (hPacking : 2 * D * (R.val + gap) ^ 3 < 1)
    (hDensity : |r.mean / (L.val + gap) ^ 3 - d| ≤ ξ * d / 8) :
    ∀ᶠ b in thermodynamic d, canonicalSpecificFreeEnergy b v T ≤
      (1 - ξ) * (r.freeEnergy / (L.val + gap) ^ 3) +
        ε + 2 * D * ξ * max 0 (cuttingDirichletFreeEnergy ⟨1, R⟩ v (R.val / 2) T) := by
  let I (_ : Fin 1) := r.Index
  let _ (_ : Fin 1) : Fintype r.Index := r.fintype
  have h := @eventually_canonicalFreeEnergy_le_slabMixture 1 I (fun _ ↦ r.fintype)
    v T (fun _ ↦ L) (fun _ ↦ w) (fun _ ↦ 1) R gap d D ξ ε hGap hd hD hξ hξ₁ hε hPacking
    (fun _ ↦ hw) (fun _ ↦ zero_le_one) (by simp)
    (fun _ ↦ r.particles) (fun _ ↦ r.weight) (fun _ i ↦ (r.weight_pos i).le) (fun _ ↦ r.weight_sum)
    (fun _ ↦ r.positive_partition)
    (by simpa only [Fin.sum_univ_one, one_div, inv_mul_eq_div, CuttingFiniteMixture.mean] using hDensity)
  exact h.mono (fun b hb ↦ by
    simpa only [canonicalSpecificFreeEnergy, Fin.sum_univ_one, one_div, inv_mul_eq_div, CuttingFiniteMixture.freeEnergy]
      using hb.2)

set_option maxHeartbeats 1800000 in
/-- The bulk free energy is bounded above by any frequently attained specific
cost of a particle-number mixture with the prescribed limiting mean density. -/
theorem canonicalBulkFreeEnergy_le_of_frequently_numberMixture {α : Type*} {l : Filter α}
    (L : α → SideLength) (p : α → ℕ → ℝ) (m E : α → ℝ)
    (v : Interaction) (T : Temperature) {r D d A : ℝ}
    (hr : confinementRange v < r) (hPacking : 54 * r ^ 3 * D ≤ 1) (hd : d ∈ Ioo 0 D)
    (hL : Tendsto (fun a ↦ (L a).val) l atTop)
    (hMean : Tendsto (fun a ↦ m a / (L a).val ^ 3) l (𝓝 d))
    (hState : ∀ᶠ a in l, (∀ n, 0 ≤ p a n) ∧ HasSum (p a) 1 ∧
      HasSum (fun n ↦ p a n * (n : ℝ)) (m a) ∧
      HasSum (fun n ↦ p a n * canonicalFreeEnergy ⟨n, L a⟩ v T) (E a) ∧
      (∀ n, 0 < p a n → 0 < interactionPartitionFunction ⟨n, L a⟩ v T))
    (hOften : ∃ᶠ a in l, (E a - T.val * ∑' n, Real.negMulLog (p a n)) / (L a).val ^ 3 ≤ A) :
    canonicalBulkFreeEnergy v T d ≤ A := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let R : SideLength := ⟨r, (confinementRange_pos v).trans hr⟩
  have hP : 2 * D * (R.val + r) ^ 3 < 1 := by
    change 2 * D * (r + r) ^ 3 < 1
    rw [show 2 * D * (r + r) ^ 3 = (8 / 27) * (54 * r ^ 3 * D) by ring]
    linarith
  let U := 2 * D * max 0 (cuttingDirichletFreeEnergy ⟨1, R⟩ v (R.val / 2) T)
  have hU : 0 ≤ U := mul_nonneg (mul_nonneg (by norm_num) (hd.1.trans hd.2).le) (le_max_left _ _)
  let K := |A| + U + 1
  have hK : 0 < K := by dsimp only [K]; linarith [abs_nonneg A]
  let ξ := min (1 / 2) (ε / (4 * K))
  let η := min (ε / 8) (ξ * d / 16)
  have hξ : 0 < ξ := lt_min (by norm_num) (by positivity)
  have hξ₁ : ξ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hη : 0 < η := lt_min (by positivity) (by have := hd.1; positivity)
  have hηε : η ≤ ε / 8 := min_le_left _ _
  have hηd : η ≤ ξ * d / 16 := min_le_right _ _
  have hξK : ξ * K ≤ ε / 4 := by
    calc
      _ ≤ (ε / (4 * K)) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
      _ = _ := by field_simp [hK.ne']
  have hReserve : ξ * (-A + U) ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left (show -A + U ≤ K by dsimp only [K]; linarith [neg_le_abs A]) hξ.le).trans hξK
  have hDensityBound : ∀ᶠ a in l, m a ≤ D * (L a).val ^ 3 :=
    ((tendsto_order.1 hMean).2 D hd.2).mono
      (fun a ha ↦ (div_le_iff₀ (pow_pos (L a).property 3)).mp ha.le)
  have hCut := eventually_cuttingFiniteMixture_of_numberMixtures L p m E v T (hd.1.trans hd.2).le hη
    hL hDensityBound hState
  let P (a : α) := ((L a).val + r) ^ 3
  let V (a : α) := (L a).val ^ 3
  let t (a : α) := V a / P a
  have hT : Tendsto t l (𝓝 1) := tendsto_cuttingCell_volumeFraction L r hL
  have hTD : Tendsto (fun a ↦ t a * (m a / V a)) l (𝓝 d) := by
    simpa only [one_mul] using hT.mul hMean
  have hTC : Tendsto (fun a ↦ t a * (A + η)) l (𝓝 (A + η)) := by
    simpa only [one_mul] using hT.mul_const (A + η)
  have hNear := Metric.tendsto_nhds.1 hTD η hη
  have hUpper := (tendsto_order.1 hTC).2 (A + 2 * η) (by linarith)
  obtain ⟨a, ha, ⟨trial, hNum, hCost⟩, hNearₐ, hUpperₐ⟩ :=
    (hOften.and_eventually (hCut.and (hNear.and hUpper))).exists
  have hV : 0 < V a := pow_pos (L a).property 3
  have hPₐ : 0 < P a := pow_pos (add_pos (L a).property R.property) _
  have ht₀ : 0 ≤ t a := div_nonneg hV.le hPₐ.le
  have ht₁ : t a ≤ 1 := by
    apply (div_le_iff₀ hPₐ).2
    rw [one_mul]
    exact pow_le_pow_left₀ (L a).property.le (le_add_of_nonneg_right R.property.le) _
  have hSplit (x : ℝ) : x / P a = t a * (x / V a) := by
    dsimp only [t]
    field_simp [hV.ne', hPₐ.ne']
  have hNum' : |trial.mean / P a - d| ≤ ξ * d / 8 := by
    rw [hSplit]
    have h := abs_sub_le (t a * (trial.mean / V a)) (t a * (m a / V a)) d
    have h₁ : |t a * (trial.mean / V a) - t a * (m a / V a)| ≤ η := by
      rw [← mul_sub, abs_mul, abs_of_nonneg ht₀]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht₁).trans hNum
    have h₂ : |t a * (m a / V a) - d| ≤ η := by simpa only [Real.dist_eq] using hNearₐ.le
    exact h.trans ((add_le_add h₁ h₂).trans (by linarith only [hηd]))
  have hCost' : trial.freeEnergy / P a ≤ A + 2 * η := by
    rw [hSplit]
    have hCostₐ : trial.freeEnergy / V a ≤ A + η := hCost.trans (add_le_add ha le_rfl)
    exact (mul_le_mul_of_nonneg_left hCostₐ ht₀).trans hUpperₐ.le
  have hLarge := eventually_canonicalFreeEnergy_le_singleCellMixture v T (L a) R trial
    (Real.sqrt_pos.2 (L a).property) hr hd.1 hd.2.le hξ hξ₁ hη hP hNum'
  have hFinal : ∀ᶠ b in thermodynamic d, canonicalSpecificFreeEnergy b v T ≤ A + ε := by
    filter_upwards [hLarge] with b hb
    refine hb.trans ?_
    calc
      _ ≤ (1 - ξ) * (A + 2 * η) + η + ξ * U := by
        have heq : 2 * D * ξ * max 0 (cuttingDirichletFreeEnergy ⟨1, R⟩ v (R.val / 2) T) = ξ * U := by
          dsimp only [U]
          ring
        rw [heq]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hCost' (sub_nonneg.2 hξ₁.le)) le_rfl) le_rfl
      _ = A + ξ * (-A + U) + 3 * η - ξ * (2 * η) := by ring
      _ ≤ A + ε / 4 + 3 * (ε / 8) := (sub_le_self _ (mul_nonneg hξ.le (by positivity))).trans
        (add_le_add (add_le_add le_rfl hReserve) (mul_le_mul_of_nonneg_left hηε (by norm_num)))
      _ ≤ _ := by linarith
  let _ := thermodynamic_neBot hd.1.le
  exact le_of_tendsto (tendsto_canonicalSpecificFreeEnergy v T hr hPacking hd) hFinal

end
end BoseEinstein
