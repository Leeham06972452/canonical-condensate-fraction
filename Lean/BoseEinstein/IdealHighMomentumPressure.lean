import BoseEinstein.IdealDispersionPressure

/-!
# Pressure change under a high-momentum kinetic-energy reduction
-/

namespace BoseEinstein

noncomputable section

/-- Shrink the kinetic energy above the prescribed momentum radius. -/
def reducedHighModeGap (L : SideLength) (β m ε P : ℝ) (k : Mode) : ℝ :=
  if P < momentumNorm L k then β * (ε * rescaledKineticCoefficient * momentumNorm L k ^ 2 + m)
  else idealModeGap L β m k

set_option maxHeartbeats 1400000 in
/-- Lowering the high dispersion changes the logarithmic partition function
by a Gaussian tail times a one-body heat trace. -/
theorem reducedHighModeGap_logPartition_sub_le (L : SideLength) {β₀ β m ε P : ℝ}
    (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β) (hm : 0 < m) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hP : 0 ≤ P) (hCut : 1 ≤ β₀ * ε * rescaledKineticCoefficient * P ^ 2) :
    let a := β₀ * ε * rescaledKineticCoefficient / 2
    let T : Temperature := ⟨a⁻¹, inv_pos.2 (div_pos (mul_pos (mul_pos hβ₀ hε) rescaledKineticCoefficient_pos) (by norm_num))⟩
    0 ≤ idealDispersionLogPartition (reducedHighModeGap L β m ε P) - massiveIdealLogPartition L β m ∧
      idealDispersionLogPartition (reducedHighModeGap L β m ε P) - massiveIdealLogPartition L β m ≤
        (2 * Real.exp (-a * P ^ 2)) * oneParticleHeatTrace L T := by
  let a := β₀ * ε * rescaledKineticCoefficient / 2
  have ha : 0 < a := div_pos (mul_pos (mul_pos hβ₀ hε) rescaledKineticCoefficient_pos) (by norm_num)
  let T : Temperature := ⟨a⁻¹, inv_pos.2 ha⟩
  let W := oneParticleBoltzmannWeight L T
  let g := reducedHighModeGap L β m ε P
  let f := idealModeGap L β m
  have hβ' : 0 < β := hβ₀.trans_le hβ
  have hw (k : Mode) : W k = Real.exp (-a * momentumNorm L k ^ 2) := by
    unfold W oneParticleBoltzmannWeight
    change Real.exp (-momentumNorm L k ^ 2 / a⁻¹) = _
    rw [div_inv_eq_mul, mul_comm]
    congr 1
    ring
  have hc (k : Mode) : (2 * a) * momentumNorm L k ^ 2 ≤
      β * (ε * rescaledKineticCoefficient * momentumNorm L k ^ 2) := by
    calc
      _ = β₀ * (ε * rescaledKineticCoefficient * momentumNorm L k ^ 2) := by dsimp only [a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hβ (by positivity [rescaledKineticCoefficient_pos])
  have hLow (k : Mode) : β * (ε * rescaledKineticCoefficient * momentumNorm L k ^ 2 + m) ≤ f k := by
    have h := mul_le_of_le_one_left (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg (momentumNorm L k))) hε₁
    exact mul_le_mul_of_nonneg_left (add_le_add (by rwa [mul_assoc]) le_rfl) hβ'.le
  have hGap₀ (k : Mode) : 0 < g k := by
    unfold g reducedHighModeGap
    split
    · exact mul_pos hβ' (add_pos_of_nonneg_of_pos (by positivity [rescaledKineticCoefficient_pos]) hm)
    · exact mul_pos hβ' (add_pos_of_nonneg_of_pos (by positivity [rescaledKineticCoefficient_pos]) hm)
  have hGap (k : Mode) : g k ≤ f k := by
    unfold g reducedHighModeGap
    split
    · exact hLow k
    · exact le_rfl
  have hMajor (k : Mode) : (2 * a) * momentumNorm L k ^ 2 ≤ g k :=
    (hc k).trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm.le) hβ'.le).trans
      (by unfold g reducedHighModeGap; split; exact le_rfl; exact hLow k))
  have hExp (k : Mode) : Real.exp (-g k) ≤ W k := by
    rw [hw, neg_mul]
    exact Real.exp_le_exp.2 (neg_le_neg ((mul_le_mul_of_nonneg_right (show a ≤ 2 * a by linarith) (sq_nonneg _)).trans (hMajor k)))
  have hS : Summable (fun k ↦ idealLogWeight (g k)) := summable_idealDispersionLogPartition
    ((summable_oneParticleBoltzmannWeight L T).of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hExp)
  have hS' : Summable (fun k ↦ idealLogWeight (f k)) := summable_idealDispersionLogPartition
    ((summable_oneParticleBoltzmannWeight L T).of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _)
      (fun k ↦ (Real.exp_le_exp.2 (neg_le_neg (hGap k))).trans (hExp k)))
  have hPoint (k : Mode) : idealLogWeight (g k) - idealLogWeight (f k) ≤
      (2 * Real.exp (-a * P ^ 2)) * W k := by
    by_cases hk : P < momentumNorm L k
    · have hpq := pow_le_pow_left₀ hP hk.le 2
      have haP : 1 ≤ (2 * a) * P ^ 2 := by dsimp only [a]; linarith only [hCut]
      have h1 : 1 ≤ g k :=
        haP.trans ((mul_le_mul_of_nonneg_left hpq (mul_nonneg (by norm_num) ha.le)).trans (hMajor k))
      have hHalf : Real.exp (-g k) ≤ (1 : ℝ) / 2 := by
        rw [Real.exp_neg, one_div]
        exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)).2
          (by linarith only [Real.add_one_le_exp (g k), h1])
      have hSplit : Real.exp (-g k) ≤ Real.exp (-a * P ^ 2) * W k := by
        rw [hw, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have hP' := mul_le_mul_of_nonneg_left hpq ha.le
        nlinarith only [hMajor k, hP']
      refine (sub_le_self _ (idealLogWeight_nonneg ((hGap₀ k).le.trans (hGap k)))).trans ?_
      exact (idealLogWeight_le_two_exp_neg hHalf).trans
        ((mul_le_mul_of_nonneg_left hSplit (by norm_num)).trans_eq (by ring))
    · have heq : g k = f k := by simp only [g, reducedHighModeGap, ite_eq_right hk, f]
      rw [heq, sub_self]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _)) (Real.exp_nonneg _)
  change 0 ≤ idealDispersionLogPartition g - massiveIdealLogPartition L β m ∧
    idealDispersionLogPartition g - massiveIdealLogPartition L β m ≤
      (2 * Real.exp (-a * P ^ 2)) * oneParticleHeatTrace L T
  rw [massiveIdealLogPartition_eq_dispersion]
  have hLower : 0 ≤ (∑' k, idealLogWeight (g k)) - (∑' k, idealLogWeight (f k)) :=
    sub_nonneg.2 (hS'.tsum_le_tsum (fun k ↦
      sub_nonneg.1 (idealLogWeight_gap_difference_bounds (hGap₀ k) (hGap k)).1) hS)
  have hUpper := hasSum_le hPoint (hS.sub hS').hasSum
    ((summable_oneParticleBoltzmannWeight L T).hasSum.mul_left (2 * Real.exp (-a * P ^ 2)))
  rw [hS.tsum_sub hS'] at hUpper
  exact ⟨hLower, hUpper⟩

end
end BoseEinstein
