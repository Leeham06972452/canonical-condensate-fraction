import BoseEinstein.CondensateProofScales

/-!
# Parameters for the long-cycle probe estimate

The anchored bridge estimates in Section 8 have six losses. The bulk
contact constant may depend on the short initial time, so the healing-time
fraction can only be chosen after that time has been fixed.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

private theorem exp_neg_le_one_div {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp x])

private theorem exists_pos_lt_mul_lt {a c ε : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ x ∈ Ioo (0 : ℝ) a, c * x < ε := by
  let x := min (a / 2) (ε / (2 * (c + 1)))
  have hx : 0 < x := lt_min (half_pos ha) (by positivity)
  have hMul := (le_div_iff₀ (show 0 < 2 * (c + 1) by positivity)).mp
    (show x ≤ ε / (2 * (c + 1)) from min_le_right _ _)
  exact ⟨x, ⟨hx, (min_le_left _ _).trans_lt (by linarith)⟩, by linarith only [hMul, hx, hε]⟩

/-- With error budget `ε` (taken to be `δ/6` below the critical point),
choose `D₂` and `M`, then `clearance`, `d`, `τ` and `ε₀`, in that order. The
constraint `D₂ * sqrt τ < A` keeps the retained anchors in the triple cube. -/
theorem exists_condensate_probe_parameters {ε A Dmin clearanceMax dMax τMax εMax : ℝ} {Mmin : ℕ}
    {CD CClear Cnear Ctime Cfield cD cnear : ℝ} {tail : ℕ → ℝ} {Cbulk : ℝ → ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hclearanceMax : 0 < clearanceMax) (hdMax : 0 < dMax)
    (hτMax : 0 < τMax) (hεMax : 0 < εMax) (hCD : 0 ≤ CD) (hCClear : 0 ≤ CClear)
    (hCnear : 0 ≤ Cnear) (hCtime : 0 ≤ Ctime) (hCfield : 0 ≤ Cfield)
    (hcD : 0 < cD) (hcnear : 0 < cnear) (hbulk : ∀ d > 0, 0 ≤ Cbulk d)
    (htail : Tendsto tail atTop (𝓝 0)) :
    ∃ D₂ > max 1 Dmin, ∃ M : ℕ, Mmin < M ∧ ∃ clearance ∈ Ioo (0 : ℝ) clearanceMax,
      ∃ d ∈ Ioo (0 : ℝ) dMax, ∃ τ ∈ Ioo (0 : ℝ) τMax, D₂ * Real.sqrt τ < A ∧
        ∃ ε₀ ∈ Ioo (0 : ℝ) εMax,
          CD * Real.exp (-(cD * D₂ ^ 2)) + tail M + CClear * clearance ^ 2 +
            Cnear * M * Real.exp (-(cnear * clearance ^ 2 / d)) +
            (Cbulk d * M + Ctime) * τ + Cfield * ε₀ < ε := by
  let k := ε / 6
  have hk : 0 < k := by dsimp [k]; positivity
  let D₂ := max (max 1 Dmin) (CD / (cD * k)) + 1
  have hD₂ : max 1 Dmin < D₂ := (le_max_left _ _).trans_lt (lt_add_one _)
  have hD₁ := (le_max_left (1 : ℝ) Dmin).trans_lt hD₂
  have hD₀ : 0 < D₂ := by linarith
  have hDbound : CD * Real.exp (-(cD * D₂ ^ 2)) < k := by
    have hcD₂ := mul_pos hcD (sq_pos_of_pos hD₀)
    calc
      CD * Real.exp (-(cD * D₂ ^ 2)) ≤ CD * (1 / (cD * D₂ ^ 2)) :=
        mul_le_mul_of_nonneg_left (exp_neg_le_one_div hcD₂) hCD
      _ = CD / (cD * D₂ ^ 2) := by rw [mul_one_div]
      _ < k := by
        apply (div_lt_iff₀ hcD₂).2
        have hDsmall : CD / (cD * k) < D₂ := (le_max_right _ _).trans_lt (lt_add_one _)
        have hlin := (div_lt_iff₀ (mul_pos hcD hk)).mp hDsmall
        have hsq := mul_le_mul_of_nonneg_right hD₁.le hD₀.le
        have hsq' := mul_le_mul_of_nonneg_left hsq (mul_pos hcD hk).le
        linarith only [hlin, hsq']
  obtain ⟨M, hM, hMbound⟩ := ((eventually_gt_atTop Mmin).and ((tendsto_order.1 htail).2 k hk)).exists
  obtain ⟨clearance, hClear, hClearsmall⟩ := exists_pos_lt_mul_lt (lt_min hclearanceMax zero_lt_one) hCClear hk
  have hclearance : clearance ∈ Ioo (0 : ℝ) clearanceMax := ⟨hClear.1, hClear.2.trans_le (min_le_left _ _)⟩
  have hClearbound : CClear * clearance ^ 2 < k := by
    apply lt_of_le_of_lt _ hClearsmall
    have hClearle := hClear.2.le.trans (min_le_right _ _)
    apply mul_le_mul_of_nonneg_left _ hCClear
    simpa [pow_two] using mul_le_of_le_one_right hClear.1.le hClearle
  have hClearconst : 0 < cnear * clearance ^ 2 := mul_pos hcnear (sq_pos_of_pos hClear.1)
  obtain ⟨d, hd, hdsmall⟩ := exists_pos_lt_mul_lt hdMax
    (div_nonneg (mul_nonneg hCnear (Nat.cast_nonneg M)) hClearconst.le) hk
  have hdbound : Cnear * M * Real.exp (-(cnear * clearance ^ 2 / d)) < k := by
    calc
      _ ≤ Cnear * M * (1 / (cnear * clearance ^ 2 / d)) :=
        mul_le_mul_of_nonneg_left (exp_neg_le_one_div (div_pos hClearconst hd.1)) (by positivity)
      _ = (Cnear * M / (cnear * clearance ^ 2)) * d := by rw [one_div_div]; ring
      _ < k := hdsmall
  have hApos : 0 < A / D₂ := div_pos hA hD₀
  have hBulkPos : 0 ≤ Cbulk d * M + Ctime :=
    add_nonneg (mul_nonneg (hbulk d hd.1) (Nat.cast_nonneg M)) hCtime
  obtain ⟨τ, hτ, hτsmall⟩ := exists_pos_lt_mul_lt (lt_min hτMax (sq_pos_of_pos hApos)) hBulkPos hk
  have hτ₀ : τ ∈ Ioo (0 : ℝ) τMax := ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
  have hAnchor : D₂ * Real.sqrt τ < A := by
    have hsqrt := Real.sqrt_lt_sqrt hτ.1.le (hτ.2.trans_le (min_le_right _ _))
    rw [Real.sqrt_sq hApos.le] at hsqrt
    simpa only [mul_comm] using (lt_div_iff₀ hD₀).mp hsqrt
  obtain ⟨ε₀, hε₀, hField⟩ := exists_pos_lt_mul_lt hεMax hCfield hk
  refine ⟨D₂, hD₂, M, hM, clearance, hclearance, d, hd, τ, hτ₀, hAnchor, ε₀, hε₀, ?_⟩
  dsimp [k] at hDbound hMbound hClearbound hdbound hτsmall hField
  linarith only [hDbound, hMbound, hClearbound, hdbound, hτsmall, hField]

end
end BoseEinstein
