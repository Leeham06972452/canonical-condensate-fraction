import BoseEinstein.Thermodynamic

/-!
# Sharp canonical estimates in the bulk limit

At each step of a dilute sequence, choose a thermodynamic box with a
vanishing error in the normalized free energy. A sequential lower bound
on these boxes then gives the lower bound on the bulk free energy.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

private theorem exists_thermodynamic_diagonal {A : ℕ → Box → ℝ}
    {a d K : ℕ → ℝ} (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hA : ∀ᶠ n in atTop, Tendsto (A n) (thermodynamic (d n)) (𝓝 (a n))) :
    ∃ B : ℕ → Box, (∀ᶠ n in atTop, K n ≤ (B n).side.val) ∧
      Tendsto (fun n ↦ (B n).side.val) atTop atTop ∧
      Tendsto (fun n ↦ (B n).density - d n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ A n (B n) - a n) atTop (𝓝 0) := by
  let e (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hNat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro L
    filter_upwards [tendsto_atTop.1 tendsto_natCast_atTop_atTop L] with n hn
    exact hn.trans (le_add_of_nonneg_right zero_le_one)
  have he₀ : Tendsto e atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hNat
  have hBox : ∀ᶠ n in atTop, ∃ B : Box, max (K n) (n : ℝ) ≤ B.side.val ∧
      dist B.density (d n) < e n ∧ dist (A n B) (a n) < e n := by
    filter_upwards [hd, hA] with n hdn hAn
    let _ := thermodynamic_neBot hdn
    have hSide := tendsto_atTop.1 (tendsto_side_thermodynamic (d n)) (max (K n) (n : ℝ))
    have hDensity := Metric.tendsto_nhds.1 (tendsto_density_thermodynamic (d n)) (e n) (he n)
    have hValue := Metric.tendsto_nhds.1 hAn (e n) (he n)
    exact (hSide.and (hDensity.and hValue)).exists
  classical
  let B (n : ℕ) : Box := if h : ∃ B : Box, max (K n) (n : ℝ) ≤ B.side.val ∧
      dist B.density (d n) < e n ∧ dist (A n B) (a n) < e n then h.choose
    else ⟨0, ⟨1, zero_lt_one⟩⟩
  have hB : ∀ᶠ n in atTop, max (K n) (n : ℝ) ≤ (B n).side.val ∧
      dist (B n).density (d n) < e n ∧ dist (A n (B n)) (a n) < e n :=
    hBox.mono fun n hn ↦ by simpa only [B, dite_eq_left hn] using hn.choose_spec
  refine ⟨B, hB.mono (fun n hn ↦ (le_max_left (K n) (n : ℝ)).trans hn.1), ?_, ?_, ?_⟩
  · apply tendsto_atTop.2
    intro L
    filter_upwards [tendsto_atTop.1 tendsto_natCast_atTop_atTop L, hB] with n hn hb
    exact hn.trans ((le_max_right (K n) (n : ℝ)).trans hb.1)
  · apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hB, (tendsto_order.1 he₀).2 ε hε] with n hn hne
    simpa only [Real.dist_eq, sub_zero] using hn.2.1.trans hne
  · apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hB, (tendsto_order.1 he₀).2 ε hε] with n hn hne
    simpa only [Real.dist_eq, sub_zero] using hn.2.2.trans hne

/-- A sharp sequential lower bound on large canonical boxes, together with
the bulk upper bound, gives the normalized bulk free-energy limit. The
upper bound ensures the diagonal boxes lie in the bounded-excess regime
of the sequential estimate. -/
theorem tendsto_of_thermodynamic_diagonal_bounds
    {A : ℕ → Box → ℝ} {a d K : ℕ → ℝ} {d₀ J : ℝ}
    (hd₀ : ∀ᶠ n in atTop, 0 ≤ d n) (hd : Tendsto d atTop (𝓝 d₀))
    (hA : ∀ᶠ n in atTop, Tendsto (A n) (thermodynamic (d n)) (𝓝 (a n)))
    (hUpper : ∀ x > J, ∀ᶠ n in atTop, a n < x)
    (hLower : ∀ B : ℕ → Box, (∀ᶠ n in atTop, K n ≤ (B n).side.val) →
      Tendsto (fun n ↦ (B n).side.val) atTop atTop →
      Tendsto (fun n ↦ (B n).density) atTop (𝓝 d₀) →
      (∃ C : ℝ, ∀ᶠ n in atTop, A n (B n) ≤ C) →
      ∀ x < J, ∀ᶠ n in atTop, x < A n (B n)) :
    Tendsto a atTop (𝓝 J) := by
  obtain ⟨B, hK, hSide, hDensity, hErr⟩ := exists_thermodynamic_diagonal (K := K) hd₀ hA
  have hdB : Tendsto (fun n ↦ (B n).density) atTop (𝓝 d₀) := by
    simpa only [sub_add_cancel, zero_add] using hDensity.add hd
  have hBound : ∃ C : ℝ, ∀ᶠ n in atTop, A n (B n) ≤ C := by
    refine ⟨J + 2, ?_⟩
    filter_upwards [hUpper (J + 1) (by linarith), (tendsto_order.1 hErr).2 1 zero_lt_one]
      with n hn hne
    change a n < J + 1 at hn
    linarith only [hn, hne]
  apply tendsto_order.2
  refine ⟨fun x hx ↦ ?_, hUpper⟩
  let z := (x + J) / 2
  have hz : z < J := by dsimp only [z]; linarith
  have hxz : 0 < z - x := by dsimp only [z]; linarith
  filter_upwards [hLower B hK hSide hdB hBound z hz, (tendsto_order.1 hErr).2 (z - x) hxz]
    with n hn hne
  change z < A n (B n) at hn
  change x < a n
  linarith only [hn, hne]

end
end BoseEinstein
