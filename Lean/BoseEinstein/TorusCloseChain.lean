import BoseEinstein.CloseChainWeight
import BoseEinstein.TorusShellVolume
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Close-chain volume on a cubic torus

The one-step clearance weight can be made uniformly small by increasing
its exponential penalty. The resulting chain estimate beats any fixed
exponential factor in the number of links.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

/-- The distances permitted for a link in a hard-sphere close chain. -/
def torusChainLink (L : SideLength) (a R : ℝ) : Set (Torus L × Torus L) :=
  {p | a ≤ torusDistance L p.1 p.2 ∧ torusDistance L p.1 p.2 ≤ a + R}

/-- The excess of a link distance over the hard-sphere radius. -/
def torusChainExcess (L : SideLength) (a : ℝ) (p : Torus L × Torus L) : ℝ :=
  torusDistance L p.1 p.2 - a

theorem measurableSet_torusChainLink (L : SideLength) (a R : ℝ) :
    MeasurableSet (torusChainLink L a R) :=
  (measurableSet_le measurable_const (continuous_torusDistance L).measurable).inter
    (measurableSet_le (continuous_torusDistance L).measurable measurable_const)

theorem measurable_torusDistance_at (L : SideLength) (x : Torus L) :
    Measurable (torusDistance L x) := by
  let d (p : Torus L × Torus L) := torusDistance L p.1 p.2
  let embed (y : Torus L) := (x, y)
  have hd : Continuous d := continuous_torusDistance L
  have he : Continuous embed := continuous_const.prodMk continuous_id
  exact (hd.comp he).measurable

private theorem lintegral_shell_exp_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {d : α → ℝ} (hd : Measurable d) {a R C δ rate : ℝ} (hR : 0 ≤ R)
    (hδ : 0 ≤ δ) (hRate : 0 ≤ rate) (hC₀ : 0 ≤ C)
    (hμ₀ : μ {y | a ≤ d y ∧ d y ≤ a + δ} ≤ ENNReal.ofReal (C * δ))
    (hμ : μ {y | a ≤ d y ∧ d y ≤ a + R} ≤ ENNReal.ofReal (C * R)) :
    (∫⁻ y, {y | a ≤ d y ∧ d y ≤ a + R}.indicator
      (fun y ↦ ENNReal.ofReal (Real.exp (-rate * (d y - a)))) y ∂μ) ≤
      ENNReal.ofReal (C * δ + Real.exp (-rate * δ) * (C * R)) := by
  let S₀ : Set α := {y | a ≤ d y ∧ d y ≤ a + δ}
  let S : Set α := {y | a ≤ d y ∧ d y ≤ a + R}
  let w := ENNReal.ofReal (Real.exp (-rate * δ))
  have hS₀ : MeasurableSet S₀ := (measurableSet_le measurable_const hd).inter (measurableSet_le hd measurable_const)
  have hS : MeasurableSet S := (measurableSet_le measurable_const hd).inter (measurableSet_le hd measurable_const)
  have hPoint (y : α) :
      S.indicator (fun y ↦ ENNReal.ofReal (Real.exp (-rate * (d y - a)))) y ≤
        S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) y + S.indicator (fun _ ↦ w) y := by
    by_cases hIn : y ∈ S
    · rw [Set.indicator_of_mem hIn, Set.indicator_of_mem hIn]
      have hLink : a ≤ d y ∧ d y ≤ a + R := hIn
      by_cases hNear : y ∈ S₀
      · rw [Set.indicator_of_mem hNear]
        refine (show ENNReal.ofReal (Real.exp (-rate * (d y - a))) ≤ 1 from ?_).trans (le_self_add)
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hRate) (sub_nonneg.mpr hLink.1)))
      · rw [Set.indicator_of_notMem hNear, zero_add]
        have hEdge : δ ≤ d y - a := by
          have h := (fun hLe : d y ≤ a + δ ↦ hNear ⟨hLink.1, hLe⟩)
          linarith [not_le.mp h]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hEdge (neg_nonpos.mpr hRate)))
    · rw [Set.indicator_of_notMem hIn]
      exact zero_le
  calc
    _ ≤ ∫⁻ y, S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) y + S.indicator (fun _ ↦ w) y ∂μ :=
      lintegral_mono hPoint
    _ = μ S₀ + w * μ S := by
      rw [lintegral_add_left (measurable_const.indicator hS₀), lintegral_indicator_const hS₀,
        lintegral_indicator_const hS, one_mul]
    _ ≤ ENNReal.ofReal (C * δ) + w * ENNReal.ofReal (C * R) :=
      add_le_add hμ₀ (mul_le_mul_of_nonneg_left hμ zero_le)
    _ = _ := by
      dsimp only [w]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_add (mul_nonneg hC₀ hδ)
        (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hC₀ hR))]

private theorem torusShellWeight_row_le {a R C δ rate : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hδ : 0 ≤ δ) (hδR : δ ≤ R) (hRate : 0 ≤ rate) (hC : C = 4 * Real.pi * (a + R) ^ 2)
    (L : SideLength) (x : Torus L) :
    (∫⁻ y, closeChainStepWeight (torusChainLink L a R) (torusChainExcess L a) rate (x, y)) ≤
      ENNReal.ofReal (C * δ + Real.exp (-rate * δ) * (C * R)) := by
  let μ := (volume : Measure (Torus L))
  let d := torusDistance L x
  have hC₀ : 0 ≤ C := by rw [hC]; positivity
  have hd : Measurable d := measurable_torusDistance_at L x
  have hμ₀ : μ {y | a ≤ d y ∧ d y ≤ a + δ} ≤ ENNReal.ofReal (C * δ) := by
    refine (volume_torusShell_le L x ha (le_add_of_nonneg_right hδ)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hSq : (a + δ) ^ 2 ≤ (a + R) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg ha hδ) (add_le_add le_rfl hδR) 2
    have hOne := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSq
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le)) hδ
    simpa only [hC, add_sub_cancel_left] using hOne
  have hμ : μ {y | a ≤ d y ∧ d y ≤ a + R} ≤ ENNReal.ofReal (C * R) := by
    simpa only [hC, add_sub_cancel_left] using volume_torusShell_le L x ha (le_add_of_nonneg_right hR)
  exact lintegral_shell_exp_le μ hd hR hδ hRate hC₀ hμ₀ hμ

set_option maxHeartbeats 650000 in
/-- The exponentially weighted mass of one link can be made uniformly small. -/
theorem exists_torusChainStepWeight_row_le {a R η : ℝ}
    (ha : 0 ≤ a) (hR : 0 < R) (hη : 0 < η) :
    ∃ rate : ℝ, 0 ≤ rate ∧ ∀ (L : SideLength) (x : Torus L),
      (∫⁻ y, closeChainStepWeight (torusChainLink L a R) (torusChainExcess L a) rate (x, y))
        ≤ ENNReal.ofReal η := by
  let C := 4 * Real.pi * (a + R) ^ 2
  have hC : 0 < C := by
    dsimp only [C]
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_pos (add_pos_of_nonneg_of_pos ha hR))
  let δ := min R (η / (2 * C))
  have hδ : 0 < δ := lt_min hR (div_pos hη (mul_pos two_pos hC))
  have hδR : δ ≤ R := min_le_left _ _
  have hSmall : C * δ ≤ η / 2 := by
    calc
      _ ≤ C * (η / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = _ := by field_simp
  have hExp : Tendsto (fun s : ℝ ↦ Real.exp (-s * δ) * (C * R)) atTop (𝓝 0) := by
    have hg : Tendsto (fun s : ℝ ↦ -s * δ) atTop atBot := by
      simpa only [Function.comp_def, id_eq, neg_mul] using
        (tendsto_neg_atTop_atBot.comp ((tendsto_mul_const_atTop_of_pos hδ).2 tendsto_id))
    simpa only [Function.comp_def, zero_mul] using (Real.tendsto_exp_atBot.comp hg).mul_const (C * R)
  obtain ⟨rate, hRate, hLarge⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((tendsto_order.1 hExp).2 (η / 2) (half_pos hη))).exists
  refine ⟨rate, hRate, fun L x ↦ ?_⟩
  exact (torusShellWeight_row_le ha hR.le hδ.le hδR hRate rfl L x).trans
    (ENNReal.ofReal_le_ofReal (by linarith))

set_option maxHeartbeats 550000 in
/-- The volume of a close chain from a bounded neighborhood of a center
decays faster than any prescribed geometric rate in the number of links. -/
theorem exists_uniform_torusCloseChainVolume_bound {a R r₀ η : ℝ}
    (ha : 0 ≤ a) (hR : 0 < R) (hr₀ : 0 ≤ r₀) (hη : 0 < η) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (L : SideLength) (z : Torus L) (n : ℕ),
      ((volume : Measure (Torus L)).prod (Measure.pi (fun _ : Fin n ↦ (volume : Measure (Torus L)))))
        {p | torusDistance L z p.1 ≤ r₀ ∧
          p.2 ∈ closeChainSet (torusChainLink L a R) (torusChainExcess L a) R p.1}
      ≤ C * (ENNReal.ofReal η) ^ n := by
  obtain ⟨rate, hRate, hRow⟩ := exists_torusChainStepWeight_row_le ha hR hη
  let A := ENNReal.ofReal (4 * Real.pi * r₀ ^ 2 * r₀)
  let B := ENNReal.ofReal (Real.exp (rate * R))
  refine ⟨A * B, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, fun L z n ↦ ?_⟩
  let Q : Set (Torus L) := {x | torusDistance L z x ≤ r₀}
  have hd : Measurable (torusDistance L z) := measurable_torusDistance_at L z
  have hQ : MeasurableSet Q := measurableSet_le hd measurable_const
  have hMass : (volume : Measure (Torus L)) Q ≤ A := by
    have hEq : Q = {x : Torus L | 0 ≤ torusDistance L z x ∧ torusDistance L z x ≤ r₀} := by
      ext x
      simp only [Q, mem_ofPred_eq, show 0 ≤ torusDistance L z x from Real.sqrt_nonneg _, true_and]
    rw [hEq]
    simpa only [A, sub_zero] using volume_torusShell_le L z (show (0 : ℝ) ≤ 0 from le_rfl) hr₀
  have hc : Measurable (torusChainExcess L a) := (continuous_torusDistance L).measurable.sub_const _
  calc
    _ ≤ (volume : Measure (Torus L)) Q * (B * (ENNReal.ofReal η) ^ n) :=
      measure_closeChainStart_le (S := torusChainLink L a R) (c := torusChainExcess L a)
        (measurableSet_torusChainLink L a R) hc (volume : Measure (Torus L)) hQ hRate (hRow L) n
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hMass zero_le

end
end BoseEinstein
