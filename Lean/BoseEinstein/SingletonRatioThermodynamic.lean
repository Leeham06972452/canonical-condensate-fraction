import BoseEinstein.SingletonAdjacentRatio

/-!
# Lower bounds on the adjacent ratio from the specific free-energy limit

If a ratio is small, its one-sided defect keeps the following ratios
small through a positive density increment. The resulting upper bound
on the free-energy secant contradicts convexity of the specific limit.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

private theorem exists_thermodynamic_side_density_bounds {d : ℝ} {P : Box → Prop}
    (h : ∀ᶠ b in thermodynamic d, P b) :
    ∃ L ε : ℝ, 0 < ε ∧ ∀ b : Box, L ≤ b.side.val → |b.density - d| < ε → P b := by
  obtain ⟨S, hS, R, hR, hP⟩ := eventually_inf.mp h
  have h₁ := eventually_comap.mp (show ∀ᶠ b in comap (fun b : Box ↦ b.side.val) atTop, b ∈ S from hS)
  have h₂ := eventually_comap.mp (show ∀ᶠ b in comap Box.density (𝓝 d), b ∈ R from hR)
  obtain ⟨L, hL⟩ := eventually_atTop.mp h₁
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h₂
  refine ⟨L, ε, hε, fun b hb hρ ↦ hP b ⟨hL b.side.val hb b rfl, ?_⟩⟩
  exact hball (show b.density ∈ Metric.ball d ε by simpa only [Metric.mem_ball, Real.dist_eq] using hρ) b rfl

private theorem sum_adjacentDifference_ratio (F : ℕ → ℝ) (i n : ℕ) :
    (∑ k ∈ Finset.range n, adjacentDifference F (i + k)) = F (i + n) - F i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, adjacentDifference]
    rw [show i + n.succ = i + n + 1 by omega]
    ring

set_option maxHeartbeats 1100000 in
theorem eventually_boundedAdjacentPartitionRatio_lower_of_specificLimit (w : BoundedRepulsion)
    (T : Temperature) {f : ℝ → ℝ} {D d K : ℝ} (hd : d ∈ Ioo 0 D) (hK : 0 ≤ K)
    (hf : ConvexOn ℝ (Ioo 0 D) f)
    (hLim : ∀ x ∈ Ioo 0 D, Tendsto
      (fun b ↦ canonicalFreeEnergy b (.bounded w) T / b.volume) (thermodynamic x) (𝓝 (f x)))
    (hDef : ∀ b : Box, 1 ≤ b.side.val → ∀ i : ℕ, (i + 1 : ℝ) ≤ D * b.volume →
      boundedAdjacentPartitionRatio b w T (i + 1) ≤ boundedAdjacentPartitionRatio b w T i + K / b.volume) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧
      ∀ᶠ b in thermodynamic d, ∀ i : ℕ, |(i : ℝ) / b.volume - d| ≤ η →
        c ≤ boundedAdjacentPartitionRatio b w T i := by
  let s := slope f d (d / 2)
  let c := Real.exp ((s - 2) / T.val) / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  let h := min ((D - d) / 4) (c / (K + 1))
  have hD : 0 < D - d := sub_pos.mpr hd.2
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hhD : h ≤ (D - d) / 4 := min_le_left _ _
  have hhK : K * h ≤ c := by
    calc
      _ ≤ K * (c / (K + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK
      _ ≤ (K + 1) * (c / (K + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp
  have hhD' : d + h ∈ Ioo 0 D := ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hslope : h * s ≤ f (d + h) - f d := by
    have hL : d / 2 ∈ Ioo (0 : ℝ) D := ⟨by linarith [hd.1], by linarith [hd.1, hd.2]⟩
    have hMono := (hf.slope_mono hd) (show d / 2 ∈ Ioo 0 D \ {d} from ⟨hL, by
      simpa only [mem_singleton_iff] using (show d / 2 ≠ d by linarith [hd.1])⟩)
      (show d + h ∈ Ioo 0 D \ {d} from ⟨hhD', by
        simpa only [mem_singleton_iff] using (show d + h ≠ d by linarith)⟩) (by linarith [hd.1])
    change s ≤ slope f d (d + h) at hMono
    rw [slope_def_field, show d + h - d = h by ring] at hMono
    exact (mul_comm h s).le.trans ((le_div_iff₀ hh).mp hMono)
  let F (b : Box) := canonicalFreeEnergy b (.bounded w) T
  have hLim₀ : ∀ᶠ b in thermodynamic d, |F b / b.volume - f d| < h / 8 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hLim d hd)) (h / 8) (by positivity)
  have hLim₁ : ∀ᶠ b in thermodynamic (d + h), |F b / b.volume - f (d + h)| < h / 8 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hLim (d + h) hhD')) (h / 8) (by positivity)
  obtain ⟨L₀, ε₀, hε₀, hLoc₀⟩ := exists_thermodynamic_side_density_bounds hLim₀
  obtain ⟨L₁, ε₁, hε₁, hLoc₁⟩ := exists_thermodynamic_side_density_bounds hLim₁
  let η := min (ε₀ / 2) (min (ε₁ / 3) ((D - d) / 4))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let δ := min (ε₁ / 3) (min (h / 2) (min (h / (4 * (|s - 1| + 1))) ((D - d) / 4)))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hδ₁ : δ ≤ ε₁ / 3 := min_le_left _ _
  have hδh : δ ≤ h / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδs : δ ≤ h / (4 * (|s - 1| + 1)) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hδD : δ ≤ (D - d) / 4 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hV : Tendsto (fun b : Box ↦ b.volume⁻¹) (thermodynamic d) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp (tendsto_side_thermodynamic d))
  refine ⟨c, η, hc, hη, ?_⟩
  filter_upwards [(tendsto_atTop.1 (tendsto_side_thermodynamic d)) (max 1 (max L₀ L₁)),
    (tendsto_order.1 hV).2 δ hδ] with b hL hInv
  intro i hi
  let V := b.volume
  let n := ⌊h * V⌋₊
  let a := (n : ℝ) / V
  let B (j : ℕ) := b.withParticles j
  let r := boundedAdjacentPartitionRatio b w T
  have hV₀ : 0 < V := b.volume_pos
  have ha₁ : a ≤ h := (div_le_iff₀ hV₀).mpr (Nat.floor_le (mul_nonneg hh.le hV₀.le))
  have ha₂ : h - a < V⁻¹ := by
    have h := Nat.lt_floor_add_one (h * V)
    have h' := (lt_div_iff₀ hV₀).mpr h
    rw [add_div, one_div] at h'
    exact (sub_lt_iff_lt_add').mpr h'
  have ha₀ : 0 < a := by linarith [ha₂, hInv.trans_le hδh]
  have hρ₀ : |(B i).density - d| < ε₀ := hi.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hη₁ : η ≤ ε₁ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hηD : η ≤ (D - d) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hSpan : |a - h| ≤ V⁻¹ := by rw [abs_of_nonpos (sub_nonpos.mpr ha₁), neg_sub]; exact ha₂.le
  have hρ₁ : |(B (i + n)).density - (d + h)| < ε₁ := by
    change |((i + n : ℕ) : ℝ) / V - (d + h)| < ε₁
    rw [Nat.cast_add, add_div, show (i : ℝ) / V + (n : ℝ) / V - (d + h) =
      ((i : ℝ) / V - d) + (a - h) by dsimp only [a]; ring]
    exact (abs_add_le _ _).trans_lt (by linarith [hi, hSpan, hInv.trans_le hδ₁])
  have hL₀ : L₀ ≤ (B i).side.val := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL₁ : L₁ ≤ (B (i + n)).side.val := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hF₀ := abs_lt.mp (hLoc₀ (B i) hL₀ hρ₀)
  have hF₁ := abs_lt.mp (hLoc₁ (B (i + n)) hL₁ hρ₁)
  have hErr : (a - h) * (s - 1) ≤ h / 4 := by
    calc
      _ ≤ |(a - h) * (s - 1)| := le_abs_self _
      _ = |a - h| * |s - 1| := abs_mul _ _
      _ ≤ (h / (4 * (|s - 1| + 1))) * (|s - 1| + 1) :=
        mul_le_mul (hSpan.trans (hInv.trans_le hδs).le) (by linarith) (abs_nonneg _)
          (by positivity)
      _ = _ := by field_simp
  have hGap : a * (s - 1) ≤ (F (B (i + n)) - F (B i)) / V := by
    rw [sub_div]
    change - (h / 8) < F (B i) / V - f d ∧ F (B i) / V - f d < h / 8 at hF₀
    change - (h / 8) < F (B (i + n)) / V - f (d + h) ∧ F (B (i + n)) / V - f (d + h) < h / 8 at hF₁
    nlinarith [hF₀.2, hF₁.1, hslope, hErr]
  by_contra! hSmall
  have hCap (k : ℕ) (hk : k < n) : ((i + k : ℕ) : ℝ) + 1 ≤ D * V := by
    have hkn : (k : ℝ) / V ≤ a := div_le_div_of_nonneg_right (Nat.cast_le.mpr hk.le) hV₀.le
    apply (div_le_iff₀ hV₀).mp
    rw [Nat.cast_add, add_div, add_div, one_div]
    linarith [(abs_le.mp hi).2, hInv.trans_le hδD]
  have hChain (k : ℕ) (hk : k ≤ n) : r (i + k) ≤ r i + (k : ℝ) * (K / V) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hDef b ((le_max_left _ _).trans hL) (i + k) (hCap k (by omega))
      have hprev := ih (by omega)
      rw [Nat.add_succ, Nat.cast_succ]
      linarith
  have hTerms (k : ℕ) (hk : k ∈ Finset.range n) :
      adjacentDifference (fun j ↦ F (B j)) (i + k) ≤ s - 2 := by
    have hk₀ := Finset.mem_range.mp hk
    have hkn : (k : ℝ) / V ≤ h := (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₀.le) hV₀.le).trans ha₁
    have hr : r (i + k) ≤ Real.exp ((s - 2) / T.val) := by
      calc
        _ ≤ r i + (k : ℝ) * (K / V) := hChain k hk₀.le
        _ ≤ c + K * h := by
          rw [show (k : ℝ) * (K / V) = K * ((k : ℝ) / V) by ring]
          exact add_le_add hSmall.le (mul_le_mul_of_nonneg_left hkn hK)
        _ ≤ c + c := add_le_add le_rfl hhK
        _ = _ := by dsimp only [c]; ring
    rw [canonicalFreeEnergy_adjacent_eq_log_boundedRatio b w T (i + k)]
    have hLog := Real.log_le_log (boundedAdjacentPartitionRatio_pos b w T (i + k)) hr
    rw [Real.log_exp] at hLog
    have hMul := mul_le_mul_of_nonneg_left hLog T.property.le
    simpa only [mul_div_cancel₀ _ T.property.ne'] using hMul
  have hUp : F (B (i + n)) - F (B i) ≤ (n : ℝ) * (s - 2) := by
    rw [← sum_adjacentDifference_ratio (fun j ↦ F (B j))]
    calc
      _ ≤ ∑ _k ∈ Finset.range n, (s - 2) := Finset.sum_le_sum hTerms
      _ = _ := by simp [nsmul_eq_mul, mul_sub]
  have hGap' : (F (B (i + n)) - F (B i)) / V ≤ a * (s - 2) := by
    exact (div_le_div_of_nonneg_right hUp hV₀.le).trans_eq (by dsimp only [a]; ring)
  nlinarith [hGap.trans hGap']

/-- The ratio defect and the convex specific limit give the bounded-interaction adjacent limit. -/
theorem thermodynamic_bounded_adjacentFreeEnergy_of_ratioDefect (w : BoundedRepulsion)
    (T : Temperature) {f : ℝ → ℝ} {D d K : ℝ} (hd : d ∈ Ioo 0 D) (hK : 0 ≤ K)
    (hf : ConvexOn ℝ (Ioo 0 D) f)
    (hLim : ∀ x ∈ Ioo 0 D, Tendsto
      (fun b ↦ canonicalFreeEnergy b (.bounded w) T / b.volume) (thermodynamic x) (𝓝 (f x)))
    (hDef : ∀ b : Box, 1 ≤ b.side.val → ∀ i : ℕ, (i + 1 : ℝ) ≤ D * b.volume →
      boundedAdjacentPartitionRatio b w T (i + 1) ≤ boundedAdjacentPartitionRatio b w T i + K / b.volume) :
    HasDerivAt f (deriv f d) d ∧
      Tendsto (fun b : Box ↦ canonicalFreeEnergy b (.bounded w) T -
        canonicalFreeEnergy (b.withParticles (b.particles - 1)) (.bounded w) T)
        (thermodynamic d) (𝓝 (deriv f d)) := by
  obtain ⟨c, η, hc, hη, hLower⟩ :=
    eventually_boundedAdjacentPartitionRatio_lower_of_specificLimit w T hd hK hf hLim hDef
  let τ := min η ((D - d) / 4)
  have hτ : 0 < τ := lt_min hη (by linarith [hd.2])
  have hτ₁ : τ ≤ η := min_le_left _ _
  have hτ₂ : τ ≤ (D - d) / 4 := min_le_right _ _
  have hInv : Tendsto (fun b : Box ↦ b.volume⁻¹) (thermodynamic d) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp (tendsto_side_thermodynamic d))
  apply thermodynamic_adjacentFreeEnergy_of_particleDefect (canonicalFreeEnergy · (.bounded w) T)
    hd hf hLim (η := τ) (C := T.val * K / c) hτ (div_nonneg (mul_nonneg T.property.le hK) hc.le)
  filter_upwards [hLower, (tendsto_atTop.1 (tendsto_side_thermodynamic d)) 1,
    (tendsto_order.1 hInv).2 ((D - d) / 4) (by linarith [hd.2])] with b hb hL hV
  intro i hil hiu
  have hρ : |(i : ℝ) / b.volume - d| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
  have hCap : (i + 1 : ℝ) ≤ D * b.volume := by
    apply (div_le_iff₀ b.volume_pos).mp
    rw [add_div, one_div]
    linarith [hd.2]
  exact boundedAdjacentFreeEnergy_defect_of_ratio_lower b w T i hc hK (hb i hρ) (hDef b hL i hCap)

end
end BoseEinstein
