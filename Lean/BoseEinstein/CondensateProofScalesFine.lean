import BoseEinstein.CondensateProofScales

/-!
# Uniform fine-scale estimates

These inequalities keep the Section 9 and Section 11 estimates valid for
every actual fine side in the interval allowed by the hierarchical mesh.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- The healing length eventually exceeds each fixed fine side. -/
theorem tendsto_condensate_healingSide {ι : Type*} {F : Filter ι} {u : ι → ℝ}
    {A : ℝ} (hA : 0 < A) (hu : Tendsto u F (𝓝[>] 0)) :
    Tendsto (fun i ↦ A / Real.sqrt (u i)) F atTop := by
  have hu₀ : ∀ᶠ i in F, 0 < u i := hu.eventually self_mem_nhdsWithin
  have hs : Tendsto (fun i ↦ Real.sqrt (u i)) F (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt (x := (0 : ℝ))
    rw [ContinuousAt, Real.sqrt_zero] at h
    exact h.comp (hu.mono_right nhdsWithin_le_nhds)
  apply tendsto_atTop.2
  intro l
  have hcut : 0 < A / max 1 l := div_pos hA (zero_lt_one.trans_le (le_max_left _ _))
  filter_upwards [hu₀, (tendsto_order.1 hs).2 _ hcut] with i hi hsi
  have hmax : max 1 l * Real.sqrt (u i) < A := by
    have hsmall := (lt_div_iff₀ (zero_lt_one.trans_le (le_max_left 1 l))).1 hsi
    linarith only [hsmall]
  exact (le_max_right _ _).trans ((lt_div_iff₀ (Real.sqrt_pos.2 hi)).2 hmax).le

/-- The recoupling exponent is small first by increasing the nominal fine
side and then by decreasing the interaction radius at that fixed side. -/
theorem eventually_condensate_encounter_parameter {ι : Type*} {F : Filter ι} {u : ι → ℝ}
    {B G ε : ℝ} {Cfine : ℝ → ℝ} (hG : 0 ≤ G) (hε : 0 < ε)
    (hu : Tendsto u F (𝓝[>] 0)) (hC : ∀ r > 0, 0 ≤ Cfine r)
    (hCbound : ∀ rNom > 0, ∃ Cmax : ℝ, ∀ r ∈ Ico rNom (B * rNom), Cfine r ≤ Cmax) :
    ∀ᶠ rNom : ℝ in atTop, ∀ᶠ i in F, ∀ r ∈ Ico rNom (B * rNom),
      Cfine r * (u i ^ (1 / 16 : ℝ)) ^ 3 + G / r ∈ Ico 0 ε := by
  filter_upwards [eventually_gt_atTop (G / (ε / 2)), eventually_gt_atTop (0 : ℝ)]
    with rNom hrBig hrPos
  obtain ⟨Cmax, hCmax⟩ := hCbound rNom hrPos
  have hpow : Tendsto (fun i ↦ u i ^ (1 / 16 : ℝ)) F (𝓝 0) := by
    have h := Real.continuousAt_rpow_const 0 (1 / 16) (Or.inr (by norm_num))
    rw [ContinuousAt, Real.zero_rpow (by norm_num : (1 / 16 : ℝ) ≠ 0)] at h
    exact h.comp (hu.mono_right nhdsWithin_le_nhds)
  have hsmall : Tendsto (fun i ↦ Cmax * (u i ^ (1 / 16 : ℝ)) ^ 3) F (𝓝 0) := by
    simpa using (hpow.pow 3).const_mul Cmax
  have hu₀ : ∀ᶠ i in F, 0 < u i := hu.eventually self_mem_nhdsWithin
  filter_upwards [hu₀, (tendsto_order.1 hsmall).2 _ (half_pos hε)] with i hi hSmall
  intro r hr
  have hr₀ := hrPos.trans_le hr.1
  have hRat : G / r < ε / 2 := by
    apply (div_lt_iff₀ hr₀).2
    have hmul := mul_le_mul_of_nonneg_right hr.1 (half_pos hε).le
    linarith only [(div_lt_iff₀ (half_pos hε)).1 hrBig, hmul]
  have hPow₀ : 0 ≤ (u i ^ (1 / 16 : ℝ)) ^ 3 := by positivity
  have hProd := mul_le_mul_of_nonneg_right (hCmax r hr) hPow₀
  exact ⟨add_nonneg (mul_nonneg (hC r hr₀) hPow₀) (div_nonneg hG hr₀.le),
    by linarith only [hProd, hSmall, hRat]⟩

/-- In the diverging-inverse-temperature branch, an elementary marked
segment fits strictly inside the half-period for every rounded fine side. -/
theorem eventually_condensate_segment_lt_halfPeriod {ι : Type*} {F : Filter ι} {β : ι → ℝ}
    (hβ : Tendsto β F atTop) {t B rNom : ℝ} (ht : 0 < t) (hr : 0 < rNom) :
    ∀ᶠ i in F, ∀ r ∈ Ico rNom (B * rNom), 2 * t * r ^ 2 < β i / 2 := by
  filter_upwards [(tendsto_atTop.1 hβ) (4 * t * (B * rNom) ^ 2 + 1)] with i hi
  intro r hrr
  have hsq : r ^ 2 ≤ (B * rNom) ^ 2 := by
    apply pow_le_pow_left₀ (hr.le.trans hrr.1) hrr.2.le
  have hmul := mul_le_mul_of_nonneg_left hsq ht.le
  linarith only [hi, hmul]

/-- The odd-period rounding in the finite-temperature branch keeps the
duration comparable to `t₀ r²` once one period is shorter than `t₀ r²`. -/
theorem condensate_odd_segment_duration {a β : ℝ} (hβ : 0 < β) (h : β ≤ a) :
    let P := 2 * ⌊a / β⌋₊ + 1
    Odd P ∧ a ≤ (P : ℝ) * β ∧ (P : ℝ) * β ≤ 3 * a := by
  dsimp only
  refine ⟨⟨⌊a / β⌋₊, rfl⟩, ?_, ?_⟩
  · have hf := (div_lt_iff₀ hβ).1 (Nat.lt_floor_add_one (a / β))
    push_cast
    linarith only [hf, h]
  · have hf := (le_div_iff₀ hβ).1 (Nat.floor_le (div_nonneg (hβ.le.trans h) hβ.le))
    push_cast
    linarith only [hf, h]

/-- Subdivide the terminal interior into equal cubes while retaining the
specified factor-two interval for their side lengths. -/
theorem exists_condensate_terminal_subdivision {a L : ℝ} (ha : 0 < a) (h : a ≤ L) :
    ∃ n : ℕ, 0 < n ∧ ∃ side ∈ Icc (a / 2) a, L = (n : ℝ) * side := by
  let n := ⌈L / a⌉₊
  have hn₀ : 0 < (n : ℝ) := (div_pos (ha.trans_le h) ha).trans_le (Nat.le_ceil _)
  have hUpper : L / a ≤ n := Nat.le_ceil _
  have hLower : (n : ℝ) < L / a + 1 := Nat.ceil_lt_add_one (div_nonneg (ha.le.trans h) ha.le)
  have hLower' : (n : ℝ) ≤ 2 * (L / a) := by
    have hOne : 1 ≤ L / a := (le_div_iff₀ ha).2 (by simpa using h)
    linarith only [hOne, hLower]
  refine ⟨n, by exact_mod_cast hn₀, L / n, ⟨?_, ?_⟩, ?_⟩
  · apply (le_div_iff₀ hn₀).2
    have hm := (le_div_iff₀ ha).1 (show (n : ℝ) / 2 ≤ L / a by linarith only [hLower'])
    linarith only [hm]
  · apply (div_le_iff₀ hn₀).2
    simpa [mul_comm] using (div_le_iff₀ ha).1 hUpper
  · field_simp

/-- A vanishing correction to the kernel comparison factor can be included in
the additive remainder of the lower bound. -/
theorem condensate_absorb_kernel_error {e E d D : ℝ}
    (he : e ≤ 1) (hE : 0 ≤ E) (hd : 0 ≤ d) (hD : 0 ≤ D) :
    (e - (E + D)) / (1 + d) ≤ (e - E) / (1 + d + D) := by
  have h₁ : 0 < 1 + d := by linarith
  have h₂ : 0 < 1 + d + D := by linarith
  apply (div_le_div_iff₀ h₁ h₂).2
  have hm := mul_nonneg hD (show 0 ≤ 1 + d + D - (e - E) by linarith)
  linarith only [hm]

/-- At fixed nominal side the sparse-list overhead `(r/K)^(1-ν)` vanishes
uniformly, since the number of fine cells per coarse side grows in the dilute
limit. -/
theorem eventually_condensate_sparse_ratio_lt {ι : Type*} {F : Filter ι} {K : ι → ℝ}
    (hK : Tendsto K F atTop) {B rNom ν ε : ℝ} (hB : 1 < B) (hr : 0 < rNom)
    (hν : ν < 1) (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ r ∈ Ico rNom (B * rNom), (r / K i) ^ (1 - ν) < ε := by
  have hExp := sub_pos.mpr hν
  have hT : Tendsto (fun t : ℝ ↦ t ^ (1 - ν)) (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuousAt_rpow_const 0 (1 - ν) (Or.inr hExp.le)
    rw [ContinuousAt, Real.zero_rpow hExp.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have ht₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨q, hq₀, hq⟩ := (ht₀.and ((tendsto_order.1 hT).2 _ hε)).exists
  filter_upwards [(tendsto_atTop.1 hK) (B * rNom / q)] with i hi
  have hi₀ := (div_pos (mul_pos (show 0 < B by linarith) hr) hq₀).trans_le hi
  intro r hrr
  have hq' : r / K i ≤ q := by
    apply (div_le_iff₀ hi₀).2
    linarith only [hrr.2, (div_le_iff₀ hq₀).1 hi]
  exact (Real.rpow_le_rpow (div_nonneg (hr.le.trans hrr.1) hi₀.le) hq' hExp.le).trans_lt hq

/-- The numerical threshold for routing can be met without changing the
sparse-list exponent relation `B^ν = 2`. -/
theorem exists_condensate_branching_exponent (C : ℝ) :
    ∃ B : ℕ, 30 < B ∧ C / (B : ℝ) < 1 / 2 ∧
      ∃ ν ∈ Ioo (0 : ℝ) 1, (B : ℝ) ^ ν = 2 := by
  obtain ⟨B, hB⟩ := exists_nat_gt (max (30 : ℝ) (2 * C))
  have hB₃₀ : (30 : ℝ) < B := (le_max_left _ _).trans_lt hB
  have hB₀ : 0 < (B : ℝ) := by linarith
  have hB₂ : (2 : ℝ) < B := by linarith
  have hlog₂ := Real.log_pos one_lt_two
  have hlogB := Real.log_pos (show 1 < (B : ℝ) by linarith)
  refine ⟨B, by exact_mod_cast hB₃₀, ?_, Real.log 2 / Real.log (B : ℝ), ⟨?_, ?_⟩, ?_⟩
  · have hMul := (le_max_right (30 : ℝ) (2 * C)).trans_lt hB
    exact (div_lt_iff₀ hB₀).2 (by linarith only [hMul])
  · exact div_pos hlog₂ hlogB
  · exact (div_lt_one hlogB).2 (Real.log_lt_log zero_lt_two hB₂)
  · rw [Real.rpow_def_of_pos hB₀, mul_div_cancel₀ _ hlogB.ne', Real.exp_log zero_lt_two]

end
end BoseEinstein
