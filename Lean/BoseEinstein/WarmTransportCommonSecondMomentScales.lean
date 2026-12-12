import BoseEinstein.WarmTransportCommonAcceptedSecondMoment
import BoseEinstein.WarmTransportRoundedHeldSiteEnvelope
import BoseEinstein.CanonicalSubperiodTerminalMesh

/-! Uniform clearance and overlap budgets on the physical rounded meshes. -/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- At fixed physical unary coefficients and terminal atom coefficient,
the accepted-route second moment is arbitrarily small in the ordered
rounded large-site, dilute, and thermodynamic limits. The same choice also
makes the fitted two-edge exclusion budget and local partition costs small. -/
theorem eventually_roundedWarmCommonSecondMomentBudgets
    (v : Interaction) (density : ℕ → ℝ) (hρ : ∀ i, 0 < density i)
    (hρ₀ : Tendsto density atTop (𝓝 0))
    {base : ℕ} (hb : 4 ≤ base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {upper lower atom ε : ℝ} (hLower : 0 < lower) (hAtom : 0 ≤ atom) (hε : 0 < ε) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (density i),
      let b := scaledBox (hρ i) box
      let u := (v.densityDilation (hρ i)).scatteringLength
      let clearance := u ^ (1 / 16 : ℝ)
      ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
        let r := torusMeshWidth b.side mesh.siteCount
        let cap := ⌊r ^ 10⌋₊
        let M := max upper 2 / r ^ 3
        let G := max 1 (2 / lower)
        let B := 4 * Real.pi * clearance ^ 3
        let κ := 56 * M * B + (atom / nominal) * (2 * G - 1)
        0 ≤ atom / nominal ∧ 0 < lower / r ^ 3 ∧ 0 ≤ clearance ∧ clearance < r / 4 ∧
        M * (((cap + 1 : ℕ) : ℝ) * B) ≤ 1 / 8 ∧
        ((2 * (4 * cap + cap) : ℕ) : ℝ) * B < (r / 2) ^ 3 ∧
        κ * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹ ∧
        Real.exp ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
          (κ * (379 * (base : ℝ) * 61 ^ 3))) - 1 ≤ ε := by
  have hb₀ : 0 < base := by omega
  let G := max 1 (2 / lower)
  let C := atom * (2 * G - 1)
  let D := 379 * (base : ℝ) * 61 ^ 3
  let A := 54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1
  let κMax := min ((319 * (10233 * (base : ℝ)))⁻¹ / D) (Real.log (1 + ε) / (A * D))
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 < A := by
    have := sub_pos.mpr hContract
    dsimp [A]
    positivity
  have hκMax : 0 < κMax := by
    dsimp only [κMax]
    exact lt_min (by positivity) (div_pos (Real.log_pos (by linarith)) (mul_pos hA hD))
  have hC := (tendsto_inv_atTop_zero.const_mul C : Tendsto (fun n : ℝ ↦ C * n⁻¹) atTop (𝓝 (C * 0)))
  rw [mul_zero] at hC
  let u (i : ℕ) := (v.densityDilation (hρ i)).scatteringLength
  let clearance i := (u i) ^ (1 / 16 : ℝ)
  let B i := 4 * Real.pi * (clearance i) ^ 3
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, Interaction.scatteringLength_densityDilation, zero_mul, Function.comp_apply] using
      h.mul_const v.scatteringLength
  have hClr : Tendsto clearance atTop (𝓝 0) := by
    change Tendsto ((fun x : ℝ ↦ x ^ (1 / 16 : ℝ)) ∘ u) atTop (𝓝 0)
    simpa only [Real.zero_rpow (by norm_num : (1 / 16 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1 / 16) (Or.inr (by norm_num))).tendsto.comp hu
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa only [B, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero] using (hClr.pow 3).const_mul (4 * Real.pi)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hC.eventually_le_const (half_pos hκMax)] with nominal hn hCN
  have hn₀ : 0 < nominal := one_pos.trans_le hn
  let bound := max upper 2 / nominal ^ 3
  let count := ((base : ℝ) * nominal) ^ 10
  have hbound : 0 < bound := div_pos (zero_lt_two.trans_le (le_max_right _ _)) (pow_pos hn₀ _)
  have hcount : 0 < count := by dsimp [count]; positivity
  have hSmall (c : ℝ) : Tendsto (fun i ↦ c * B i) atTop (𝓝 0) := by simpa only [mul_zero] using hB.const_mul c
  filter_upwards [hClr.eventually_lt_const (by positivity : 0 < nominal / 4),
    (hSmall (bound * (count + 1))).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8),
    (hSmall (10 * count)).eventually_lt_const (by positivity : 0 < (nominal / 2) ^ 3),
    (hSmall (56 * bound)).eventually_le_const (half_pos hκMax)] with i hCl hLocal hEdge hLoss
  refine Eventually.of_forall fun box ↦ ?_
  intro b u' clr L mesh r cap M G' B' κ
  have hr : nominal ≤ r := by
    dsimp only [r]
    rw [mesh.torusMeshWidth_siteCount hb₀]
    exact mesh.fineSide_mem.1
  have hr₀ := hn₀.trans_le hr
  have hr' : r ≤ (base : ℝ) * nominal := by
    dsimp only [r]
    rw [mesh.torusMeshWidth_siteCount hb₀]
    exact mesh.fineSide_mem.2.le
  have hcap : (cap : ℝ) ≤ count :=
    (Nat.floor_le (pow_nonneg hr₀.le 10)).trans (pow_le_pow_left₀ hr₀.le hr' 10)
  have hm : M ≤ bound := div_le_div_of_nonneg_left (zero_le_two.trans (le_max_right _ _))
    (pow_pos hn₀ 3) (pow_le_pow_left₀ hn₀.le hr 3)
  have hclr : 0 ≤ clr := Real.rpow_nonneg (Interaction.scatteringLength_pos _).le _
  have hb₁ : 0 ≤ B' := by dsimp [B']; positivity
  have hLoss' : 56 * M * B' ≤ κMax / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) hb₁).trans hLoss
  have hAtom' : atom / nominal * (2 * G' - 1) ≤ κMax / 2 := by
    convert hCN using 1
    dsimp only [C, G, G']
    rw [div_eq_mul_inv]
    ring
  have hκ : κ ≤ κMax := by dsimp only [κ]; linarith only [hLoss', hAtom']
  have hConv : A * (κ * D) ≤ Real.log (1 + ε) := by
    have h := (le_div_iff₀ (mul_pos hA hD)).mp (hκ.trans (min_le_right _ _))
    exact (by linarith only [h, show A * (κ * D) = κ * (A * D) by ring])
  refine ⟨div_nonneg hAtom hn₀.le, div_pos hLower (pow_pos hr₀ _), hclr,
    hCl.trans_le (div_le_div_of_nonneg_right hr (by norm_num)), ?_, ?_,
    (le_div_iff₀ hD).mp (hκ.trans (min_le_left _ _)), ?_⟩
  · have hCoeff : ((cap + 1 : ℕ) : ℝ) ≤ count + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add_left hcap 1
    calc
      _ ≤ bound * ((count + 1) * B') :=
        mul_le_mul hm (mul_le_mul_of_nonneg_right hCoeff hb₁) (by positivity) hbound.le
      _ = (bound * (count + 1)) * B' := by ring
      _ ≤ _ := hLocal
  · have hc : ((2 * (4 * cap + cap) : ℕ) : ℝ) ≤ 10 * count := by push_cast; linarith only [hcap]
    exact ((mul_le_mul_of_nonneg_right hc hb₁).trans_lt hEdge).trans_le
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hr (by norm_num)) 3)
  · have h := Real.exp_le_exp.mpr hConv
    rw [Real.exp_log (by positivity)] at h
    change Real.exp (A * (κ * D)) - 1 ≤ ε
    linarith only [h]

end
end BoseEinstein
