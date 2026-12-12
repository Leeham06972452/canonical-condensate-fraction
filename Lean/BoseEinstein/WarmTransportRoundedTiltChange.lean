import BoseEinstein.WarmTransportRoundedHeldMarginScales

/-! # Uniform cost of the common threshold tilt -/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

theorem warmTransportTiltChange_le {ε : ℝ} (hε : 0 ≤ ε) (hHalf : ε ≤ 1 / 2) :
    (1 - ε)⁻¹ - (1 - ε) ≤ 4 * ε := by
  have hDenom : 0 < 1 - ε := by linarith only [hHalf]
  rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hDenom]
  nlinarith only [mul_nonneg hε (sub_nonneg.mpr hHalf), hε]

/-- The common tilted readouts incur a clearance cost that vanishes
uniformly over all rounded meshes in the same spatial order of limits. -/
theorem eventually_roundedWarmTiltChange_le
    (v : Interaction) (density : ℕ → ℝ) (hρ : ∀ i, 0 < density i)
    (hρ₀ : Tendsto density atTop (𝓝 0)) {base : ℕ} (hb : 0 < base) {upper error : ℝ}
    (hError : 0 < error) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (density i),
      let b := scaledBox (hρ i) box
      let u := (v.densityDilation (hρ i)).scatteringLength
      ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
        let r := torusMeshWidth b.side mesh.siteCount
        let cap := ⌊r ^ 10⌋₊
        let M := max upper 2 / r ^ 3
        let B := 4 * Real.pi * (u ^ (1 / 16 : ℝ)) ^ 3
        let ε := M * (cap : ℝ) * B
        0 ≤ ε ∧ ε ≤ 1 / 2 ∧ (1 - ε)⁻¹ - (1 - ε) ≤ error := by
  let t := min (1 / 2 : ℝ) (error / 4)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have hCost := eventually_roundedWarmHeldClearanceCost v density hρ hρ₀ hb (upper := upper)
    (c := 1) (γ := 1) one_pos one_pos ht
  filter_upwards [eventually_ge_atTop (1 : ℝ), hCost] with nominal hNom hCost
  filter_upwards [hCost] with i hCost
  filter_upwards [hCost] with box hCost
  intro b u L mesh r cap M B ε
  have hr : 1 ≤ r := hNom.trans (by
    dsimp only [r]
    rw [mesh.torusMeshWidth_siteCount hb]
    exact mesh.fineSide_mem.1)
  have hr₀ := zero_lt_one.trans_le hr
  have hrPow : r ≤ r ^ 10 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hr (by decide : 1 ≤ 10))
  have hCap : (1 : ℝ) ≤ cap := by
    exact_mod_cast (Nat.le_floor (by simpa only [Nat.cast_one] using hr.trans hrPow) : 1 ≤ cap)
  have hCount : r ≤ 2 * (cap : ℝ) := by
    have h := Nat.lt_floor_add_one (r ^ 10)
    linarith only [hCap, hrPow, h]
  have hε : 0 ≤ ε := by
    have hu : 0 ≤ u := (Interaction.scatteringLength_pos _).le
    dsimp only [ε, M, B]
    positivity
  have hClear := hCost L mesh
  change (cap : ℝ) * (M * (((2 * cap : ℕ) : ℝ) * B)) / (1 * 1 * r) ≤ t at hClear
  simp only [one_mul, Nat.cast_mul, Nat.cast_ofNat] at hClear
  have hεt : ε ≤ t := by
    apply le_trans _ hClear
    rw [le_div_iff₀ hr₀]
    convert mul_le_mul_of_nonneg_left hCount hε using 1
    dsimp only [ε]
    ring
  have hHalf := hεt.trans (min_le_left _ _)
  exact ⟨hε, hHalf, (warmTransportTiltChange_le hε hHalf).trans (by
    linarith only [hεt.trans (min_le_right _ _)])⟩

end
end BoseEinstein
