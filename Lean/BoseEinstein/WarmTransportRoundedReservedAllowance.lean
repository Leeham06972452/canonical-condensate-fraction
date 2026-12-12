import BoseEinstein.WarmTransportRoundedObservedDensity

/-! The reserved root costs at most one mark at the exact terminal normalization. -/

namespace BoseEinstein

open MeasureTheory Filter Set GoodSiteRouting MarkedSegment MarkedSegment.WholePeriodBath
open scoped Topology ENNReal

noncomputable section

/-- At a fixed mark window multiplier the inverse terminal normalization is
bounded by a constant divided by the actual mesh width. -/
theorem one_div_roundedWarmTerminalNormalization_le {b : Box} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {η β t₀ w : ℝ} (hη : 0 < η) (hβ : 0 < β) (ht : 0 < t₀) (hw : w ∈ Ico (0 : ℝ) (1 / 2))
    (site : Child m) (cell : Child n) :
    let r := torusMeshWidth b.side m
    let k := ⌊t₀ * r ^ 2 / β⌋₊
    let U := torusTerminalCube b.side site w cell
    β ≤ t₀ * r ^ 2 → (t₀ ^ 2 * r / 4) ^ 3 ≤ (torusTerminalCubeWidth b.side m n w) ^ 3 →
    1 / (roundedWarmCandidateMarkRate η k * (volume : Measure (Torus b.side)).real U) ≤
      192 / (η * β * t₀ ^ 5 * r) := by
  intro r k U hPeriod hWidth
  let a := (volume : Measure (Torus b.side)).real U
  have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hP : (0 : ℝ) < halfPieces k := by exact_mod_cast halfPieces_pos k
  have hk : (k : ℝ) * β ≤ t₀ * r ^ 2 := (le_div_iff₀ hβ).mp (Nat.floor_le (by positivity))
  have hTime : (halfPieces k : ℝ) * β ≤ 3 * t₀ * r ^ 2 := by
    simp only [halfPieces, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    linarith only [hk, hPeriod]
  have hVolume : a = (torusTerminalCubeWidth b.side m n w) ^ 3 := by
    dsimp only [a, U]
    rw [Measure.real_def, volume_torusTerminalCube b.side hm hn site cell hw.1 hw.2.le,
      ENNReal.toReal_ofReal (pow_nonneg (torusTerminalCubeWidth_pos b.side hm hn hw.2).le _)]
  have hALower : t₀ ^ 6 * r ^ 3 ≤ 64 * a := by
    rw [hVolume]
    nlinarith only [hWidth]
  have hVol : 0 < a := by
    rw [hVolume]
    exact pow_pos (torusTerminalCubeWidth_pos b.side hm hn hw.2) _
  have hNorm : 0 < roundedWarmCandidateMarkRate η k * a :=
    mul_pos (div_pos hη hP) hVol
  apply (div_le_div_iff₀ hNorm (by positivity : 0 < η * β * t₀ ^ 5 * r)).mpr
  rw [one_mul, roundedWarmCandidateMarkRate, div_mul_eq_mul_div, ← mul_div_assoc]
  apply (le_div_iff₀ hP).mpr
  have hLower := mul_le_mul_of_nonneg_left hALower hη.le
  have hTime' := mul_le_mul_of_nonneg_left hTime (show 0 ≤ η * t₀ ^ 5 * r from by positivity)
  nlinarith only [hLower, hTime']

/-- A bound on the loss of a single mark in each normalized terminal count. -/
def RoundedWarmReservedAllowanceAt (b : Box) (β : ℝ) (base : ℕ) (nominal t₀ η tolerance : ℝ) : Prop :=
  ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
    let r := torusMeshWidth b.side mesh.siteCount
    let k := ⌊t₀ * r ^ 2 / β⌋₊
    ∀ {n : ℕ}, 0 < n → ∀ {w : ℝ}, w ∈ Ico (0 : ℝ) (1 / 2) →
    (t₀ ^ 2 * r / 4) ^ 3 ≤ (torusTerminalCubeWidth b.side mesh.siteCount n w) ^ 3 →
    ∀ (site : Child mesh.siteCount) (cell : Child n),
      let U := torusTerminalCube b.side site w cell
      1 / (roundedWarmCandidateMarkRate η k * (volume : Measure (Torus b.side)).real U) ≤ tolerance

set_option maxHeartbeats 1500000 in
/-- A reserved mark contributes arbitrarily little to normalized terminal
counts, uniformly over every admissible terminal cube on the rounded mesh. -/
theorem eventually_one_div_roundedWarmTerminalNormalization_le
    (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    {θ : ℝ} (hθ : 0 < θ) (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hb : 0 < base) {η t₀ tolerance : ℝ} (hη : 0 < η) (ht : 0 < t₀) (hTol : 0 < tolerance) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      RoundedWarmReservedAllowanceAt (scaledBox (hρ i) box) (scaledInverseTemperature (ρ i) (T i))
        base nominal t₀ η tolerance := by
  let β (i : ℕ) := scaledInverseTemperature (ρ i) (T i)
  let β₀ := (4 * Real.pi) / (idealTemperature 1 * θ)
  let lo := β₀ / 2
  let hi := 2 * β₀
  have hβ₀ : 0 < β₀ := div_pos (by positivity) (mul_pos (idealTemperature_pos one_pos) hθ)
  have hLo : 0 < lo := half_pos hβ₀
  have hβ : Tendsto β atTop (𝓝 β₀) := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).2
  have hLo' : lo < β₀ := half_lt_self hβ₀
  have hHi : β₀ < hi := by dsimp only [hi]; linarith only [hβ₀]
  let mass := η * lo * t₀ ^ 5
  have hMass : 0 < mass := mul_pos (mul_pos hη hLo) (pow_pos ht _)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (hi / t₀),
    eventually_ge_atTop (192 / (tolerance * mass))] with nominal hn₁ hnClock hnMass
  filter_upwards [hβ.eventually_const_lt hLo', hβ.eventually_lt_const hHi] with i hβlo hβhi
  filter_upwards with box
  let b := scaledBox (hρ i) box
  intro L mesh r k n hn w hw hWidth site cell U
  have hrNom : nominal ≤ r := by
    change nominal ≤ torusMeshWidth b.side mesh.siteCount
    rw [mesh.torusMeshWidth_siteCount hb]
    exact mesh.fineSide_mem.1
  have hr₁ := hn₁.trans hrNom
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hClock : β i ≤ t₀ * r ^ 2 := by
    have hWide : nominal ≤ r ^ 2 := hrNom.trans (by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr₁)])
    calc
      _ ≤ hi := hβhi.le
      _ ≤ nominal * t₀ := (div_le_iff₀ ht).mp hnClock
      _ = t₀ * nominal := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hWide ht.le
  have hden : mass * r ≤ η * β i * t₀ ^ 5 * r := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβlo.le hη.le)
      (pow_nonneg ht.le _)) hr.le
  have hNom := (div_le_iff₀ (mul_pos hTol hMass)).mp (hnMass.trans hrNom)
  have hSmall : 192 / (mass * r) ≤ tolerance := (div_le_iff₀ (mul_pos hMass hr)).mpr (by
    nlinarith only [hNom])
  exact (one_div_roundedWarmTerminalNormalization_le (mesh.siteCount_pos hb) hn hη (hLo.trans hβlo) ht hw
    site cell hClock hWidth).trans ((div_le_div_of_nonneg_left (by norm_num) (mul_pos hMass hr) hden).trans hSmall)

end
end BoseEinstein
