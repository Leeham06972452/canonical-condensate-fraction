import BoseEinstein.ExchangeFillingManyChartLowerAngularSurface

/-! Lower kinetic and discarded counts on the exact scale of the filling inequality. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private lintegral_fockPositionCount_lt_top from BoseEinstein.ExchangeFillingManyChartLowerFockMean

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable (v : Option C → Interaction) (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "Ω" => GibbsProductIndex L M v input
local notation "κ" => rescaledKineticCoefficient

omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem nativeGibbsLowerScreenCollarPopulation_ne_top (K : ℝ) :
    F.nativeGibbsLowerScreenCollarPopulation v input K ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr (fun c _ ↦ (lintegral_fockPositionCount_lt_top (input none) _
    (measurableSet_exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) M.val K)).ne)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1850000 in
/-- The full lower screening and angular kinetic increase is at most
`cap * u * shell`, with one original physical collar and the stationary
auxiliary surface allowance. -/
theorem exists_tsum_nativeGibbsLowerKineticCharge_scaled_le {A : ℝ} (hA : 0 ≤ A) :
    ∃ kineticCap : ℝ, 0 ≤ kineticCap ∧ ∀ {K r u shell : ℝ},
      0 < K → K ≤ M.val → F.IsCanonicalLower M.val K → 0 < r → r ≤ u → u * K ^ 2 = 1 →
      6 * r < L.val → 6 * r < M.val → 3 * r ≤ K / 8 →
      (∀ c, (input (some c)).translationInvariantSpatialMeans) →
      (∀ c, (input (some c)).meanParticles / M.val ^ 3 ≤ A) →
      (F.nativeGibbsLowerScreenCollarPopulation v input K).toReal +
        378 * A * (Fintype.card C : ℝ) * M.val ^ 2 * K ≤ shell →
      κ * (∑' x : Ω, (∏ s, (input s).fullSpectralWeight (x s)) *
        (F.nativeGibbsLowerKineticCharge v input M.val K r x).toReal) ≤ kineticCap * u * shell := by
  obtain ⟨D, hD, hScreen⟩ := F.exists_tsum_nativeGibbsLowerScreenCharge_le v input
  obtain ⟨B, hB, hKinetic⟩ := F.exists_tsum_nativeGibbsLowerKineticCharge_le_screen_add_rotationCollar v input
  let cap : ℝ := κ * (D * A + 3 * (B / 2) ^ 2)
  refine ⟨cap, mul_nonneg rescaledKineticCoefficient_pos.le (by positivity),
    fun {K r u shell} hK hKM hF hr hru hScale hrL hrM hSmall hStat hDensity hShell ↦ ?_⟩
  let p (x : Ω) := ∏ s, (input s).fullSpectralWeight (x s)
  let Q (x : Ω) := F.nativeGibbsLowerKineticCharge v input M.val K r x
  let R := F.nativeGibbsLowerScreenCollarPopulation v input K
  let S := 378 * A * (Fintype.card C : ℝ) * M.val ^ 2 * K
  have hp (x : Ω) : 0 ≤ p x := Finset.prod_nonneg (fun z _ ↦ (input z).fullSpectralWeight_nonneg _)
  have hS₀ : 0 ≤ S := by unfold S; positivity
  have hShell₀ : 0 ≤ shell := (add_nonneg ENNReal.toReal_nonneg hS₀).trans hShell
  have hR : R ≠ ⊤ := F.nativeGibbsLowerScreenCollarPopulation_ne_top v input K
  have hR₁ : R ≤ ENNReal.ofReal shell := by
    rw [← ENNReal.ofReal_toReal hR]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right hS₀).trans hShell)
  have hR₂ : R + ENNReal.ofReal S ≤ ENNReal.ofReal shell := by
    rw [← ENNReal.ofReal_toReal hR, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hS₀]
    exact ENNReal.ofReal_le_ofReal hShell
  have hScreen' := hScreen hK hF hr hrL hrM hSmall hStat (fun _ ↦ A) (fun _ ↦ hA) hDensity
  have hSBound :
      (∑' x : Ω, ENNReal.ofReal (p x) * F.nativeGibbsLowerScreenCharge v input M.val K r x) ≤
        ENNReal.ofReal (D * r * A * shell) := by
    refine hScreen'.trans ?_
    rw [← Finset.mul_sum]
    change ENNReal.ofReal (D * r) * (ENNReal.ofReal A * R) ≤ _
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ D * r)]
    exact (mul_le_mul_of_nonneg_left hR₁ zero_le).trans_eq (by rw [ENNReal.ofReal_mul (by positivity : 0 ≤ D * r * A)])
  have hRot := F.sum_nativeGibbsLowerRotationCollarPopulation_le v input hK hKM hF hStat hA hDensity
  have hBound := (hKinetic hK hF hr hrL).trans (add_le_add hSBound
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hRot.trans hR₂) zero_le) zero_le))
  have hBScale : (B / (2 * K)) ^ 2 = (B / 2) ^ 2 * u := by
    calc
      _ = (B / 2) ^ 2 / K ^ 2 := by ring
      _ = _ := (div_eq_iff (pow_ne_zero _ hK.ne')).mpr (by rw [mul_assoc, hScale, mul_one])
  rw [hBScale] at hBound
  have hu : 0 < u := hr.trans_le hru
  have hStrong : (∑' x : Ω, ENNReal.ofReal (p x) * Q x) ≤
      ENNReal.ofReal ((D * A + 3 * (B / 2) ^ 2) * u * shell) := by
    refine hBound.trans ?_
    rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (B / 2) ^ 2 * u),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ D * u * A * shell + ((B / 2) ^ 2 * u) * (3 * shell) := by
        apply add_le_add_left
        gcongr
      _ = _ := by ring
  have hQ (x : Ω) : Q x ≠ ⊤ := by
    have hAt (n : ℕ) (U : Lp ℂ 2 (Measure.pi (fun _ : Fin n ↦ inputVolume C L M))) :
        F.nativeLowerKineticChargeAt M.val K r n U ≠ ⊤ := by
      cases n with
      | zero => simp [nativeLowerKineticChargeAt]
      | succ m => rw [F.nativeLowerKineticChargeAt_succ_eq_ofReal hK hF hr hrL]; exact ENNReal.ofReal_ne_top
    exact hAt _ _
  have hSum := F.summable_nativeGibbsLowerKineticCharge v input hK hF hr hrL hrM hSmall hStat (fun _ ↦ A) (fun _ ↦ hA) hDensity
  have hReal : (∑' x : Ω, p x * (Q x).toReal) ≤ (D * A + 3 * (B / 2) ^ 2) * u * shell := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (hp x) ENNReal.toReal_nonneg) hSum]
    refine (tsum_congr (fun x ↦ ?_)).trans_le hStrong
    rw [ENNReal.ofReal_mul (hp x), ENNReal.ofReal_toReal (hQ x)]
  exact (mul_le_mul_of_nonneg_left hReal rescaledKineticCoefficient_pos.le).trans_eq (by unfold cap; ring)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The actual discarded count has the required cubic dilution scale under
the same single physical collar bound. -/
theorem sum_nativeGibbsLowerDiscardMean_scaled_le {K r u shell A : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower M.val K) (hr : 0 < r) (hru : r ≤ u)
    (hSmall : 3 * r ≤ K / 8) (hStat : ∀ c, (input (some c)).translationInvariantSpatialMeans)
    (hA : 0 ≤ A) (hDensity : ∀ c, (input (some c)).meanParticles / M.val ^ 3 ≤ A)
    (hShell : (F.nativeGibbsLowerScreenCollarPopulation v input K).toReal ≤ shell)
    (vOut : C → Interaction) (out : ∀ c, FockSpectralTrial M (vOut c))
    (hCount : ∀ c n, (out c).numberWeight n =
      F.nativeGibbsLowerArmNumberMass v input M.val K r (some (c, true)) n) :
    (∑ c, (out c).meanParticles) ≤ (108 * Real.pi * A) * u ^ 3 * shell := by
  have h := F.ofReal_sum_nativeGibbsLowerDiscardMean_le v input hK hF hr hSmall hStat (fun _ ↦ A) hDensity vOut out hCount
  rw [← Finset.mul_sum] at h
  let R := F.nativeGibbsLowerScreenCollarPopulation v input K
  have hR : R ≠ ⊤ := F.nativeGibbsLowerScreenCollarPopulation_ne_top v input K
  change ENNReal.ofReal (∑ c, (out c).meanParticles) ≤
    ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3) * (ENNReal.ofReal A * R) at h
  rw [← ENNReal.ofReal_toReal hR,
    ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi * (3 * r) ^ 3)] at h
  have hMass : 0 ≤ 4 * Real.pi * (3 * r) ^ 3 * (A * R.toReal) := by positivity
  have hReal := (ENNReal.ofReal_le_ofReal_iff hMass).mp h
  have hu : 0 < u := hr.trans_le hru
  refine hReal.trans ?_
  calc
    _ = (108 * Real.pi * A) * r ^ 3 * R.toReal := by ring
    _ ≤ _ := by gcongr

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
