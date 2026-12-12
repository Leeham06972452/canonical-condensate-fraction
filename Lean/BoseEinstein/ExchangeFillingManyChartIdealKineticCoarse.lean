import BoseEinstein.ExchangeFillingManyChartParameterizedGibbsScreen
import BoseEinstein.ExchangeFillingManyChartParameterizedGibbsAngular
import BoseEinstein.ExchangeFillingManyChartIdealUpperCostReadout
import BoseEinstein.ExchangeFillingManyChartIdealAuxiliaryCap

/-! Uniform scalar kinetic allowance for the actual coarse upper exchange. -/
namespace BoseEinstein

open MeasureTheory Set ExchangeFillingNativeChartFamily
open scoped Classical ENNReal BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The true weighted kinetic cost of the simultaneous upper exchange is
uniformly of order the scattering length times the actual local population. -/
theorem exists_manyChartIdealUpperPureCost_le_coarse {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
      {b : Box} {M : SideLength} {v : Interaction} (F : ExchangeFillingNativeChartFamily C b.side M)
      (s : SectorSpectralTrial b v) {K r : ℝ} (_hK : 0 < K) (_hr : 0 < r) (_hF : F.IsCanonicalUpper K)
      (_hrL : 6 * r < b.side.val) (_hrM : 6 * r < M.val) (_hSmall : 3 * r ≤ K / 16)
      (_hM : M.val = 24 * K) (w : BoundedRepulsion) (hb : 0 < b.particles)
      {β u : ℝ} (_hβ : 0 < β) (_hu : 0 < u) (_huK : u * K ^ 3 = K) (_hrScale : r ≤ R * u)
      (_hCap : massiveIdealBoxDensity M β u ≤ B)
      {A : Set (Torus b.side)} (_hA : MeasurableSet A) (_hSub : F.physicalChartUnion ⊆ A),
      (∑' j : ManyChartIdealInputLabel s C, manyChartIdealInputWeight s M β u j * manyChartIdealUpperPureCost F K r s w hb j) ≤
        D * u * ((Fintype.card C : ℝ) * K ^ 3 + ∫ X, (localNumber A X : ℝ) ∂s.exchangePositionMeasure) := by
  obtain ⟨G, hG, hGrad⟩ := exists_uniform_upperFullGradient_le_upperScreenCollision
  obtain ⟨J, hJ, hRot⟩ := exists_uniform_angularWeight_canonical_le_collarIndicator
  let Bs := B + 250 * B ^ 2
  let Ba := 1 + 24 ^ 3 * B
  let Cs := 108 * Real.pi * G * R * Bs
  let Ca := 3 * J ^ 2 * Ba
  let D := rescaledKineticCoefficient * (Cs + Ca)
  have hBs : 0 ≤ Bs := by dsimp only [Bs]; positivity
  have hBa : 0 ≤ Ba := by dsimp only [Ba]; positivity
  have hCs : 0 ≤ Cs := by dsimp only [Cs]; positivity
  have hCa : 0 ≤ Ca := by dsimp only [Ca]; positivity
  have hD : 0 ≤ D := mul_nonneg rescaledKineticCoefficient_pos.le (add_nonneg hCs hCa)
  refine ⟨D, hD, ?_⟩
  intro C _ _ _ _ b M v F s K r hK hr hF hrL hrM hSmall hM w hb β u hβ hu huK hrScale hCap A hA hSub
  let ρ := massiveIdealBoxDensity M β u
  let n := ∫ X, (localNumber A X : ℝ) ∂s.exchangePositionMeasure
  let X := (Fintype.card C : ℝ) * K ^ 3 + n
  let P := manyChartIdealInputWeight (C := C) s M β u
  let Z := (∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ))
  have hn : 0 ≤ n := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hρ : 0 ≤ ρ := massiveIdealBoxDensity_nonneg_auxiliary M hβ hu
  have hScreen : (∑' j, ENNReal.ofReal (P j) * manyChartIdealUpperScreenCharge s F K r w hb j) ≤
      ENNReal.ofReal (Cs * u * X) := by
    have hRaw := tsum_manyChartIdealUpperScreenCharge_le_of_pointwise s G hG.le
      (fun F c {K r} hK hL hM hr hrL hrM hSmall z ↦ hGrad F c hK hL hM hr hrL hrM hSmall z)
      F w hb hβ hu hK hF hr hrL hrM hSmall
    have hBudget := F.sum_upperScreenMeanBudget_le s hK hF hρ hCap hA hSub
    have hRadius : 108 * Real.pi * G * r ≤ 108 * Real.pi * G * (R * u) :=
      mul_le_mul_of_nonneg_left hrScale (by positivity)
    refine hRaw.trans ((mul_le_mul (ENNReal.ofReal_le_ofReal hRadius) hBudget zero_le zero_le).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 108 * Real.pi * G * (R * u))]
    congr 1
    unfold Cs
    ring
  have hActive :
      (∫⁻ z, localExchangePositionCount F.physicalChartUnion z ∂manyChartPhysicalPositionLaw s) +
        ENNReal.ofReal ((Fintype.card C : ℝ) * Z) ≤ ENNReal.ofReal (Ba * X) := by
    have hPop : (∫⁻ z, localExchangePositionCount F.physicalChartUnion z ∂manyChartPhysicalPositionLaw s) ≤ ENNReal.ofReal n := by
      rw [← lintegral_manyChartPhysicalPositionLaw_count_eq s hA]
      apply lintegral_mono
      intro z
      unfold localExchangePositionCount
      exact Finset.sum_le_sum (fun _ _ ↦ indicator_le_indicator_of_subset hSub (fun _ ↦ zero_le) _)
    have hZ : Z ≤ B * (24 * K) ^ 3 :=
      (tsum_idealExchangeInputNumber_le_densityVolume M hβ hu).trans
        ((mul_le_mul_of_nonneg_right hCap (pow_nonneg M.property.le 3)).trans_eq (by rw [hM]))
    have hZ' : ENNReal.ofReal ((Fintype.card C : ℝ) * Z) ≤
        ENNReal.ofReal ((Fintype.card C : ℝ) * B * (24 * K) ^ 3) :=
      ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
    refine (add_le_add hPop hZ').trans ?_
    rw [← ENNReal.ofReal_add hn (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hExtra : 0 ≤ (Fintype.card C : ℝ) * K ^ 3 + 24 ^ 3 * B * n := by positivity
    dsimp only [Ba, X]
    nlinarith only [hExtra]
  have hK₂ : u * K ^ 2 = 1 := by
    apply mul_right_cancel₀ hK.ne'
    nlinarith only [huK]
  have hJscale : (J / K) ^ 2 = J ^ 2 * u := by
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 2 hK.ne')).mpr
    rw [mul_assoc, hK₂, mul_one]
  have hCharge := F.tsum_manyChartIdealUpperKineticCharge_le_screen_add_active_of_angularWeight s J
    (fun c i {α γ} hαγ hφ x ↦ hRot F c i hαγ hφ x) w hb hβ hu hK hF hr hrL hrM
  rw [hJscale] at hCharge
  have hAngle : ENNReal.ofReal (J ^ 2 * u) * (3 * ENNReal.ofReal (Ba * X)) = ENNReal.ofReal (Ca * u * X) := by
    have h3 : ENNReal.ofReal (3 : ℝ) = (3 : ℝ≥0∞) := by norm_num
    rw [← h3, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ J ^ 2 * u)]
    congr 1
    unfold Ca
    ring
  have hTotal : (∑' j, ENNReal.ofReal (P j) * manyChartIdealUpperKineticCharge s F K r w hb j) ≤
      ENNReal.ofReal ((Cs + Ca) * u * X) := by
    have hh := hCharge.trans (add_le_add hScreen (by
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hActive zero_le) zero_le).trans_eq hAngle))
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ Cs * u * X) (by positivity : 0 ≤ Ca * u * X)] at hh
    exact hh.trans_eq (congrArg ENNReal.ofReal (by ring))
  have hp := (F.ofReal_tsum_manyChartIdealUpperPureCost_eq s hK hr hF hrL hrM hSmall w hb hβ hu).2
  have hh := hp.le.trans (mul_le_mul_of_nonneg_left hTotal zero_le)
  rw [← ENNReal.ofReal_mul rescaledKineticCoefficient_pos.le] at hh
  have hScalar : ∑' j, P j * manyChartIdealUpperPureCost F K r s w hb j ≤
      rescaledKineticCoefficient * ((Cs + Ca) * u * X) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg rescaledKineticCoefficient_pos.le (by positivity))).mp hh
  exact hScalar.trans_eq (by unfold D; ring)

end
end BoseEinstein


