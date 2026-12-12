import BoseEinstein.ExchangeFillingNativeManyChartLowerBalance
import BoseEinstein.ExchangeFillingNativeManyChartUpperSavings

/-! Original bounded and hard-core interactions of the simultaneous native exchange. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "I" => Fin (m + 1)
local notation "ν" => Measure.pi (fun _ : I ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : I ↦ pointVolume C L M)

private def boundedTorusPairWeight (v : BoundedRepulsion) (S : SideLength) (x y : Torus S) : ℝ≥0∞ :=
  ENNReal.ofReal (v.periodize S (x - y))

private theorem measurable_boundedTorusPairWeight (v : BoundedRepulsion) (S : SideLength) :
    Measurable (Function.uncurry (boundedTorusPairWeight v S)) :=
  ENNReal.measurable_ofReal.comp ((v.measurable_periodize S).comp (measurable_fst.sub measurable_snd))

private theorem boundedTorusPairWeight_near (v : BoundedRepulsion) (S : SideLength) (x y : Torus S)
    (h : boundedTorusPairWeight v S x y ≠ 0) : torusDistance S x y ≤ v.range := by
  by_contra! hFar
  exact h (by simp [boundedTorusPairWeight, boundedRepulsion_periodize_eq_zero_of_range_lt S v x y hFar])

private theorem boundedTorusPairWeight_comm (v : BoundedRepulsion) (S : SideLength) (x y : Torus S) :
    boundedTorusPairWeight v S x y = boundedTorusPairWeight v S y x := by
  unfold boundedTorusPairWeight
  rw [← neg_sub, v.periodize_neg]

/-- The original periodic bounded interaction decreases in the full
simultaneous lower exchange, across the physical and every auxiliary arm. -/
theorem lintegral_canonicalLower_joint_boundedPair_le {H K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalLower H K) (v : BoundedRepulsion) (hd : v.range ≤ K / 2) (hdr : v.range ≤ 2 * r)
    {a b : I} (hab : a ≠ b) (order : List I) (hOrder : order.Nodup) (ha : a ∈ order) (hb : b ∈ order)
    (U : (I → InputPoint) → ℂ) (hU : Measurable U) (n : ℕ)
    (hNum : ∀ x, localExchangePhysicalCount (inputPhysicalTag ∘ x) ≠ n → U x = 0) :
    let V := routingValue (F.lowerScreenAngle H K r) U
    (∫⁻ z, ENNReal.ofReal (‖F.rotate order V z‖ ^ 2) *
      livePairWeight (boundedTorusPairWeight v L) (boundedTorusPairWeight v M) (z a) (z b) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) *
        inputLivePairWeight (boundedTorusPairWeight v L) (boundedTorusPairWeight v M) (x a) (x b) ∂ν := by
  dsimp only
  have hNear : v.range < K := by linarith
  refine F.lintegral_canonicalLower_joint_livePair_le hK hr hF hd hdr hab order hOrder ha hb U hU n hNum _ _
    (measurable_boundedTorusPairWeight v L) (measurable_boundedTorusPairWeight v M)
    (boundedTorusPairWeight_comm v L) (boundedTorusPairWeight_comm v M)
    (boundedTorusPairWeight_near v L) (boundedTorusPairWeight_near v M) ?_ ?_
  · intro c x y hx hy
    have hL : H ≤ L.val := hF.1 c ▸ F.physicalFits c
    have hM : H ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
    exact congrArg ENNReal.ofReal (localExchangeTransport_periodize_eq L M _ _ v hL hM hNear hx
      (localExchangeInset_subset hK hy))
  · intro c x y hx hy
    have hL : H ≤ L.val := hF.1 c ▸ F.physicalFits c
    have hM : H ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
    exact congrArg ENNReal.ofReal (localExchangeTransport_periodize_eq M L _ _ v hM hL hNear hx
      (localExchangeInset_subset hK hy))

/-- Original bounded physical interaction savings of all simultaneous upper plateaus. -/
theorem lintegral_canonicalUpper_joint_boundedPair_add_plateaus_le {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hRange : 3 * r ≤ K / 4) (v : BoundedRepulsion) (hdr : v.range ≤ 2 * r)
    {a b : I} (hab : a ≠ b) (order : List I) (hOrder : order.Nodup) (ha : a ∈ order) (hb : b ∈ order)
    (U : (I → InputPoint) → ℂ) (hU : Measurable U) (P : C → Set (Torus L))
    (hPlateau : ∀ c x, x ∈ P c → localExchangeLift L (F.physicalOrigin c) x ∈ localExchangeInset (5 * K) (3 * K / 2)) :
    let V := routingValue (F.upperScreenAngle K r) U
    let w := boundedTorusPairWeight v L
    (∫⁻ x, ENNReal.ofReal (‖F.rotate order V x‖ ^ 2) * physicalPairWeight w (x a) (x b) ∂μ) +
      (∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * inputPhysicalPairWeight (plateauPairWeight P w) (x a) (x b) ∂ν) ≤
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * inputPhysicalPairWeight w (x a) (x b) ∂ν :=
  F.lintegral_canonicalUpper_joint_pair_add_plateaus_le hK hr hF hRange hdr hab order hOrder ha hb U hU _
    (measurable_boundedTorusPairWeight v L) (boundedTorusPairWeight_near v L) P hPlateau

/-- The failure of a hard-core pair test at its exact original radius. -/
def hardCoreTorusPairWeight (d : ℝ) (S : SideLength) (x y : Torus S) : ℝ≥0∞ :=
  if torusDistance S x y ≤ d then 1 else 0

private theorem measurable_hardCoreTorusPairWeight (d : ℝ) (S : SideLength) :
    Measurable (Function.uncurry (hardCoreTorusPairWeight d S)) :=
  Measurable.ite (measurableSet_le (continuous_torusDistance S).measurable measurable_const)
    measurable_const measurable_const

private theorem hardCoreTorusPairWeight_near (d : ℝ) (S : SideLength) (x y : Torus S)
    (h : hardCoreTorusPairWeight d S x y ≠ 0) : torusDistance S x y ≤ d := by
  by_contra hFar
  exact h (by simp [hardCoreTorusPairWeight, hFar])

private theorem hardCoreTorusPairWeight_comm (d : ℝ) (S : SideLength) (x y : Torus S) :
    hardCoreTorusPairWeight d S x y = hardCoreTorusPairWeight d S y x := by
  unfold hardCoreTorusPairWeight
  rw [torusDistance_comm]

set_option maxHeartbeats 1600000 in
/-- Every physical and retained auxiliary arm of the simultaneous lower
wave keeps its original hard-core support, including the equality boundary. -/
theorem canonicalLower_joint_hardCore_ae {H K d r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalLower H K) (hd : d ≤ K / 2) (hdr : d ≤ 2 * r)
    (order : List I) (hOrder : order.Nodup) (hAll : ∀ a, a ∈ order)
    (U : (I → InputPoint) → ℂ) (hU : Measurable U) (n : ℕ)
    (hNum : ∀ x, localExchangePhysicalCount (inputPhysicalTag ∘ x) ≠ n → U x = 0)
    (hCore : ∀ᵐ x ∂ν, ∀ a b, a ≠ b →
      inputLivePairWeight (hardCoreTorusPairWeight d L) (hardCoreTorusPairWeight d M) (x a) (x b) ≠ 0 → U x = 0) :
    let V := routingValue (F.lowerScreenAngle H K r) U
    ∀ᵐ z ∂μ, ∀ a b, a ≠ b → livePairWeight (hardCoreTorusPairWeight d L) (hardCoreTorusPairWeight d M) (z a) (z b) ≠ 0 →
      F.rotate order V z = 0 := by
  intro V
  have hV : Measurable V := measurable_routingValue (F.lowerScreenAngle H K r)
    (F.measurable_lowerScreenAngle H K r) U hU
  have hR := (F.measurable_lintegral_norm_sq_rotate order V hV).1
  let wL := hardCoreTorusPairWeight d L
  let wM := hardCoreTorusPairWeight d M
  have hwL := measurable_hardCoreTorusPairWeight d L
  have hwM := measurable_hardCoreTorusPairWeight d M
  have hK' : d < K := by linarith
  have hTransferL (c : C) (x y : Torus L) (hx : localExchangeLift L (F.physicalOrigin c) x ∈ localExchangeInset H K)
      (hy : localExchangeLift L (F.physicalOrigin c) y ∈ localExchangeInset H K) :
      wM (localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c) x)
        (localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c) y) = wL x y := by
    have hL : H ≤ L.val := hF.1 c ▸ F.physicalFits c
    have hM : H ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
    unfold wL wM hardCoreTorusPairWeight
    rw [if_congr (localExchangeTransport_torusDistance_le_iff L M _ _ hL hM hK' hx (localExchangeInset_subset hK hy)) rfl rfl]
  have hTransferM (c : C) (x y : Torus M) (hx : localExchangeLift M (F.auxiliaryOrigin c) x ∈ localExchangeInset H K)
      (hy : localExchangeLift M (F.auxiliaryOrigin c) y ∈ localExchangeInset H K) :
      wL (localExchangeTransport M L (F.auxiliaryOrigin c) (F.physicalOrigin c) x)
        (localExchangeTransport M L (F.auxiliaryOrigin c) (F.physicalOrigin c) y) = wM x y := by
    have hL : H ≤ L.val := hF.1 c ▸ F.physicalFits c
    have hM : H ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
    unfold wL wM hardCoreTorusPairWeight
    rw [if_congr (localExchangeTransport_torusDistance_le_iff M L _ _ hM hL hK' hx (localExchangeInset_subset hK hy)) rfl rfl]
  refine ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ ?_
  by_cases hab : a = b
  · exact ae_of_all _ fun _ h ↦ (h hab).elim
  have hLe := F.lintegral_canonicalLower_joint_livePair_le hK hr hF hd hdr hab order hOrder (hAll a) (hAll b)
    U hU n hNum wL wM hwL hwM (hardCoreTorusPairWeight_comm d L) (hardCoreTorusPairWeight_comm d M)
    (hardCoreTorusPairWeight_near d L) (hardCoreTorusPairWeight_near d M) hTransferL hTransferM
  have hIn : (∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * inputLivePairWeight wL wM (x a) (x b) ∂ν) = 0 := by
    trans (∫⁻ _ : I → InputPoint, (0 : ℝ≥0∞) ∂ν)
    swap
    · exact lintegral_zero
    apply lintegral_congr_ae
    filter_upwards [hCore] with x hx
    by_cases h : inputLivePairWeight wL wM (x a) (x b) = 0
    · rw [h, mul_zero]
    · simp [hx a b hab h]
  have hOut : (∫⁻ z, ENNReal.ofReal (‖F.rotate order V z‖ ^ 2) * livePairWeight wL wM (z a) (z b) ∂μ) = 0 :=
    le_antisymm (hLe.trans_eq hIn) bot_le
  have hEval : Measurable (fun z : I → Point ↦ (z a, z b)) := (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have hG : Measurable (fun z ↦ ENNReal.ofReal (‖F.rotate order V z‖ ^ 2) * livePairWeight wL wM (z a) (z b)) :=
    (ENNReal.measurable_ofReal.comp (hR.norm.pow_const 2)).mul ((measurable_livePairWeight _ _ hwL hwM).comp hEval)
  filter_upwards [(lintegral_eq_zero_iff' hG.aemeasurable).mp hOut] with z hz _ hBad
  have hN := ENNReal.ofReal_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hBad)
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (F.rotate order V z)])

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
