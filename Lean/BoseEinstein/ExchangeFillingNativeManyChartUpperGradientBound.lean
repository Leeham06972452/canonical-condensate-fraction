import BoseEinstein.ExchangeFillingNativeManyChartGradientLaw
import BoseEinstein.ExchangeFillingNativeManyChartScreenMeasurable
import BoseEinstein.ExchangeFillingCanonicalUpperIdealFock

/-! A quantitative collision majorant for the actual simultaneous upper screen. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

open private isClosed_exchangeFillingNativeUpperScreenRegion exchangeFillingNativeCrossTorus_activeUpperRegion
  from BoseEinstein.ExchangeFillingNativeScreenGradient
open private localExchangeCrossCollision_ne_top from BoseEinstein.ExchangeFillingScreeningCountsWave
open private localExchangeAuxCollision_ne_top from BoseEinstein.ExchangeFillingNativeAuxGradient

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "PX" => CoherentPositionConfiguration (Torus L)
local notation "AY" => CoherentPositionConfiguration (Torus M)
local notation:max "ζ" K:arg => (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4))

omit [Fintype C] [DecidableEq C] in
/-- The original mixed and same-auxiliary near-pair counts in one upper chart. -/
def upperScreenCollision (K r : ℝ) (c : C) (z : PX × AY) : ℝ≥0∞ :=
  localExchangeCrossCollision
    (localExchangeCollisionRegion M (exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) K)
      (localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c)) (3 * r)) z +
    localExchangeAuxCollision
      (localExchangeCollisionRegion M (exchangeFillingNativeUpperScreenRegion (F.auxiliaryOrigin c) K) id (3 * r)) z.2

omit [Fintype C] [DecidableEq C] in
theorem measurable_upperScreenCollision {K r : ℝ} (hK : 0 < K) (c : C)
    (hL : 5 * K ≤ L.val) (hM : 5 * K ≤ M.val) : Measurable (F.upperScreenCollision K r c) := by
  exact (measurable_localExchangeCrossCollision (measurableSet_localExchangeCollisionRegion M
    (isClosed_exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) hL hK).measurableSet
    (measurable_localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c)) _)).add
    ((measurable_localExchangeAuxCollision (measurableSet_localExchangeCollisionRegion M
      (isClosed_exchangeFillingNativeUpperScreenRegion (F.auxiliaryOrigin c) hM hK).measurableSet measurable_id _)).comp
      measurable_snd)

omit [Fintype C] [DecidableEq C] in
set_option maxHeartbeats 1000000 in
theorem exists_upperFullGradient_le_upperScreenCollision :
    ∃ D > (0 : ℝ), ∀ L M : SideLength, ∀ (F : ExchangeFillingNativeChartFamily C L M)
      (c : C) {K r : ℝ}, 0 < K → 5 * K ≤ L.val → 5 * K ≤ M.val → 0 < r →
      6 * r < L.val → 6 * r < M.val → 3 * r ≤ K / 16 →
      ∀ z : CoherentPositionConfiguration (Torus L) × CoherentPositionConfiguration (Torus M),
      ENNReal.ofReal (exchangeFillingNativeFullScreenGradient (F.physicalOrigin c) (F.auxiliaryOrigin c)
        r (ζ K) z.1 z.2) ≤ ENNReal.ofReal (D / r ^ 2) * F.upperScreenCollision K r c z := by
  obtain ⟨A, hA, hAgrad⟩ := exists_canonicalExchangeInsetCutoff_fderiv_bound
  obtain ⟨B, hB, hBgrad⟩ := exists_exchangeFillingNativeFullScreenGradient_le
  let D := Real.pi ^ 2 * (6 * (A + B) ^ 2)
  refine ⟨D, by positivity, fun L M F c {K r} hK hL hM hr hrL hrM hSmall z ↦ ?_⟩
  let o := F.physicalOrigin c
  let p := F.auxiliaryOrigin c
  let W := exchangeFillingNativeUpperScreenRegion o K
  let V := exchangeFillingNativeUpperScreenRegion p K
  have hW := isClosed_exchangeFillingNativeUpperScreenRegion o hL hK
  have hV := isClosed_exchangeFillingNativeUpperScreenRegion p hM hK
  have hInt (x : Torus L) (hx : x ∈ W) (j : Fin 3) : localExchangeLift L o x j ∈ Ioo 0 (5 * K) := by
    obtain ⟨hLo, hHi⟩ := (show localExchangeLift L o x ∈ localExchangeInset (5 * K) (K / 16) from hx) j (mem_univ j)
    exact ⟨by linarith, by linarith⟩
  have hInactive (x : Torus L) (y : Torus M) (hx : x ∉ W) :
      exchangeFillingCrossTorusPairTest L M o p r (ζ K) x y = 0 := by
    by_contra h
    exact hx (exchangeFillingNativeCrossTorus_activeUpperRegion o p hL hK hr hSmall h)
  have hab : K / 8 < K / 4 := by linarith
  have hSupp : Function.support (ζ K) ⊆ localExchangeInset (5 * K) (K / 8) :=
    support_canonicalExchangeInsetCutoff_subset hab
  have hZone (y : Torus M) (hy : y ∉ V) : localExchangeAngle M p (ζ K) y = 0 := by
    by_contra h
    have hZ := hSupp h
    apply hy
    intro j _
    obtain ⟨hLo, hHi⟩ := hZ j (mem_univ j)
    exact ⟨by linarith, by linarith⟩
  have hG (z : Fin 3 → ℝ) : ‖fderiv ℝ (ζ K) z‖ ≤ A / r :=
    (hAgrad (5 * K) (K / 8) (K / 4) hab z).trans (div_le_div_of_nonneg_left hA.le hr (by linarith))
  have h := hBgrad L M o p hL hM hr hrL hrM (by linarith : 3 * r < K / 8) hA.le
    (contDiff_canonicalExchangeInsetCutoff _ _ _) hSupp (canonicalExchangeInsetCutoff_mem_Icc _ _ _)
    hG W V hW hV hInt hInactive hZone z.1 z.2
  have hScale : Real.pi ^ 2 * (6 * ((A + B) / r) ^ 2) = D / r ^ 2 := by unfold D; ring
  rw [hScale] at h
  have hFinite : F.upperScreenCollision K r c z ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨localExchangeCrossCollision_ne_top _ z, localExchangeAuxCollision_ne_top z.2⟩
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  change ENNReal.ofReal (D / r ^ 2 * (F.upperScreenCollision K r c z).toReal) = _
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hFinite]

variable [MeasurableSpace C] [MeasurableSingletonClass C]
variable (k : Option C → ℕ) {m : ℕ}
local notation "Labels" => Σ s, Fin (k s)
local notation "B" => inputSpeciesBox L M k
local notation "X" => ExchangeFillingManyChartInputPoint C L M
local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)
local notation "Q" => Fin (m + 1) × Fin 3

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The actual simultaneous screen charge of a normalized native bosonic product
is bounded by the sum of its physical-auxiliary pair-law collision costs. -/
theorem lintegral_upperScreenGradient_le_collisions_of_pointwise (D : ℝ) {K r : ℝ}
    (hPoint : ∀ (c : C) (z : PX × AY), ENNReal.ofReal (exchangeFillingNativeFullScreenGradient
      (F.physicalOrigin c) (F.auxiliaryOrigin c) r (ζ K) z.1 z.2) ≤
      ENNReal.ofReal (D / r ^ 2) * F.upperScreenCollision K r c z)
    (E : Labels ≃ Fin (m + 1)) (u : ∀ s, Jet (B s)) (hu : ∀ s, IsBosonic (B s) (u s).1)
    (hNorm : ∀ s, ‖(u s).1‖ = 1) (hK : 0 < K) (hF : F.IsCanonicalUpper K) (hr : 0 < r)
    (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) :
      (∫⁻ x, ENNReal.ofReal (manyChartScreenGradient (F.upperScreenAngle K r) x) *
        ENNReal.ofReal (‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2) ∂ν) ≤
      ∑ c, ENNReal.ofReal (D / r ^ 2) * ∫⁻ xy : Configuration (B none) × Configuration (B (some c)),
        F.upperScreenCollision K r c (⟨k none, xy.1⟩, ⟨k (some c), xy.2⟩)
        ∂((inputJetPositionLaw L M k none (u none)).prod (inputJetPositionLaw L M k (some c) (u (some c)))) := by
  obtain ⟨A, hA, hWeight⟩ := F.exists_kineticWeight_upperScreenAngle_bound (m := m) hK hF hr hrL hrM
  let H (c : C) (xy : Configuration (B none) × Configuration (B (some c))) : ℝ≥0∞ :=
    F.upperScreenCollision K r c (⟨k none, xy.1⟩, ⟨k (some c), xy.2⟩)
  have hL (c : C) : 5 * K ≤ L.val := hF.1 c ▸ F.physicalFits c
  have hM (c : C) : 5 * K ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
  have hH (c : C) : Measurable (H c) := (F.measurable_upperScreenCollision hK c (hL c) (hM c)).comp
    (((measurable_coherentPosition_mk (k none)).comp measurable_fst).prodMk
      ((measurable_coherentPosition_mk (k (some c))).comp measurable_snd))
  have hBound (x : Fin (m + 1) → X) : manyChartScreenGradient (F.upperScreenAngle K r) x ≤ ∑ q, A q := by
    apply Finset.sum_le_sum
    intro q _
    apply (ENNReal.ofReal_le_ofReal_iff (hA q)).mp
    change screeningWeight (F.upperScreenAngle K r) q.1 q.2 x ≤ _
    exact le_trans (le_self_add (b := ∑ c, F.inputAngularWeight c q.2 (x q.1) *
      ENNReal.ofReal (Real.cos (F.upperScreenAngle K r q.1 x) ^ 2))) (hWeight q x)
  have hθ := F.upperScreenAngle_eq_manyChartScreenAngle (N := m + 1) K r
  calc
    _ ≤ ∑ c, ∫⁻ xy, ENNReal.ofReal (D / r ^ 2) * H c xy
        ∂((inputJetPositionLaw L M k none (u none)).prod (inputJetPositionLaw L M k (some c) (u (some c)))) := by
      rw [hθ]
      refine F.lintegral_manyChartScreenGradient_le_chartMajorants L M k E u hu hNorm _ r true
        (fun a ↦ by rw [← hθ]; exact F.measurable_upperScreenAngle K r a)
        (fun a i j ↦ by rw [← hθ]; exact F.inputDirectionallyDifferentiable_upperScreenAngle hK hF hr hrL hrM i a j)
        (∑ q, A q) (by rw [← hθ]; exact hBound) (fun c xy ↦ ENNReal.ofReal (D / r ^ 2) * H c xy)
        (fun c ↦ measurable_const.mul (hH c)) ?_
      intro c z
      exact hPoint c (⟨k none, z none⟩, ⟨k (some c), z (some c)⟩)
    _ = _ := Finset.sum_congr rfl (fun c _ ↦ lintegral_const_mul _ (hH c))

set_option backward.isDefEq.respectTransparency false in
theorem exists_lintegral_upperScreenGradient_le_collisions :
    ∃ D > (0 : ℝ), ∀ (E : Labels ≃ Fin (m + 1)) (u : ∀ s, Jet (B s)),
      (∀ s, IsBosonic (B s) (u s).1) → (∀ s, ‖(u s).1‖ = 1) →
      ∀ {K r : ℝ}, 0 < K → F.IsCanonicalUpper K → 0 < r → 6 * r < L.val → 6 * r < M.val → 3 * r ≤ K / 16 →
      (∫⁻ x, ENNReal.ofReal (manyChartScreenGradient (F.upperScreenAngle K r) x) *
        ENNReal.ofReal (‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2) ∂ν) ≤
      ∑ c, ENNReal.ofReal (D / r ^ 2) * ∫⁻ xy : Configuration (B none) × Configuration (B (some c)),
        F.upperScreenCollision K r c (⟨k none, xy.1⟩, ⟨k (some c), xy.2⟩)
        ∂((inputJetPositionLaw L M k none (u none)).prod (inputJetPositionLaw L M k (some c) (u (some c)))) := by
  obtain ⟨D, hD, hPoint⟩ := exists_upperFullGradient_le_upperScreenCollision (C := C)
  refine ⟨D, hD, fun E u hu hNorm {K r} hK hF hr hrL hrM hSmall ↦ ?_⟩
  exact F.lintegral_upperScreenGradient_le_collisions_of_pointwise k D (fun c ↦ hPoint L M F c hK
    (hF.1 c ▸ F.physicalFits c) (hF.1 c ▸ F.auxiliaryFits c) hr hrL hrM hSmall) E u hu hNorm hK hF hr hrL hrM

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
