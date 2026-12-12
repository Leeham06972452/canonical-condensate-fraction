import BoseEinstein.ExchangeFillingNativeManyChartGradientLaw
import BoseEinstein.ExchangeFillingNativeManyChartLowerMeasurable

/-! The physical-only proximity-gradient bounds for simultaneous lower exchange. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section

open private localExchangeCrossCollision_ne_top lintegral_localExchangeCrossCollision_torus_le
  from BoseEinstein.ExchangeFillingScreeningCountsWave

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
local notation "PX" => CoherentPositionConfiguration (Torus L)
local notation "AY" => CoherentPositionConfiguration (Torus M)

omit [Fintype C] [DecidableEq C] in
/-- Lower screening charges only true mixed pairs in its original collar. -/
def lowerScreenCollision (H K r : ℝ) (c : C) (xy : PX × AY) : ℝ≥0∞ :=
  localExchangeCrossCollision
    (localExchangeCollisionRegion M (exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) H K)
      (localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c)) (3 * r)) xy

omit [Fintype C] [DecidableEq C] in
theorem measurable_lowerScreenCollision (H K r : ℝ) (c : C) : Measurable (F.lowerScreenCollision H K r c) :=
  measurable_localExchangeCrossCollision (measurableSet_localExchangeCollisionRegion M
    (measurableSet_exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) H K)
    (measurable_localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c)) _)

omit [Fintype C] [DecidableEq C] in
set_option maxHeartbeats 1050000 in
theorem exists_lowerCrossGradient_le_lowerScreenCollision :
    ∃ D > (0 : ℝ), ∀ L M : SideLength, ∀ (F : ExchangeFillingNativeChartFamily C L M)
      (c : C) {H K r : ℝ}, H ≤ L.val → H ≤ M.val → 0 < K → 0 < r →
        6 * r < L.val → 6 * r < M.val → 3 * r ≤ K / 8 →
      ∀ z : CoherentPositionConfiguration (Torus L) × CoherentPositionConfiguration (Torus M),
      ENNReal.ofReal (exchangeFillingNativeCrossScreenGradient (F.physicalOrigin c) (F.auxiliaryOrigin c)
        r (canonicalExchangeLowerScreen H K) z.1 z.2) ≤ ENNReal.ofReal (D / r ^ 2) * F.lowerScreenCollision H K r c z := by
  obtain ⟨A, hA, hAgrad⟩ := exists_canonicalExchangeLowerScreen_fderiv_bound
  obtain ⟨B, hB, hBgrad⟩ := exists_exchangeFillingNativeCrossScreenGradient_le
  let D := Real.pi ^ 2 * (6 * (A + B) ^ 2)
  refine ⟨D, by positivity, fun L M F c {H K r} hL hM hK hr hrL hrM hSmall z ↦ ?_⟩
  let o := F.physicalOrigin c
  let p := F.auxiliaryOrigin c
  let W := exchangeFillingNativeLowerScreenRegion o H K
  let R := localExchangeCollisionRegion M W (localExchangeTransport L M o p) (3 * r)
  have hClosed := isClosed_exchangeFillingNativeLowerScreenRegion o hL hK
  have hInt (x : Torus L) (hx : x ∈ W) (j : Fin 3) : localExchangeLift L o x j ∈ Ioo 0 H := by
    have hZ : localExchangeLift L o x ∈ canonicalExchangeCollar H (K / 8) (6 * K) := hx
    obtain ⟨hLo, hHi⟩ := hZ.1 j (mem_univ j)
    exact ⟨by linarith, by linarith⟩
  have hInactive (x : Torus L) (y : Torus M) (hx : x ∉ W) :
      exchangeFillingCrossTorusPairTest L M o p r (canonicalExchangeLowerScreen H K) x y = 0 := by
    by_contra h
    exact hx (exchangeFillingNativeCrossTorus_activeLowerCollar L M o p hL hM hK hr hSmall h).1
  have hG (x : Fin 3 → ℝ) : ‖fderiv ℝ (canonicalExchangeLowerScreen H K) x‖ ≤ A / r :=
    (hAgrad H hK x).trans (div_le_div_of_nonneg_left hA.le hr (by linarith))
  have h := hBgrad L M o p hL hM hr hrL hrM (by linarith : 3 * r < K / 4) hA.le
      (contDiff_canonicalExchangeLowerScreen H K) (fun _ hz ↦ (support_canonicalExchangeLowerScreen_subset hK hz).1)
      (canonicalExchangeLowerScreen_mem_Icc H K) hG W hClosed hInt hInactive z.1 z.2
  have hScale : Real.pi ^ 2 * (6 * ((A + B) / r) ^ 2) = D / r ^ 2 := by unfold D; ring
  rw [hScale] at h
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  change ENNReal.ofReal (D / r ^ 2 * (localExchangeCrossCollision R z).toReal) =
    ENNReal.ofReal (D / r ^ 2) * localExchangeCrossCollision R z
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (localExchangeCrossCollision_ne_top R z)]

omit [Fintype C] [DecidableEq C] in
/-- Each original lower pair collision mean has a cubic radius factor against
an auxiliary law with a bounded stationary first intensity. -/
theorem lintegral_lowerScreenCollision_le_stationary (P : Measure PX) [SFinite P] (c : C)
    {v : Interaction} (s : FockSpectralTrial M v) (hStats : s.translationInvariantSpatialMeans)
    {H K r A : ℝ} (hr : 0 < r) (hA : s.meanParticles / M.val ^ 3 ≤ A) :
    (∫⁻ z, F.lowerScreenCollision H K r c z ∂(P.prod s.exchangePositionMeasure)) ≤
      (ENNReal.ofReal A * ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3)) *
        ∫⁻ x, localExchangePositionCount (exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) H K) x ∂P := by
  apply lintegral_localExchangeCrossCollision_torus_le M P s.exchangePositionMeasure
    (measurableSet_exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) H K)
    (measurable_localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c)) hr
  intro Q hQ
  rw [s.lintegral_exchangePositionCount_eq hStats hQ]
  gcongr

variable [MeasurableSpace C] [MeasurableSingletonClass C]
variable (k : Option C → ℕ) {m : ℕ}
local notation "Labels" => Σ s, Fin (k s)
local notation "B" => inputSpeciesBox L M k
local notation "X" => ExchangeFillingManyChartInputPoint C L M
local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)
local notation "Q" => Fin (m + 1) × Fin 3

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The pure lower kinetic screening increment on an actual normalized bosonic
product is controlled by the genuine collision means of its physical and auxiliary factors. -/
theorem lintegral_lowerScreenGradient_le_collisions_of_pointwise (D : ℝ) {H K r : ℝ}
    (hPoint : ∀ (c : C) (z : PX × AY), ENNReal.ofReal (exchangeFillingNativeCrossScreenGradient
      (F.physicalOrigin c) (F.auxiliaryOrigin c) r (canonicalExchangeLowerScreen H K) z.1 z.2) ≤
      ENNReal.ofReal (D / r ^ 2) * F.lowerScreenCollision H K r c z)
    (E : Labels ≃ Fin (m + 1)) (u : ∀ s, Jet (B s)) (hu : ∀ s, IsBosonic (B s) (u s).1)
    (hNorm : ∀ s, ‖(u s).1‖ = 1) (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r)
    (hrL : 6 * r < L.val) :
    (∫⁻ x, ENNReal.ofReal (manyChartScreenGradient (F.lowerScreenAngle H K r) x) *
      ENNReal.ofReal (‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2) ∂ν) ≤
    ∑ c, ENNReal.ofReal (D / r ^ 2) * ∫⁻ xy : Configuration (B none) × Configuration (B (some c)),
      F.lowerScreenCollision H K r c (⟨k none, xy.1⟩, ⟨k (some c), xy.2⟩)
      ∂((inputJetPositionLaw L M k none (u none)).prod (inputJetPositionLaw L M k (some c) (u (some c)))) := by
  obtain ⟨A, hA, hWeight⟩ := F.exists_kineticWeight_lowerScreenAngle_bound (m := m) hK hF hr hrL
  let G (c : C) (xy : Configuration (B none) × Configuration (B (some c))) : ℝ≥0∞ :=
    F.lowerScreenCollision H K r c (⟨k none, xy.1⟩, ⟨k (some c), xy.2⟩)
  have hG (c : C) : Measurable (G c) := (F.measurable_lowerScreenCollision H K r c).comp
    (((measurable_coherentPosition_mk (k none)).comp measurable_fst).prodMk
      ((measurable_coherentPosition_mk (k (some c))).comp measurable_snd))
  have hBound (x : Fin (m + 1) → X) : manyChartScreenGradient (F.lowerScreenAngle H K r) x ≤ ∑ q, A q := by
    apply Finset.sum_le_sum
    intro q _
    apply (ENNReal.ofReal_le_ofReal_iff (hA q)).mp
    change screeningWeight (F.lowerScreenAngle H K r) q.1 q.2 x ≤ _
    exact le_trans le_self_add (hWeight q x)
  have hθ := F.lowerScreenAngle_eq_manyChartScreenAngle (N := m + 1) H K r
  calc
    _ ≤ ∑ c, ∫⁻ xy, ENNReal.ofReal (D / r ^ 2) * G c xy
        ∂((inputJetPositionLaw L M k none (u none)).prod (inputJetPositionLaw L M k (some c) (u (some c)))) := by
      rw [hθ]
      refine F.lintegral_manyChartScreenGradient_le_chartMajorants L M k E u hu hNorm _ r false
        (fun a ↦ by rw [← hθ]; exact F.measurable_lowerScreenAngle H K r a)
        (fun a i j ↦ by rw [← hθ]; exact F.inputDirectionallyDifferentiable_lowerScreenAngle hK hF hr hrL i a j)
        (∑ q, A q) (by rw [← hθ]; exact hBound) (fun c xy ↦ ENNReal.ofReal (D / r ^ 2) * G c xy)
        (fun c ↦ measurable_const.mul (hG c)) ?_
      intro c z
      exact hPoint c (⟨k none, z none⟩, ⟨k (some c), z (some c)⟩)
    _ = _ := Finset.sum_congr rfl (fun c _ ↦ lintegral_const_mul _ (hG c))

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
