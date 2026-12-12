import BoseEinstein.SparseFieldWholePeriodSmoothing
import BoseEinstein.TorusHeatConvolution

/-! Closed short-cycle returns with a signed static field. -/
namespace BoseEinstein

open Filter MeasureTheory Set Function
open OAI.HardSphere
open scoped ENNReal

open private measurable_wholePeriodOneParticleFieldKernel wholePeriodChainKernel_field_eq_ae
  lintegral_openChainWeight_test_eq_pairing wholePeriodChainKernel
  from BoseEinstein.SparseFieldWholePeriodRemoval
open private measurable_joinedKernel from BoseEinstein.FreeOpenCycleMass
open private measurable_snoc_const from BoseEinstein.OpenChainIntegral

noncomputable section

private theorem measurable_returnPair {X : Type*} [MeasurableSpace X]
    {K H : X × X → ℝ≥0∞} (hK : Measurable K) (hH : Measurable H) (x : X) :
    Measurable (fun y ↦ K (x, y) * H (y, x)) := by
  have hLeft : Measurable (fun y : X ↦ (x, y)) := measurable_const.prodMk measurable_id
  have hRight : Measurable (fun y : X ↦ (y, x)) := measurable_id.prodMk measurable_const
  exact (hK.comp hLeft).mul (hH.comp hRight)

private theorem lintegral_closedChain_mul_const {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {W : X × X → ℝ≥0∞} (hW : Measurable W)
    (n : ℕ) (x : X) (a : ℝ≥0∞) :
    (∫⁻ Y : Fin (n + 1) → X, openChainWeight W x (Fin.snoc (α := fun _ ↦ X) Y x) * a
      ∂Measure.pi (fun _ ↦ μ)) =
      (∫⁻ y : X, W (x, y) * wholePeriodChainKernel μ W n (y, x) ∂μ) * a := by
  have hMap : Measurable (fun Y : Fin (n + 1) → X ↦ (x, Fin.snoc (α := fun _ ↦ X) Y x)) :=
    measurable_const.prodMk (measurable_snoc_const _ x)
  have hMeas : Measurable (fun Y : Fin (n + 1) → X ↦ openChainWeight W x (Fin.snoc (α := fun _ ↦ X) Y x)) :=
    (measurable_openChainWeight hW (n + 2)).comp hMap
  rw [lintegral_mul_const _ hMeas]
  have h := lintegral_openChainWeight_test_eq_pairing μ hW (f := fun _ ↦ 1) measurable_const n 0 x x
  simp only [mul_one, Fin.val_zero, Nat.sub_zero] at h
  have hStart : ∀ y, wholePeriodChainKernel μ W 0 (x, y) = W (x, y) := by
    intro y
    simp [wholePeriodChainKernel]
  simp_rw [hStart] at h
  rw [h]

set_option maxHeartbeats 1600000 in
/-- The tested closed return uses two independent endpoint variables
before taking the diagonal of the free convolution. Thus the almost
everywhere field composition is only used on genuine product volume. -/
theorem lintegral_wholePeriodArcWeight_closed_le (L : SideLength)
    (n : ℕ) {t : ℝ} (ht : 0 < t) {w : Torus L → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) {f : Torus L → ℝ≥0∞} (hf : Measurable f)
    (c : ℝ≥0∞)
    (hHeat : ∀ {s : ℝ}, 0 < s → s ≤ (n + 1 : ℕ) * (2 * t) → ∀ x y,
      wholePeriodOneParticleFieldKernel L s w (x, y) ≤ c * freeTorusHeatKernel L s x y) :
    (∫⁻ x, wholePeriodArcWeight L n t w 0 f x x) ≤
      (c * c * freeTorusHeatKernel L ((n + 1 : ℕ) * (2 * t)) 0 0) * ∫⁻ x, f x := by
  let X := Torus L
  let μ : Measure X := volume
  let K := wholePeriodOneParticleFieldKernel L t w
  let W := joinedKernel μ K
  let g (s : ℝ) := freeTorusHeatKernel L s
  have hK : Measurable K := measurable_wholePeriodOneParticleFieldKernel L t hw
  have hW : Measurable W := measurable_joinedKernel μ hK
  have hConst : ∀ a : ℝ≥0∞, (∫⁻ x : X, a * f x ∂μ) = a * ∫⁻ x : X, f x ∂μ :=
    fun a ↦ lintegral_const_mul a hf
  have hDiag (s : ℝ) (x : X) : g s x x = g s 0 0 := by
    simp only [g, freeTorusHeatKernel, sub_self, Pi.zero_apply]
  have hPair (s q : ℝ) (x : X) : Measurable (fun y : X ↦ g s x y * g q y x) :=
    measurable_returnPair (measurable_freeTorusHeatKernel L s) (measurable_freeTorusHeatKernel L q) x
  rw [← hConst]
  cases n with
  | zero =>
    have ht' : t ≤ 2 * t := by linarith only [ht]
    have hHeat' (x y : X) : K (x, y) ≤ c * g t x y := by
      apply hHeat ht
      simpa only [Nat.zero_add, Nat.cast_one, one_mul] using ht'
    simp only [Nat.zero_add, Nat.cast_one, one_mul]
    apply lintegral_mono
    intro x
    change wholePeriodArcWeight L 0 t w 0 f x x ≤ c * c * g (2 * t) 0 0 * f x
    have hArc : wholePeriodArcWeight L 0 t w 0 f x x = W (x, x) * f x := by
      rw [wholePeriodArcWeight_eq_scalarChain L 0 t hw hC 0 hf x x]
      have hV : (volume : Measure (Fin 0 → X)) univ = 1 := by
        change (Measure.pi (fun _ : Fin 0 ↦ μ)) univ = 1
        exact Measure.pi_empty_univ (fun _ : Fin 0 ↦ μ)
      simp [W, μ, openChainWeight, Fin.snoc_zero, K, hV]
    have hJoined : W (x, x) ≤ c * c * g (2 * t) x x := by
      change (∫⁻ y : X, K (y, x) * K (y, x) ∂μ) ≤ _
      calc
        _ ≤ ∫⁻ y : X, (c * c) * (g t x y * g t y x) ∂μ :=
          lintegral_mono fun y ↦ (mul_le_mul' (hHeat' y x) (hHeat' y x)).trans_eq (by
            rw [show g t x y = g t y x from freeTorusHeatKernel_symm L t x y]
            ac_rfl)
        _ = _ := by
          rw [lintegral_const_mul (c * c) (hPair t t x), lintegral_freeTorusHeatKernel_convolution L ht ht,
            two_mul]
    rw [hArc]
    rw [hDiag (2 * t) x] at hJoined
    exact mul_le_mul' hJoined (le_rfl (a := f x))
  | succ n =>
    let d : ℝ := ((n + 1 : ℕ) : ℝ) * (2 * t)
    have hD : 0 < d := mul_pos (by positivity) (by positivity)
    have hTotal : 2 * t + d = ((n + 1 + 1 : ℕ) : ℝ) * (2 * t) := by
      dsimp only [d]
      push_cast
      ring
    have h1 (x y : X) : wholePeriodOneParticleFieldKernel L (2 * t) w (x, y) ≤ c * g (2 * t) x y :=
      hHeat (by positivity) (by rw [← hTotal]; linarith only [hD]) x y
    have h2 (x y : X) : wholePeriodOneParticleFieldKernel L d w (x, y) ≤ c * g d x y :=
      hHeat hD (by rw [← hTotal]; linarith only [ht]) x y
    have hLeft := wholePeriodChainKernel_field_eq_ae L ht hw hC 0
    simp only [wholePeriodChainKernel, Nat.zero_add, Nat.cast_one, one_mul] at hLeft
    have hRight := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
      (wholePeriodChainKernel_field_eq_ae L ht hw hC n)
    apply lintegral_mono_ae
    filter_upwards [Measure.ae_ae_of_ae_prod hLeft, Measure.ae_ae_of_ae_prod hRight] with x hx hx'
    change wholePeriodArcWeight L (n + 1) t w 0 f x x ≤
      (c * c * g (((n + 1 + 1 : ℕ) : ℝ) * (2 * t)) 0 0) * f x
    have hArc : wholePeriodArcWeight L (n + 1) t w 0 f x x =
        (∫⁻ y : X, W (x, y) * wholePeriodChainKernel μ W n (y, x) ∂μ) * f x := by
      rw [wholePeriodArcWeight_eq_scalarChain L (n + 1) t hw hC 0 hf x x]
      simp only [Fin.cons_zero]
      exact lintegral_closedChain_mul_const μ hW n x (f x)
    rw [hArc]
    refine mul_le_mul' ?_ (le_rfl (a := f x))
    calc
      _ ≤ ∫⁻ y : X, (c * c) * (g (2 * t) x y * g d y x) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hx, hx'] with y hy hy'
        change W (x, y) = wholePeriodOneParticleFieldKernel L (2 * t) w (x, y) at hy
        change wholePeriodChainKernel μ W n (y, x) = wholePeriodOneParticleFieldKernel L d w (y, x) at hy'
        rw [hy, hy']
        exact (mul_le_mul' (h1 x y) (h2 y x)).trans_eq (by ac_rfl)
      _ = _ := by
        rw [lintegral_const_mul (c * c) (hPair (2 * t) d x), lintegral_freeTorusHeatKernel_convolution L (by positivity) hD,
          hTotal]
        exact congrArg (fun z : ℝ≥0∞ ↦ c * c * z) (hDiag _ x)

end
end BoseEinstein
