import BoseEinstein.CanonicalMarkedColdHeatMass
import BoseEinstein.MarkedSegmentKernel

/-! # Localized Gram powers retain both spatial endpoint factors -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1500000 in
/-- Every internal localization is bounded by one, while both physical
outside localizations remain explicit in the kernel power. -/
theorem kernelPower_coldLocalizedHeat_le_freeHeat (L : SideLength) {h : ℝ} (hh : 0 < h)
    (ψ : Torus L → ℝ) (hψB : ∀ x, ψ x ≤ 1) (n : ℕ) (x y : Torus L) :
    MarkedSegment.kernelPower volume (fun p ↦ ENNReal.ofReal (coldLocalizedHeatKernel L h ψ p.1 p.2)) n (x, y) ≤
      ENNReal.ofReal (Real.sqrt (ψ x)) * freeTorusHeatKernel L ((n + 1 : ℕ) * (h + h)) x y *
        ENNReal.ofReal (Real.sqrt (ψ y)) := by
  let t := h + h
  let θ (x : Torus L) := ENNReal.ofReal (Real.sqrt (ψ x))
  let U (p : Torus L × Torus L) := ENNReal.ofReal (coldLocalizedHeatKernel L h ψ p.1 p.2)
  have hθ (z : Torus L) : θ z ≤ 1 := by
    simpa only [θ, Real.sqrt_one, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hψB z))
  induction n generalizing x y with
  | zero =>
    change U (x, y) ≤ θ x * freeTorusHeatKernel L ((0 + 1 : ℕ) * t) x y * θ y
    rw [Nat.zero_add, Nat.cast_one, one_mul]
    exact (ofReal_coldLocalizedHeatKernel L hh ψ x y).le
  | succ n ih =>
    let s : ℝ := (n + 1 : ℕ) * t
    let K (z : Torus L) := freeTorusHeatKernel L t x z * freeTorusHeatKernel L s z y
    have hs : 0 < s := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) (add_pos hh hh)
    have hK₁ : Measurable (fun z : Torus L ↦ freeTorusHeatKernel L t x z) :=
      measurable_freeTorusHeatKernel_right L t x
    have hK₂ : Measurable (fun z : Torus L ↦ freeTorusHeatKernel L s z y) := by
      rw [show (fun z : Torus L ↦ freeTorusHeatKernel L s z y) = (fun z ↦ freeTorusHeatKernel L s y z) from
        funext fun z ↦ freeTorusHeatKernel_symm L s z y]
      exact measurable_freeTorusHeatKernel_right L s y
    have hK : Measurable K := hK₁.mul hK₂
    have hPt (z : Torus L) : U (x, z) * MarkedSegment.kernelPower volume U n (z, y) ≤
        (θ x * θ y) * K z := by
      have hDom := mul_le_mul' (ofReal_coldLocalizedHeatKernel L hh ψ x z).le (ih z y)
      change U (x, z) * MarkedSegment.kernelPower volume U n (z, y) ≤
        (θ x * freeTorusHeatKernel L t x z * θ z) * (θ z * freeTorusHeatKernel L s z y * θ y) at hDom
      refine hDom.trans ?_
      rw [show (θ x * freeTorusHeatKernel L t x z * θ z) * (θ z * freeTorusHeatKernel L s z y * θ y) =
        (θ z * θ z) * ((θ x * θ y) * K z) from by unfold K; ac_rfl]
      exact mul_le_of_le_one_left' ((mul_le_mul' (hθ z) (hθ z)).trans_eq (one_mul _))
    change (∫⁻ z, U (x, z) * MarkedSegment.kernelPower volume U n (z, y)) ≤
      θ x * freeTorusHeatKernel L ((n + 1 + 1 : ℕ) * t) x y * θ y
    refine (lintegral_mono hPt).trans_eq ?_
    rw [lintegral_const_mul _ hK]
    have hConv : (∫⁻ z, K z) = freeTorusHeatKernel L (t + s) x y :=
      lintegral_freeTorusHeatKernel_convolution L (add_pos hh hh) hs x y
    rw [hConv, show t + s = (n + 1 + 1 : ℕ) * t by dsimp only [s]; push_cast; ring]
    ac_rfl

/-- The trace of a physical localized Gram ring retains the full
localization profile at its root. -/
theorem lintegral_kernelPower_coldLocalizedHeat_diagonal_le (L : SideLength) {h : ℝ} (hh : 0 < h)
    (ψ : Torus L → ℝ) (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (hψB : ∀ x, ψ x ≤ 1) (n : ℕ) :
    (∫⁻ x, MarkedSegment.kernelPower volume
      (fun p ↦ ENNReal.ofReal (coldLocalizedHeatKernel L h ψ p.1 p.2)) n (x, x)) ≤
      freeTorusHeatKernel L ((n + 1 : ℕ) * (h + h)) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x)) := by
  let t : ℝ := (n + 1 : ℕ) * (h + h)
  let c := freeTorusHeatKernel L t 0 0
  refine (lintegral_mono (g := fun x ↦ c * ENNReal.ofReal (ψ x)) ?_).trans_eq
    (lintegral_const_mul _ hψ.ennreal_ofReal)
  intro x
  refine (kernelPower_coldLocalizedHeat_le_freeHeat L hh ψ hψB n x x).trans_eq ?_
  have hDiag : freeTorusHeatKernel L t x x = c := by
    simp only [c, freeTorusHeatKernel, sub_self]
  change ENNReal.ofReal (Real.sqrt (ψ x)) * freeTorusHeatKernel L t x x *
    ENNReal.ofReal (Real.sqrt (ψ x)) = c * ENNReal.ofReal (ψ x)
  rw [hDiag, mul_comm (ENNReal.ofReal (Real.sqrt (ψ x))) c, mul_assoc,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (hψ₀ x)]

end
end BoseEinstein
