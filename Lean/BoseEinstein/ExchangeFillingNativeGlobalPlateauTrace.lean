import BoseEinstein.ExchangeFillingNativeGlobalPlateau
import BoseEinstein.LocalExchangeOutputMarginalPosition

/-! The full native joint wave preserves the expectation of physical plateau counts. -/

namespace BoseEinstein
open MeasureTheory Filter Set
open scoped Classical InnerProductSpace ENNReal

open private inner_boundedRealMultiplication_re from BoseEinstein.LocalExchangeOutputMarginalPosition

noncomputable section

variable {ι C : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

/-- Input count test on all native physical and auxiliary label configurations. -/
def exchangeNativePlateauInputTest (Q : C → Set (Fin 3 → ℝ)) (test : (C → ℕ) → ℝ)
    (x : ι → Torus L ⊕ Torus M) : ℝ :=
  test (fun c ↦ ∑ i, exchangeNativePlateauPhysicalFeature (M := M) o Q (.inl (x i)) c)

/-- Matching count test on the actual retained auxiliary output. -/
def exchangeNativePlateauOutputTest (Q : C → Set (Fin 3 → ℝ)) (test : (C → ℕ) → ℝ)
    (x : ι → ExchangeFillingChartPoint L M M) : ℝ :=
  test (fun c ↦ ∑ i, exchangeNativePlateauAuxiliaryFeature (L := L) p Q (x i) c)

local notation "inputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M
local notation "outputVolume" => Measure.pi fun _ : ι ↦
  exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) (volume : Measure (Torus M))

set_option maxHeartbeats 3300000 in
/-- The full labelled native exchange preserves the simultaneous plateau count expectation.
Spectators and discarded labels are included in the physical integration. -/
theorem exchangeFillingNativeJointRotation_plateau_expectation
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ) (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (Q : C → Set (Fin 3 → ℝ)) (hPlateau : ∀ c z, z ∈ Q c → φ z = Real.pi / 2)
    (test : (C → ℕ) → ℝ) (order : List ι) (hOrder : order.Nodup) (hAll : ∀ i, i ∈ order)
    (hIn : MemLp (fun x ↦ (exchangeNativePlateauInputTest o Q test x : ℂ)) ∞ inputVolume)
    (hOut : MemLp (fun x ↦ (exchangeNativePlateauOutputTest p Q test x : ℂ)) ∞ outputVolume)
    (u : Lp ℂ 2 inputVolume) :
    let R := exchangeFillingNativeJointRotation o p hL hM θ hθ hPhysical φ hφ hSupport order
    (∫ x, exchangeNativePlateauOutputTest p Q test x * ‖R u x‖ ^ 2 ∂outputVolume) =
      ∫ x, exchangeNativePlateauInputTest o Q test x * ‖u x‖ ^ 2 ∂inputVolume := by
  intro R
  let i : (ι → Torus L ⊕ Torus M) → ℝ := exchangeNativePlateauInputTest o Q test
  let j : (ι → ExchangeFillingChartPoint L M M) → ℝ := exchangeNativePlateauOutputTest p Q test
  let I := boundedRealMultiplication i hIn
  let J := boundedRealMultiplication j hOut
  have hI : I u =ᵐ[inputVolume] (fun x ↦ (i x : ℂ) * u x) := boundedRealMultiplication_ae i hIn u
  have hJ : J (R u) =ᵐ[outputVolume] (fun x ↦ (j x : ℂ) * R u x) := boundedRealMultiplication_ae j hOut (R u)
  have hFI := exchangeFillingNativeJointRotation_ae o p hL hM θ hθ hPhysical φ hφ hSupport order
    (I u) (fun x ↦ (i x : ℂ) * u x) hI
  have hF := exchangeFillingNativeJointRotation_ae o p hL hM θ hθ hPhysical φ hφ hSupport order u u EventuallyEq.rfl
  have hPoint := congrFun (exchangeFillingNativeJointPointwise_plateau_intertwines o p hL θ φ hSupport Q
    hPlateau test order hOrder hAll u)
  have hOp : R (I u) = J (R u) := by
    apply Lp.ext
    filter_upwards [hFI, hF, hJ] with x hIx hUx hJx
    change (R (I u)) x = _ at hIx
    change (R u) x = _ at hUx
    change (J (R u)) x = _ at hJx
    rw [hIx, hJx, hUx]
    exact hPoint x
  change (∫ x, j x * ‖R u x‖ ^ 2 ∂outputVolume) = ∫ x, i x * ‖u x‖ ^ 2 ∂inputVolume
  rw [← inner_boundedRealMultiplication_re j hOut (R u), ← inner_boundedRealMultiplication_re i hIn u]
  change (⟪R u, J (R u)⟫_ℂ).re = (⟪u, I u⟫_ℂ).re
  rw [← hOp, R.inner_map_map]

end
end BoseEinstein
