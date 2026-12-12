import BoseEinstein.ExchangeFillingScreenedPlateauLaw
import BoseEinstein.ExchangeFillingNativeRotationMatrix

/-! Simultaneous plateau count tests for the actual native exchange branch. -/

namespace BoseEinstein
open MeasureTheory Set
open scoped Classical

noncomputable section

set_option maxHeartbeats 1900000 in
/-- The actual routed and rotated chart branch preserves the joint plateau readout of all
chosen subcells, for any function of their counts. -/
theorem sum_exchangeFillingNativeRotation_plateauCountTest
    {ι C : Type*} [Fintype ι] [DecidableEq ι] {L M : SideLength} (o : Torus L) (p : Torus M)
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val) (z : ι → Fin 3 → ℝ)
    (hz : ∀ i, z i ∈ localHalfOpenCube 0 H)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ)
    (hPhysical : ∀ x i u, x i = Sum.inl u → θ i x = 0)
    (U : (ι → Torus L ⊕ Torus M) → ℂ) (φ : (Fin 3 → ℝ) → ℝ)
    (order : List ι) (hOrder : order.Nodup) (hAll : ∀ i, i ∈ order)
    (Q : C → Set (Fin 3 → ℝ)) (test : (C → ℕ) → ℝ)
    (hPlateau : ∀ c i, z i ∈ Q c → φ (z i) = Real.pi / 2) :
    let inCell (c : C) (i : ι) := z i ∈ Q c
    let ψ (s : ι → Bool) := U (fun i ↦ exchangeFillingInputProject o p (s i) (z i))
    (∑ d : ι → Bool, ∑ r : ι → Bool, test (exchangePlateauOutputCounts inCell d r) *
      ‖if ExchangeFillingCompatibleRoute d r then
        exchangeFillingPointwiseChartRotation o p H φ order (exchangeFillingNativeRoutingValue θ U)
          (exchangeFillingChartConfiguration o p z d r) else 0‖ ^ 2) =
      ∑ s : ι → Bool, test (exchangePlateauInputCounts inCell s) * ‖ψ s‖ ^ 2 := by
  intro inCell ψ
  let Θ (s : ι → Bool) (i : ι) := θ i (fun j ↦ exchangeFillingInputProject o p (s j) (z j))
  let Φ (i : ι) := φ (z i)
  have hΘ (s : ι → Bool) (i : ι) (hi : s i = false) : Θ s i = 0 := by
    apply hPhysical _ i (localExchangeProject L o (z i))
    simp only [exchangeFillingInputProject, hi]
  have hBranch (d r : ι → Bool) : (if ExchangeFillingCompatibleRoute d r then
        exchangeFillingPointwiseChartRotation o p H φ order (exchangeFillingNativeRoutingValue θ U)
          (exchangeFillingChartConfiguration o p z d r) else 0) = localExchangeScreenedRotation Φ Θ ψ d r :=
    exchangeFillingNativeRotation_eq_screened o p hL hM z hz θ hPhysical U φ order hOrder hAll d r
  simp_rw [hBranch]
  exact sum_localExchangeScreenedRotation_plateauCountTest Φ Θ ψ inCell test hPlateau hΘ

end
end BoseEinstein
