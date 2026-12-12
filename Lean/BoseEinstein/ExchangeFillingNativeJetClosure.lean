import BoseEinstein.ExchangeFillingNativeKineticClosure
import BoseEinstein.ExchangeFillingNativeInputSobolev

/-! Simultaneous closed-graph kinetic bound in all native directions. -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology
noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "InPoint" => Torus L ⊕ Torus M
local notation "OutPoint" => ExchangeFillingChartPoint L M M
local notation "pointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
  (volume : Measure (Torus M))

set_option maxHeartbeats 1300000 in
/-- Graph-norm limits of smooth fixed-sector inputs have real native
outputs with an (L^2) wave and all Cartesian derivatives in (L^2).
The total kinetic allowance is the sum of the uniform directional
screening and rotation coefficients times the input mass. -/
theorem exists_tendsto_exchangeFillingNativeJointJet {H δ : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (hδ : 0 < δ)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ) {m : ℕ}
    (θ : Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ) (hθ : ExchangeFillingScreenAnglesSmooth o p θ)
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (n : ℕ) (order : List (Fin (m + 1))) (hOrder : order.Nodup) (hAll : ∀ a, a ∈ order)
    (Cs Cr : Fin (m + 1) × Fin 3 → ℝ) (hCs : ∀ q, 0 ≤ Cs q) (hCr : ∀ q, 0 ≤ Cr q)
    (hs : ∀ q x, (∑ b, exchangeFillingInputDirectionalDerivative q.1 q.2 (θ b) x ^ 2) ≤ Cs q)
    (hr : ∀ q z, z ∈ localHalfOpenCube 0 H → fderiv ℝ φ z (Pi.single q.2 1) ^ 2 ≤ Cr q)
    (U : ℕ → (Fin (m + 1) → InPoint) → ℂ) (hU : ∀ k, ExchangeFillingInputSmooth o p (U k))
    (hNum : ∀ k x, localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ n → U k x = 0)
    (u : Lp ℂ 2 (Measure.pi fun _ : Fin (m + 1) ↦ localExchangeSumVolume L M))
    (d : Fin (m + 1) × Fin 3 → Lp ℂ 2 (Measure.pi fun _ : Fin (m + 1) ↦ localExchangeSumVolume L M))
    (hu : Tendsto (fun k ↦ (memLp_exchangeFillingInputSmooth o p (hU k)).1.toLp (U k)) atTop (𝓝 u))
    (hd : ∀ q : Fin (m + 1) × Fin 3, Tendsto (fun k ↦
      ((memLp_exchangeFillingInputSmooth o p (hU k)).2 q.1 q.2).toLp
        (exchangeFillingInputDirectionalDerivative q.1 q.2 (U k))) atTop (𝓝 (d q))) :
    let T := exchangeFillingNativeJointRotation o p hL hM θ (hθ.measurable o p) hPhysical φ
      hφ.continuous.measurable (fun _ hx ↦ localExchangeInset_subset hδ (hSupport hx)) order
    let W (k : ℕ) := exchangeFillingPointwiseChartRotation o p H φ order (exchangeFillingNativeRoutingValue θ (U k))
    let hW (k : ℕ) := exchangeFillingPointwiseChartRotation_smooth o p p hδ hL hM hφ hSupport order
      (exchangeFillingNativeRoutingValue_smooth o p hθ (hU k))
    let D (k : ℕ) (q : Fin (m + 1) × Fin 3) :=
      (memLp_exchangeFillingDirectionalDerivative o p (hW k) q.1 q.2).toLp
        (exchangeFillingDirectionalDerivative q.1 q.2 (W k))
    ∃ e : Fin (m + 1) × Fin 3 → Lp ℂ 2 (Measure.pi fun _ : Fin (m + 1) ↦ pointVolume),
      Tendsto (fun k ↦ (T ((memLp_exchangeFillingInputSmooth o p (hU k)).1.toLp (U k)), D k))
        atTop (𝓝 (T u, e)) ∧
      (∑ q, ‖e q‖ ^ 2) ≤ (∑ q, ‖d q‖ ^ 2) + (∑ q, (Cs q + Cr q)) * ‖u‖ ^ 2 := by
  intro T W hW D
  let hULp (k : ℕ) := (memLp_exchangeFillingInputSmooth o p (hU k)).1
  let hDU (q : Fin (m + 1) × Fin 3) (k : ℕ) := (memLp_exchangeFillingInputSmooth o p (hU k)).2 q.1 q.2
  have hLimit (q : Fin (m + 1) × Fin 3) :
      ∃ e : Lp ℂ 2 (Measure.pi fun _ : Fin (m + 1) ↦ pointVolume),
        Tendsto (fun k ↦ (T ((hULp k).toLp (U k)), D k q)) atTop (𝓝 (T u, e)) ∧
        ‖e‖ ^ 2 ≤ ‖d q‖ ^ 2 + (Cs q + Cr q) * ‖u‖ ^ 2 :=
    tendsto_exchangeFillingNativeJointDerivativeLP o p hL hM hδ hφ hSupport q.1 q.2 θ hθ hPhysical n
      order hOrder (hAll q.1) (hCs q) (hCr q) (hs q) (hr q) U hU hNum hULp (hDU q) u (d q) hu (hd q)
  choose e he hE using hLimit
  have hD : Tendsto (fun k ↦ D k) atTop (𝓝 e) :=
    tendsto_pi_nhds.2 fun q ↦ (continuous_snd.tendsto (T u, e q)).comp (he q)
  refine ⟨e, ((T.continuous.tendsto u).comp hu).prodMk_nhds hD, ?_⟩
  simpa only [Finset.sum_add_distrib, ← Finset.sum_mul] using Finset.sum_le_sum (fun q _ ↦ hE q)

end
end BoseEinstein
