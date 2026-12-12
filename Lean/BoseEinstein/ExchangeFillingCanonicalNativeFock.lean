import BoseEinstein.ExchangeFillingNativeFockWave
import BoseEinstein.ExchangeFillingNativeScreenGeometry

/-! Native bosonic Fock maps for the canonical lower and upper exchange charts. -/

namespace BoseEinstein

open Set
noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {L M : SideLength} (o : Torus L) (p : Torus M)

/-- The exchange with the actual finite proximity tests and one smooth
rotation, at all particle numbers. -/
def exchangeFillingNativeSmoothFockExchange {H a b δ r : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (ha : 0 < a) (hab : a < b)
    (hδ : 0 < δ) (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val)
    (ζ : (Fin 3 → ℝ) → ℝ) (hζ : ContDiff ℝ smoothOrder ζ)
    (hSupp : Function.support ζ ⊆ localExchangeInset H δ) (screenAux : Bool) :
    ExchangeFillingNativeInputFock L M →ₗᵢ[ℂ]
      ExchangeOccupationFock (exchangeFillingOutputSpeciesVolume L M) := by
  let θ (n : ℕ) := exchangeFillingNativeScreenAngle (ι := Fin n) o p ζ r screenAux
  let φ := canonicalExchangeRotationAngle H a b
  have hθ n : ExchangeFillingScreenAnglesSmooth o p (θ n) :=
    exchangeFillingNativeScreenAngle_smooth o p hδ hM hr hrL hrM hζ hSupp screenAux
  refine exchangeFillingNativeFockExchange L M o p hL hM θ
    (fun n ↦ (hθ n).measurable o p) ?_ ?_ φ
    (contDiff_canonicalExchangeRotationAngle H a b).continuous.measurable
    (fun _ hx ↦ localExchangeInset_subset ha (support_canonicalExchangeRotationAngle_subset hab hx))
  · intro n x i u hx
    exact exchangeFillingNativeScreenAngle_eq_zero_of_physical o p ζ r screenAux x i hx
  · intro n σ x i
    exact exchangeFillingNativeScreenAngle_relabel o p ζ r screenAux σ x i

/-- Lower-count filling uses the central plateau, with auxiliary
same-species screening switched on for the ideal-input construction. -/
def exchangeFillingCanonicalLowerFockExchange {H K r : ℝ}
    (hK : 0 < K) (hL : H ≤ L.val) (hM : H ≤ M.val)
    (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) (screenAux : Bool) :
    ExchangeFillingNativeInputFock L M →ₗᵢ[ℂ]
      ExchangeOccupationFock (exchangeFillingOutputSpeciesVolume L M) :=
  exchangeFillingNativeSmoothFockExchange o p hL hM hK (by linarith : K < 3 * K)
    (by positivity : 0 < K / 4) hr hrL hrM (canonicalExchangeLowerScreen H K)
    (contDiff_canonicalExchangeLowerScreen H K) (fun _ hx ↦
      (support_canonicalExchangeLowerScreen_subset hK hx).1) screenAux

/-- Upper-count filling uses the chart of side (5K) with its enlarged
physical-output screening zone. -/
def exchangeFillingCanonicalUpperFockExchange {K r : ℝ}
    (hK : 0 < K) (hL : 5 * K ≤ L.val) (hM : 5 * K ≤ M.val)
    (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) :
    ExchangeFillingNativeInputFock L M →ₗᵢ[ℂ]
      ExchangeOccupationFock (exchangeFillingOutputSpeciesVolume L M) :=
  exchangeFillingNativeSmoothFockExchange o p hL hM (by positivity : 0 < K / 2)
    (by linarith : K / 2 < 3 * K / 2) (by positivity : 0 < K / 8) hr hrL hrM
    (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4))
    (contDiff_canonicalExchangeInsetCutoff _ _ _)
    (support_canonicalExchangeInsetCutoff_subset (by linarith : K / 8 < K / 4)) false

end
end BoseEinstein
