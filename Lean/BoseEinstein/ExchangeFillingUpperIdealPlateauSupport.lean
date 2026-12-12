import BoseEinstein.ExchangeFillingUpperIdealInputSupport
import BoseEinstein.ExchangeFillingNativeOccupationHardCore
import BoseEinstein.ExchangeCoarseUpperPlateauGeometry
import BoseEinstein.ExchangeFillingRetainedArmReadout

/-! The actual native upper auxiliary wave has the input hard core on its grid plateau. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The exact upper ideal-input operator sends the original physical hard
core to the retained auxiliary plateau in every occupation sector. -/
theorem exchangeFillingCanonicalUpperIdealGibbs_ae_plateauHardCore
    {b : Box} (a M : SideLength) (s : SectorSpectralTrial b (.hardSphere a))
    (o : Torus b.side) (p : Torus M)
    {K r R : ℝ} (hK : 0 < K) (hL : 5 * K ≤ b.side.val) (hM : 5 * K ≤ M.val)
    (hr : 0 < r) (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val)
    (hR : 0 < R) (hRK : R < 3 * K / 2) (hRa : R < a.val)
    (q : s.Index × (ℕ × ExcitedOccupation)) :
    let n := b.particles + idealExchangeInputNumber q.2
    let W := exchangeFillingCanonicalUpperIdealFockExchange o p hK hL hM hr hrL hrM
      (exchangeFillingIdealGibbsInputVector s M q) n
    ∀ k : ExchangeOccupations (Option Bool) (Fintype.card (Fin n)),
      ∀ᵐ x ∂exchangeSectorMeasure (exchangeFillingOutputSpeciesVolume b.side M) k.val, (W k).val x = 0 ∨
        ∀ i j : Fin (k.val (some true)), i ≠ j →
          localExchangeLift M p (x (some true) i) ∈ localExchangeInset (5 * K) (3 * K / 2) →
          localExchangeLift M p (x (some true) j) ∈ localExchangeInset (5 * K) (3 * K / 2) →
          R < torusDistance M (x (some true) i) (x (some true) j) := by
  intro n W
  let ζ := canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4)
  let φ := canonicalExchangeRotationAngle (5 * K) (K / 2) (3 * K / 2)
  let θ := exchangeFillingNativeScreenAngle (ι := Fin n) o p ζ r true
  have hSmooth : ExchangeFillingScreenAnglesSmooth o p θ :=
    exchangeFillingNativeScreenAngle_smooth o p (by positivity : 0 < K / 8) hM hr hrL hrM
      (contDiff_canonicalExchangeInsetCutoff _ _ _)
      (support_canonicalExchangeInsetCutoff_subset (by linarith : K / 8 < K / 4)) true
  have hMeas := hSmooth.measurable o p
  have hPhys := exchangeFillingNativeScreenAngle_eq_zero_of_physical (ι := Fin n) o p ζ r true
  have hEqv := exchangeFillingNativeScreenAngle_relabel (ι := Fin n) o p ζ r true
  have hφ : Measurable φ := (contDiff_canonicalExchangeRotationAngle _ _ _).continuous.measurable
  have hSupp : Function.support φ ⊆ localHalfOpenCube 0 (5 * K) :=
    fun _ hz ↦ localExchangeInset_subset (by positivity : 0 < K / 2)
      (support_canonicalExchangeRotationAngle_subset (by linarith : K / 2 < 3 * K / 2) hz)
  let U := exchangeFillingIdealGibbsInputVector s M q n
  have hU := exchangeFillingIdealGibbsInputVector_ae_physicalHardCore a M s q
  have hSym := (mem_exchangeFillingNativeBosonicInput b.side M _).mp U.property
  let P := localExchangeInset (5 * K) (3 * K / 2)
  have hP : MeasurableSet P := measurableSet_localExchangeInset _ _
  have hPlateau (x : Fin 3 → ℝ) (hx : x ∈ P) : φ x = Real.pi / 2 :=
    canonicalExchangeRotationAngle_eq_pi_div_two_of_mem (by linarith : K / 2 < 3 * K / 2) hx
  have h := exchangeFillingNativeOccupation_ae_plateauHardCore p o hL hM hR hRK hRa θ hMeas hPhys hEqv
    φ hφ hSupp P hP hPlateau (Subset.rfl : P ⊆ P) (List.finRange n) (List.nodup_finRange n)
    (fun i ↦ List.mem_finRange i) (exchangeFillingFinRange_perm n) U.val hSym hU
  exact h

end
end BoseEinstein
