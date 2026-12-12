import BoseEinstein.ExchangeFillingIdealGibbsNativeInput
import BoseEinstein.ExchangeFillingCanonicalUpperIdealFock
import BoseEinstein.ExchangeFillingMixedOccupationMass

/-! The exact upper-exchange occupation number laws of the canonical-ideal input. -/
namespace BoseEinstein

open Set MeasureTheory
open scoped ENNReal

noncomputable section

variable {L M : SideLength}

/-- The Fock exchange acts isometrically on every actual total-number block. -/
theorem norm_exchangeFillingNativeFockIsometry_sector (o : Torus L) (p : Torus M)
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (θ : ∀ n, Fin n → (Fin n → Torus L ⊕ Torus M) → ℝ) (hθ : ∀ n i, Measurable (θ n i))
    (hPhysical : ∀ n x i y, x i = Sum.inl y → θ n i x = 0)
    (hEqv : ∀ n (σ : Equiv.Perm (Fin n)) x i, θ n i (x ∘ σ) = θ n (σ i) x)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ) (hSupp : Function.support φ ⊆ localHalfOpenCube 0 H)
    (order : ∀ n, List (Fin n)) (hOrder : ∀ n (σ : Equiv.Perm (Fin n)), ((order n).map σ).Perm (order n))
    (U : ExchangeFillingNativeInputFock L M) (n : ℕ) :
    ‖exchangeFillingNativeFockIsometry L M o p hL hM θ hθ hPhysical hEqv φ hφ hSupp order hOrder U n‖ =
      ‖U n‖ :=
  (exchangeFillingNativeOccupationIsometry L M o p hL hM (θ n) (hθ n) (hPhysical n) (hEqv n)
    φ hφ hSupp (order n) (hOrder n)).norm_map (U n)

set_option maxHeartbeats 1200000 in
theorem norm_exchangeFillingCanonicalUpperIdealFockExchange_sector (o : Torus L) (p : Torus M)
    {K r : ℝ} (hK : 0 < K) (hL : 5 * K ≤ L.val) (hM : 5 * K ≤ M.val)
    (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val)
    (U : ExchangeFillingNativeInputFock L M) (n : ℕ) :
    ‖exchangeFillingCanonicalUpperIdealFockExchange o p hK hL hM hr hrL hrM U n‖ = ‖U n‖ := by
  unfold exchangeFillingCanonicalUpperIdealFockExchange exchangeFillingNativeSmoothFockExchange
    exchangeFillingNativeFockExchange
  exact norm_exchangeFillingNativeFockIsometry_sector _ _ _ _ _ _ _ _ _ _ _ _ _ U n

/-- The actual canonical-ideal product lies in its prescribed total-number
block, with unit norm there. -/
theorem norm_exchangeFillingIdealGibbsInputVector_sector {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (M : SideLength)
    (q : s.Index × (ℕ × ExcitedOccupation)) :
    ‖exchangeFillingIdealGibbsInputVector s M q (b.particles + idealExchangeInputNumber q.2)‖ = 1 := by
  have hNorm := (orthonormal_exchangeFillingIdealGibbsInputVector s M).norm_eq_one q
  refine Eq.trans ?_ hNorm
  unfold exchangeFillingIdealGibbsInputVector exchangeFillingNativeFockTensor idealExchangeInputNumber
  rw [lp.single_apply_self, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

set_option maxHeartbeats 1700000 in
/-- Every selected arm of the actual upper output has the normalized Gibbs
number law read from its physical occupation waves and a finite second moment. -/
theorem exchangeFillingCanonicalUpperIdeal_occupationMass
    {b : Box} {v : Interaction} (s : SectorSpectralTrial b v)
    (o : Torus b.side) (p : Torus M)
    {K r : ℝ} (hK : 0 < K) (hL : 5 * K ≤ b.side.val) (hM : 5 * K ≤ M.val)
    (hr : 0 < r) (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (target : Option Bool) :
    let N := fun q : s.Index × (ℕ × ExcitedOccupation) ↦ b.particles + idealExchangeInputNumber q.2
    let P := fun q : s.Index × (ℕ × ExcitedOccupation) ↦ s.weight q.1 * displacedThermalWeight M β u q.2
    let W (q : s.Index × (ℕ × ExcitedOccupation)) :=
      exchangeFillingCanonicalUpperIdealFockExchange o p hK hL hM hr hrL hrM
        (exchangeFillingIdealGibbsInputVector s M q) (N q)
    let m (n : ℕ) := ∑' z : ExchangeMixedArmFiber N target n, P z.val.1 * ‖W z.val.1 z.val.2‖ ^ 2
    HasSum m 1 ∧ Summable (fun n ↦ m n * (n : ℝ) ^ 2) := by
  intro N P W m
  have hW (q : s.Index × (ℕ × ExcitedOccupation)) : ‖W q‖ = 1 := by
    unfold W
    rw [norm_exchangeFillingCanonicalUpperIdealFockExchange_sector]
    exact norm_exchangeFillingIdealGibbsInputVector_sector s M q
  have h := exchangeFillingMixedArm_occupationMass (exchangeFillingOutputSpeciesVolume b.side M)
    N target P (fun i ↦ mul_nonneg (s.weight_nonneg i.1) (displacedThermalWeight_pos M β u i.2).le)
    (exchangeFillingIdealGibbsInputWeight_hasSum s M hβ hu) W hW
  exact ⟨h.2.1, h.2.2 (fun n ↦ (n : ℝ) ^ 2)
    (fun a b hab ↦ pow_le_pow_left₀ (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) 2)
    (fun _ ↦ sq_nonneg _) (summable_exchangeFillingIdealGibbsInput_totalNumber_sq s M hβ hu)⟩

end
end BoseEinstein
