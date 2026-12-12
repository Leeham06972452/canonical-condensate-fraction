import BoseEinstein.ExchangeFillingNativeFockInputPosition
import BoseEinstein.ExchangeFillingUpperIdealPlateauSupport

/-! Exact simultaneous plateau position readout for the actual upper Gibbs exchange. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal

noncomputable section

local instance UpperIdealPlateauReadoutOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations (Option Bool) n) := Fintype.ofFinite _

/-- A joint physical count test on the chart cells before the exchange. -/
def exchangeFillingPhysicalPlateauTest (b : Box) (o : Torus b.side) {S : Type*}
    (Q : S → Set (Fin 3 → ℝ)) (test : (S → ℕ) → ℝ) (X : Configuration b) : ℝ :=
  test (fun c ↦ ∑ i : Fin b.particles, if localExchangeLift b.side o (X i) ∈ Q c then 1 else 0)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2150000 in
/-- Every bounded measurable joint count test on the actual plateau is
preserved in the retained auxiliary occupation waves of the upper exchange. -/
theorem exchangeFillingCanonicalUpperIdealGibbs_plateau_expectation
    {b : Box} {v : Interaction} (s : SectorSpectralTrial b v)
    (M : SideLength) (o : Torus b.side) (p : Torus M)
    {K r : ℝ} (hK : 0 < K) (hL : 5 * K ≤ b.side.val) (hM : 5 * K ≤ M.val)
    (hr : 0 < r) (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val)
    (q : s.Index × (ℕ × ExcitedOccupation))
    {S : Type*} (Q : S → Set (Fin 3 → ℝ))
    (hQ : ∀ c, Q c ⊆ localExchangeInset (5 * K) (3 * K / 2)) (test : (S → ℕ) → ℝ) :
    let n := b.particles + idealExchangeInputNumber q.2
    let Gin := exchangeNativePlateauInputTest (ι := Fin n) (M := M) o Q test
    let Gout := exchangeNativePlateauOutputTest (ι := Fin n) (L := b.side) p Q test
    let U := exchangeFillingIdealGibbsInputVector s M q
    let W := exchangeFillingCanonicalUpperIdealFockExchange o p hK hL hM hr hrL hrM U n
    Measurable Gin →
    MemLp (fun x ↦ (Gin x : ℂ)) ∞ (Measure.pi fun _ : Fin n ↦ localExchangeSumVolume b.side M) →
    Measurable Gout → ∀ {D : ℝ}, (∀ x, 0 ≤ Gout x) → (∀ x, Gout x ≤ D) →
      (∑ k : ExchangeOccupations (Option Bool) (Fintype.card (Fin n)),
        ∫ x, exchangeFillingOccupationAuxiliaryPlateauTest p Q test k x * ‖(W k).val x‖ ^ 2
          ∂exchangeSectorMeasure (exchangeFillingOutputSpeciesVolume b.side M) k.val) =
        ∫ X, exchangeFillingPhysicalPlateauTest b o Q test X * ‖(formEmbedding b v (s.state q.1)).val X‖ ^ 2 := by
  intro n Gin Gout U W hGin hIn hOut D h₀ hD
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
  have hPlateau (c : S) (z : Fin 3 → ℝ) (hz : z ∈ Q c) : φ z = Real.pi / 2 :=
    canonicalExchangeRotationAngle_eq_pi_div_two_of_mem (by linarith : K / 2 < 3 * K / 2) (hQ c hz)
  have hBos := (mem_exchangeFillingNativeBosonicInput b.side M _).mp (U n).property
  have hTrace := exchangeFillingNativeOccupation_plateau_expectation o p hL hM θ hMeas hPhys hEqv
    φ hφ hSupp Q hPlateau test (List.finRange n) (List.nodup_finRange n) (fun i ↦ List.mem_finRange i)
    (exchangeFillingFinRange_perm n) hIn hOut h₀ hD (U n).val hBos
  refine hTrace.trans ?_
  let a := grandOccupationZeroModeEquiv.symm q.2
  let c : Box := ⟨a.1, M⟩
  let F := formEmbedding b v (s.state q.1)
  let G := occupationBasis c a.2
  have hg : ‖G‖ = 1 := (occupationBasis c).orthonormal.norm_eq_one a.2
  have hSym (σ : Equiv.Perm (Fin n)) (x : Fin n → Torus b.side ⊕ Torus M) : Gin (x ∘ σ) = Gin x := by
    unfold Gin exchangeNativePlateauInputTest
    apply congrArg test
    funext w
    exact Equiv.sum_comp σ (fun i ↦ exchangeNativePlateauPhysicalFeature o Q (.inl (x i)) w)
  have hTest (z : Configuration b × Configuration c) :
      Gin (exchangeFillingEmbedOrderedInput b c z ∘ finSumFinEquiv.symm) =
        exchangeFillingPhysicalPlateauTest b o Q test z.1 := by
    unfold Gin exchangeNativePlateauInputTest exchangeFillingPhysicalPlateauTest
    apply congrArg test
    funext w
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [Fintype.sum_sum_type]
    simp only [exchangeFillingEmbedOrderedInput, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      exchangeNativePlateauPhysicalFeature, Finset.sum_const_zero, add_zero]
  exact exchangeFillingNativeFockTensor_weightedPosition_eq_physical b c F G hg Gin hGin hIn hSym
    (exchangeFillingPhysicalPlateauTest b o Q test) hTest

end
end BoseEinstein
