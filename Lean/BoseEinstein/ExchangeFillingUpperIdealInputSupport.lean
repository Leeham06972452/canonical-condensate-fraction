import BoseEinstein.ExchangeFillingNativeInputHardCore
import BoseEinstein.ExchangeFillingUpperIdealOccupationMass

/-! Hard-core support of the actual Gibbs input in its native total-number block. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal

open private measurePreserving_exchangeFillingLabelReindex from BoseEinstein.ExchangeFillingNativeFockProduct
open private orderedProductL2 from BoseEinstein.ExchangeFillingNativeBosonicProduct

noncomputable section

private theorem exchangeFillingNativeBosonicReindex_ae_physicalHardCore
    {L M : SideLength} {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {a : ℝ} (e : I ≃ J) (U : exchangeFillingNativeBosonicInput (ι := I) L M)
    (hU : ∀ᵐ x ∂(Measure.pi fun _ : I ↦ localExchangeSumVolume L M), U.val x = 0 ∨
      ∀ i j : I, ∀ y z : Torus L, i ≠ j → x i = Sum.inl y → x j = Sum.inl z → a ≤ torusDistance L y z) :
    ∀ᵐ x ∂(Measure.pi fun _ : J ↦ localExchangeSumVolume L M),
      (exchangeFillingNativeBosonicReindex L M e U).val x = 0 ∨
      ∀ i j : J, ∀ y z : Torus L, i ≠ j → x i = Sum.inl y → x j = Sum.inl z → a ≤ torusDistance L y z := by
  let hE := measurePreserving_exchangeFillingLabelReindex L M e
  filter_upwards [Lp.coeFn_compMeasurePreserving U.val hE, hE.quasiMeasurePreserving.ae hU] with x hx hSupport
  have hReindex : (exchangeFillingNativeBosonicReindex L M e U).val x = U.val (x ∘ e) := hx
  rw [hReindex]
  rcases hSupport with h | h
  · exact Or.inl h
  right
  intro i j y z hij hi hj
  exact h (e.symm i) (e.symm j) y z (e.symm.injective.ne hij)
    (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi)
    (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hj)

set_option maxHeartbeats 1550000 in
/-- The exact canonical-ideal native product vector has the hard-sphere
support of its physical input inside the actual total-number block. -/
theorem exchangeFillingIdealGibbsInputVector_ae_physicalHardCore
    {b : Box} (a M : SideLength) (s : SectorSpectralTrial b (.hardSphere a))
    (q : s.Index × (ℕ × ExcitedOccupation)) :
    let n := b.particles + idealExchangeInputNumber q.2
    let U := exchangeFillingIdealGibbsInputVector s M q n
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ localExchangeSumVolume b.side M), U.val x = 0 ∨
      ∀ i j : Fin n, ∀ y z : Torus b.side, i ≠ j → x i = Sum.inl y → x j = Sum.inl z →
        a.val ≤ torusDistance b.side y z := by
  intro n U
  let k := grandOccupationZeroModeEquiv.symm q.2
  let c : Box := ⟨k.1, M⟩
  let F := formEmbedding b (.hardSphere a) (s.state q.1)
  let G := occupationBasis c k.2
  let w := hilbertJetEquiv b (s.state q.1).val
  have hw : w ∈ formDomain b (.hardSphere a) :=
    (mem_hilbertFormDomain b (.hardSphere a) _).mp (s.state q.1).property
  have hf : F.val = w.1 := formEmbedding_val b (.hardSphere a) _
  have hProduct :
      exchangeFillingNativeBosonicTensor b c F G =
        exchangeFillingNativeNormalizedSymmetrize b c (exchangeFillingOrderedInputIsometry b c (cutProductL2 w.1 G.val)) := by
    unfold exchangeFillingNativeBosonicTensor orderedProductL2
    rw [hf]
  have hInput :
      U = exchangeFillingNativeBosonicReindex b.side M finSumFinEquiv (exchangeFillingNativeBosonicTensor b c F G) := by
    dsimp only [U, exchangeFillingIdealGibbsInputVector, exchangeFillingNativeFockTensor, n, idealExchangeInputNumber, k, c, F, G]
    rw [lp.single_apply_self]
  rw [hInput, hProduct]
  exact exchangeFillingNativeBosonicReindex_ae_physicalHardCore finSumFinEquiv _
    (exchangeFillingNativeNormalizedProduct_ae_physicalHardCore b c a w hw G.val)

end
end BoseEinstein
