import BoseEinstein.ExchangeFillingUpperIdealPlateauReadout
import BoseEinstein.PositionWeightedMass

/-! The native upper plateau law specialized to multiple-occupation counts. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

noncomputable section

local instance UpperPlateauMultipleReadoutOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations (Option Bool) n) := Fintype.ofFinite _

/-- Count particles in cells which contain at least two particles. -/
def exchangePlateauMultipleTest {S : Type*} [Fintype S] (N : S → ℕ) : ℝ :=
  ∑ c, ((if 2 ≤ N c then N c else 0 : ℕ) : ℝ)

private theorem exchangePlateauMultipleTest_nonneg {S : Type*} [Fintype S] (N : S → ℕ) :
    0 ≤ exchangePlateauMultipleTest N := Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)

private theorem exchangePlateauMultipleTest_le {S : Type*} [Fintype S] (N : S → ℕ) (n : ℕ)
    (hN : ∀ c, N c ≤ n) : exchangePlateauMultipleTest N ≤ (Fintype.card S : ℝ) * n := by
  calc
    _ ≤ ∑ _c : S, (n : ℝ) := by
      apply Finset.sum_le_sum
      intro c _
      change ((if 2 ≤ N c then N c else 0 : ℕ) : ℝ) ≤ (n : ℝ)
      split
      · exact Nat.cast_le.mpr (hN c)
      · exact Nat.cast_le.mpr (Nat.zero_le n)
    _ = _ := by simp

private theorem measurable_exchangePlateauMultipleTest {X S : Type*} [MeasurableSpace X] [Fintype S]
    (N : X → S → ℕ) (hN : ∀ c, Measurable (fun x ↦ N x c)) :
    Measurable (fun x ↦ exchangePlateauMultipleTest (N x)) :=
  Finset.measurable_fun_sum _ (fun c _ ↦ (measurable_of_countable (fun t : ℕ ↦
    ((if 2 ≤ t then t else 0 : ℕ) : ℝ))).comp (hN c))

private theorem nativePlateauInputFeature_bound {L M : SideLength} (o : Torus L)
    {S : Type*} (Q : S → Set (Fin 3 → ℝ)) (a : Torus L ⊕ Torus M) (c : S) :
    exchangeNativePlateauPhysicalFeature o Q (.inl a) c ≤ 1 := by
  cases a with
  | inl x =>
    change (if localExchangeLift L o x ∈ Q c then (1 : ℕ) else 0) ≤ 1
    by_cases hx : localExchangeLift L o x ∈ Q c <;> simp [hx]
  | inr x => exact zero_le_one

private theorem nativePlateauOutputFeature_bound {L M : SideLength} (p : Torus M)
    {S : Type*} (Q : S → Set (Fin 3 → ℝ)) (a : ExchangeFillingChartPoint L M M) (c : S) :
    exchangeNativePlateauAuxiliaryFeature p Q a c ≤ 1 := by
  rcases a with (x | x) | x
  · exact zero_le_one
  · change (if localExchangeLift M p x ∈ Q c then (1 : ℕ) else 0) ≤ 1
    by_cases hx : localExchangeLift M p x ∈ Q c <;> simp [hx]
  · exact zero_le_one

private theorem measurable_nativePlateauInputFeature {L M : SideLength} (o : Torus L)
    {S : Type*} (Q : S → Set (Fin 3 → ℝ)) (hQ : ∀ c, MeasurableSet (Q c)) (c : S) :
    Measurable (fun a : Torus L ⊕ Torus M ↦ exchangeNativePlateauPhysicalFeature o Q (.inl a) c) := by
  exact (Measurable.ite ((measurePreserving_localExchangeLift L o).measurable (hQ c))
    measurable_const measurable_const).sumElim measurable_const

private theorem measurable_nativePlateauOutputFeature {L M : SideLength} (p : Torus M)
    {S : Type*} (Q : S → Set (Fin 3 → ℝ)) (hQ : ∀ c, MeasurableSet (Q c)) (c : S) :
    Measurable (fun a : ExchangeFillingChartPoint L M M ↦ exchangeNativePlateauAuxiliaryFeature p Q a c) := by
  exact (measurable_const.sumElim (Measurable.ite ((measurePreserving_localExchangeLift M p).measurable (hQ c))
    measurable_const measurable_const)).sumElim measurable_const

/-- The original physical plateau test is the sum of the usual multiple
occupancy counts in its physical cells. -/
theorem exchangeFillingPhysicalPlateauMultipleTest_eq_sum
    (b : Box) (o : Torus b.side) {S : Type*} [Fintype S]
    (Q : S → Set (Fin 3 → ℝ)) (X : Configuration b) :
    exchangeFillingPhysicalPlateauTest b o Q exchangePlateauMultipleTest X =
      ∑ c : S, (localMultipleCount (localExchangeLift b.side o ⁻¹' Q c) X : ℝ) := by
  unfold exchangeFillingPhysicalPlateauTest exchangePlateauMultipleTest localMultipleCount localCellLabels
  simp only [Finset.card_filter, mem_preimage]

/-- The occupation-side joint test is the sum of the usual multiple-occupancy
counts on the actual retained auxiliary torus. -/
theorem exchangeFillingOccupationAuxiliaryPlateauMultipleTest_eq_sum
    {L M : SideLength} (p : Torus M) {S : Type*} [Fintype S]
    (Q : S → Set (Fin 3 → ℝ)) {ι : Type*} [Fintype ι]
    (k : ExchangeOccupations (Option Bool) (Fintype.card ι))
    (X : ExchangeSectorPositions (exchangeFillingOutputTorus L M) k.val) :
    exchangeFillingOccupationAuxiliaryPlateauTest (ι := ι) p Q exchangePlateauMultipleTest k X =
      ∑ c : S, (localMultipleCount (localExchangeLift M p ⁻¹' Q c) (X (some true)) : ℝ) := by
  let Y : Fin (k.val (some true)) → Torus M := X (some true)
  unfold exchangeFillingOccupationAuxiliaryPlateauTest exchangePlateauMultipleTest
  apply Finset.sum_congr rfl
  intro c _
  have hNum : (∑ i, if localExchangeLift M p (Y i) ∈ Q c then 1 else 0) =
      localNumber (localExchangeLift M p ⁻¹' Q c) Y := by
    unfold localNumber localCellLabels
    rw [Finset.card_filter]
    rfl
  exact congrArg (fun t : ℕ ↦ ((if 2 ≤ t then t else 0 : ℕ) : ℝ)) hNum

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- Exact multiple-occupancy preservation on the actual upper-exchange
plateau for the canonical-ideal input eigenvector. -/
theorem exchangeFillingCanonicalUpperIdealGibbs_plateauMultiple_expectation
    {b : Box} {v : Interaction} (s : SectorSpectralTrial b v)
    (M : SideLength) (o : Torus b.side) (p : Torus M)
    {K r : ℝ} (hK : 0 < K) (hL : 5 * K ≤ b.side.val) (hM : 5 * K ≤ M.val)
    (hr : 0 < r) (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val)
    (q : s.Index × (ℕ × ExcitedOccupation))
    {S : Type*} [Fintype S] (Q : S → Set (Fin 3 → ℝ)) (hQ : ∀ c, MeasurableSet (Q c))
    (hPlateau : ∀ c, Q c ⊆ localExchangeInset (5 * K) (3 * K / 2)) :
    let n := b.particles + idealExchangeInputNumber q.2
    let U := exchangeFillingIdealGibbsInputVector s M q
    let W := exchangeFillingCanonicalUpperIdealFockExchange o p hK hL hM hr hrL hrM U n
    (∑ k : ExchangeOccupations (Option Bool) (Fintype.card (Fin n)),
      ∫ x, (∑ c : S, (localMultipleCount (localExchangeLift M p ⁻¹' Q c) (x (some true)) : ℝ)) *
        ‖(W k).val x‖ ^ 2 ∂exchangeSectorMeasure (exchangeFillingOutputSpeciesVolume b.side M) k.val) =
      ∫ X, (∑ c : S, (localMultipleCount (localExchangeLift b.side o ⁻¹' Q c) X : ℝ)) *
        ‖(formEmbedding b v (s.state q.1)).val X‖ ^ 2 := by
  intro n U W
  let I (x : Fin n → Torus b.side ⊕ Torus M) (c : S) :=
    ∑ i, exchangeNativePlateauPhysicalFeature o Q (.inl (x i)) c
  let J (x : Fin n → ExchangeFillingChartPoint b.side M M) (c : S) :=
    ∑ i, exchangeNativePlateauAuxiliaryFeature p Q (x i) c
  have hI (c : S) : Measurable (fun x ↦ I x c) :=
    Finset.measurable_fun_sum _ (fun i _ ↦
      (measurable_nativePlateauInputFeature o Q hQ c).comp (measurable_pi_apply i))
  have hJ (c : S) : Measurable (fun x ↦ J x c) :=
    Finset.measurable_fun_sum _ (fun i _ ↦
      (measurable_nativePlateauOutputFeature p Q hQ c).comp (measurable_pi_apply i))
  have hI₁ (x : Fin n → Torus b.side ⊕ Torus M) (c : S) : I x c ≤ n := by
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℕ) := Finset.sum_le_sum (fun i _ ↦ nativePlateauInputFeature_bound o Q (x i) c)
      _ = _ := by simp
  have hJ₁ (x : Fin n → ExchangeFillingChartPoint b.side M M) (c : S) : J x c ≤ n := by
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℕ) := Finset.sum_le_sum (fun i _ ↦ nativePlateauOutputFeature_bound p Q (x i) c)
      _ = _ := by simp
  have hGin : Measurable (exchangeNativePlateauInputTest (ι := Fin n) (M := M) o Q exchangePlateauMultipleTest) :=
    measurable_exchangePlateauMultipleTest I hI
  have hIn : MemLp (fun x : Fin n → Torus b.side ⊕ Torus M ↦
      (exchangeNativePlateauInputTest o Q exchangePlateauMultipleTest x : ℂ)) ∞
      (Measure.pi fun _ : Fin n ↦ localExchangeSumVolume b.side M) := by
    apply memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hGin).aestronglyMeasurable
      ((Fintype.card S : ℝ) * n)
    refine Eventually.of_forall fun x ↦ ?_
    change ‖(exchangePlateauMultipleTest (I x) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (exchangePlateauMultipleTest_nonneg _)]
    exact exchangePlateauMultipleTest_le (I x) n (hI₁ x)
  have h := exchangeFillingCanonicalUpperIdealGibbs_plateau_expectation s M o p hK hL hM hr hrL hrM
    q Q hPlateau exchangePlateauMultipleTest hGin hIn (measurable_exchangePlateauMultipleTest J hJ)
    (fun x ↦ exchangePlateauMultipleTest_nonneg (J x))
    (fun x ↦ exchangePlateauMultipleTest_le (J x) n (hJ₁ x))
  simpa only [exchangeFillingOccupationAuxiliaryPlateauMultipleTest_eq_sum,
    exchangeFillingPhysicalPlateauMultipleTest_eq_sum] using h

end
end BoseEinstein
