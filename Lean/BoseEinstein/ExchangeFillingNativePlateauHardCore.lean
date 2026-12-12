import BoseEinstein.ExchangeFillingNativePlateauPairSupport
import BoseEinstein.LocalExchangeChartPairs

/-! Physical hard-core support on the retained auxiliary plateau. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι]
variable {L M : SideLength}

local notation "Z" => Fin 3 → ℝ

private theorem exchangeNativePlateauPairInputTest_eq_one_iff (o : Torus L) (P : Set Z)
    (B : Z → Z → Prop) (x : ι → Torus L ⊕ Torus M) :
    exchangeNativePlateauInputTest o (exchangePlateauSingleton P) (exchangePlateauPairIndicator B) x = 1 ↔
      ∃ i j : ι, ∃ y z : Torus L, i ≠ j ∧ x i = .inl y ∧ x j = .inl z ∧
        localExchangeLift L o y ∈ P ∧ localExchangeLift L o z ∈ P ∧
        B (localExchangeLift L o y) (localExchangeLift L o z) := by
  let f (y : Torus L) := localExchangeLift L o y
  let F : Torus L ⊕ Torus M → Option Z := Sum.elim (fun y ↦ if f y ∈ P then some (f y) else none) (fun _ ↦ none)
  have hEq (q : Z) (y : Torus L ⊕ Torus M) :
      exchangeNativePlateauPhysicalFeature o (exchangePlateauSingleton P) (.inl y) q =
        if F y = some q then 1 else 0 := by
    rcases y with y | y
    · by_cases hy : f y ∈ P <;>
        simp [F, f, hy, exchangePlateauSingleton, exchangeNativePlateauPhysicalFeature]
    · rfl
  have hS (y : Torus L ⊕ Torus M) (q : Z) :
      F y = some q ↔ ∃ a : Torus L, y = .inl a ∧ f a ∈ P ∧ f a = q := by
    rcases y with y | y
    · by_cases hy : f y ∈ P <;> simp [F, hy]
    · simp [F]
  unfold exchangeNativePlateauInputTest exchangePlateauPairIndicator
  simp only [hEq, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  refine (show exchangePlateauPairPresent B (fun q ↦ ∑ i, if F (x i) = some q then 1 else 0) ↔
    ∃ i j a b, i ≠ j ∧ F (x i) = some a ∧ F (x j) = some b ∧ B a b from by
      convert exchangePlateauPairPresent_iff B (F ∘ x) using 2
      · funext q
        apply Finset.sum_congr rfl
        intro i _
        by_cases hq : F (x i) = some q <;>
          simp only [Function.comp_apply, hq, ite_true, ite_false]
      · rfl).trans ?_
  constructor
  · rintro ⟨i, j, a, b, hij, hi, hj, hB⟩
    obtain ⟨y, hiy, hyP, hya⟩ := (hS (x i) a).mp hi
    obtain ⟨z, hjz, hzP, hzb⟩ := (hS (x j) b).mp hj
    have hPair : B (f y) (f z) := by rw [hya, hzb]; exact hB
    exact ⟨i, j, y, z, hij, hiy, hjz, hyP, hzP, hPair⟩
  · rintro ⟨i, j, y, z, hij, hi, hj, hy, hz, hB⟩
    exact ⟨i, j, f y, f z, hij, (hS (x i) (f y)).mpr ⟨y, hi, hy, rfl⟩,
      (hS (x j) (f z)).mpr ⟨z, hj, hz, rfl⟩, hB⟩

private theorem exchangeNativePlateauPairOutputTest_eq_one_iff (p : Torus M) (P : Set Z)
    (B : Z → Z → Prop) (x : ι → ExchangeFillingChartPoint L M M) :
    exchangeNativePlateauOutputTest p (exchangePlateauSingleton P) (exchangePlateauPairIndicator B) x = 1 ↔
      ∃ i j : ι, ∃ y z : Torus M, i ≠ j ∧ x i = .inl (.inr y) ∧ x j = .inl (.inr z) ∧
        localExchangeLift M p y ∈ P ∧ localExchangeLift M p z ∈ P ∧
        B (localExchangeLift M p y) (localExchangeLift M p z) := by
  let f (y : Torus M) := localExchangeLift M p y
  let F : ExchangeFillingChartPoint L M M → Option Z :=
    Sum.elim (Sum.elim (fun _ ↦ none) (fun y ↦ if f y ∈ P then some (f y) else none)) (fun _ ↦ none)
  have hEq (q : Z) (y : ExchangeFillingChartPoint L M M) :
      exchangeNativePlateauAuxiliaryFeature p (exchangePlateauSingleton P) y q =
        if F y = some q then 1 else 0 := by
    rcases y with (y | y) | y
    · rfl
    · by_cases hy : f y ∈ P <;>
        simp [F, f, hy, exchangePlateauSingleton, exchangeNativePlateauAuxiliaryFeature]
    · rfl
  have hS (y : ExchangeFillingChartPoint L M M) (q : Z) :
      F y = some q ↔ ∃ a : Torus M, y = .inl (.inr a) ∧ f a ∈ P ∧ f a = q := by
    rcases y with (y | y) | y
    · simp [F]
    · by_cases hy : f y ∈ P <;> simp [F, hy]
    · simp [F]
  unfold exchangeNativePlateauOutputTest exchangePlateauPairIndicator
  simp only [hEq, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  refine (show exchangePlateauPairPresent B (fun q ↦ ∑ i, if F (x i) = some q then 1 else 0) ↔
    ∃ i j a b, i ≠ j ∧ F (x i) = some a ∧ F (x j) = some b ∧ B a b from by
      convert exchangePlateauPairPresent_iff B (F ∘ x) using 2
      · funext q
        apply Finset.sum_congr rfl
        intro i _
        by_cases hq : F (x i) = some q <;>
          simp only [Function.comp_apply, hq, ite_true, ite_false]
      · rfl).trans ?_
  constructor
  · rintro ⟨i, j, a, b, hij, hi, hj, hB⟩
    obtain ⟨y, hiy, hyP, hya⟩ := (hS (x i) a).mp hi
    obtain ⟨z, hjz, hzP, hzb⟩ := (hS (x j) b).mp hj
    have hPair : B (f y) (f z) := by rw [hya, hzb]; exact hB
    exact ⟨i, j, y, z, hij, hiy, hjz, hyP, hzP, hPair⟩
  · rintro ⟨i, j, y, z, hij, hi, hj, hy, hz, hB⟩
    exact ⟨i, j, f y, f z, hij, (hS (x i) (f y)).mpr ⟨y, hi, hy, rfl⟩,
      (hS (x j) (f z)).mpr ⟨z, hj, hz, rfl⟩, hB⟩

variable [DecidableEq ι]

local notation "InputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M
local notation "OutputVolume" => Measure.pi fun _ : ι ↦
  exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) (volume : Measure (Torus M))

set_option maxHeartbeats 2500000 in
/-- Physical hard-core exclusion on the original input transfers to all retained
auxiliary pairs on the exchange plateau. -/
theorem exchangeFillingNativeJointRotation_ae_plateauHardCore
    (o : Torus L) (p : Torus M)
    {H a r δ : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val) (hr : 0 < r) (hrδ : r < δ) (hra : r < a)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ) (hθ : ∀ i, Measurable (θ i))
    (hPhysical : ∀ x i y, x i = Sum.inl y → θ i x = 0)
    (φ : Z → ℝ) (hφ : Measurable φ) (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (P : Set Z) (hP : MeasurableSet P) (hPlateau : ∀ z ∈ P, φ z = Real.pi / 2)
    (hInset : P ⊆ localExchangeInset H δ)
    (order : List ι) (hOrder : order.Nodup) (hAll : ∀ i, i ∈ order)
    (u : Lp ℂ 2 InputVolume)
    (hInput : ∀ᵐ x ∂InputVolume, u x = 0 ∨
      ∀ i j : ι, ∀ y z : Torus L, i ≠ j → x i = .inl y → x j = .inl z → a ≤ torusDistance L y z) :
    let R := exchangeFillingNativeJointRotation o p hL hM θ hθ hPhysical φ hφ hSupport order
    ∀ᵐ x ∂OutputVolume, R u x = 0 ∨
      ∀ i j : ι, ∀ y z : Torus M, i ≠ j → x i = .inl (.inr y) → x j = .inl (.inr z) →
        localExchangeLift M p y ∈ P → localExchangeLift M p z ∈ P → r < torusDistance M y z := by
  intro R
  let B (z w : Z) : Prop := torusDistance M (localExchangeProject M p z) (localExchangeProject M p w) ≤ r
  have hB : MeasurableSet {z : Z × Z | B z.1 z.2} :=
    (continuous_torusDistance M).measurable.comp
      (((continuous_localExchangeProject M p).measurable.comp measurable_fst).prodMk
        ((continuous_localExchangeProject M p).measurable.comp measurable_snd)) measurableSet_Iic
  have hIn : ∀ᵐ x ∂InputVolume, u x = 0 ∨
      exchangeNativePlateauInputTest o (exchangePlateauSingleton P) (exchangePlateauPairIndicator B) x = 0 := by
    filter_upwards [hInput] with x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    right
    by_contra hNZ
    have h1 : exchangeNativePlateauInputTest o (exchangePlateauSingleton P) (exchangePlateauPairIndicator B) x = 1 := by
      unfold exchangeNativePlateauInputTest exchangePlateauPairIndicator at hNZ ⊢
      split <;> simp_all
    obtain ⟨i, j, y, z, hij, hi, hj, hy, hz, hClose⟩ := (exchangeNativePlateauPairInputTest_eq_one_iff o P B x).mp h1
    have hAux := (localExchangeProject_torusDistance_le_iff M p hM hrδ (hInset hy)
      (localExchangeInset_subset (hr.trans hrδ) (hInset hz))).mp hClose
    have hPhys := (localExchangeProject_torusDistance_le_iff L o hL hrδ (hInset hy)
      (localExchangeInset_subset (hr.trans hrδ) (hInset hz))).mpr hAux
    rw [localExchangeProject_lift, localExchangeProject_lift] at hPhys
    exact hra.not_ge ((hx i j y z hij hi hj).trans hPhys)
  have h := exchangeFillingNativeJointRotation_ae_plateauPairSupport o p hL hM θ hθ hPhysical φ hφ hSupport
    P hP hPlateau B hB order hOrder hAll u hIn
  filter_upwards [h] with x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  right
  intro i j y z hij hi hj hy hz
  by_contra! hClose
  have hB' : B (localExchangeLift M p y) (localExchangeLift M p z) := by
    unfold B
    rwa [localExchangeProject_lift, localExchangeProject_lift]
  have h1 := (exchangeNativePlateauPairOutputTest_eq_one_iff p P B x).mpr ⟨i, j, y, z, hij, hi, hj, hy, hz, hB'⟩
  exact zero_ne_one (hx.symm.trans h1)

end
end BoseEinstein
