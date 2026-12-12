import BoseEinstein.ExchangeFillingManyChartOccupationBasis

/-! Isometric inclusion of the simultaneous bosonic occupations in their common basis space. -/
namespace BoseEinstein

open MeasureTheory
open scoped BigOperators Classical ENNReal
noncomputable section

variable {S : Type*} [Fintype S] {X : S → Type*} [∀ s, MeasurableSpace (X s)]
variable (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)]

private abbrev occupationAtTotal (S : Type*) [Fintype S] (n : ℕ) :=
  ExchangeOccupations S (Fintype.card (Fin n))

private def occupationsAllTotalsEquiv (S : Type*) [Fintype S] : (Σ n, occupationAtTotal S n) ≃ (S → ℕ) where
  toFun z := z.2.val
  invFun k := ⟨∑ s, k s, ⟨k, (Fintype.card_fin _).symm⟩⟩
  left_inv := by
    rintro ⟨n, k⟩
    have hTotal : (∑ s, k.val s) = n := k.property.trans (Fintype.card_fin n)
    apply Sigma.ext
    · exact hTotal
    · let j : occupationAtTotal S (∑ s, k.val s) := ⟨k.val, (Fintype.card_fin _).symm⟩
      change HEq j k
      have hP (x : S → ℕ) : (∑ s, x s) = Fintype.card (Fin (∑ s, k.val s)) ↔
          (∑ s, x s) = Fintype.card (Fin n) := by rw [hTotal]
      exact (Subtype.heq_iff_coe_eq hP).2 rfl
  right_inv _ := rfl

private def exchangeFillingOccupationAmbientComponent (ψ : ExchangeOccupationFock μ) (k : S → ℕ) :
    ExchangeSectorL2 μ k := by
  let a := (occupationsAllTotalsEquiv S).symm k
  exact (ψ a.1 a.2).val

private theorem hasSum_exchangeFillingLpNorm {A : Type*} {H : A → Type*} [∀ a, NormedAddCommGroup (H a)]
    (u : lp H 2) : HasSum (fun a ↦ ‖u a‖ ^ 2) (‖u‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u

set_option maxHeartbeats 400000 in
private theorem hasSum_exchangeFillingOccupationAmbientComponent (ψ : ExchangeOccupationFock μ) :
    HasSum (fun k ↦ ‖exchangeFillingOccupationAmbientComponent μ ψ k‖ ^ 2) (‖ψ‖ ^ 2) := by
  let f (z : Σ n, occupationAtTotal S n) := ‖ψ z.1 z.2‖ ^ 2
  have hRow (n : ℕ) : HasSum (fun k ↦ f ⟨n, k⟩) (‖ψ n‖ ^ 2) :=
    hasSum_exchangeFillingLpNorm (A := occupationAtTotal S n)
      (H := fun k ↦ exchangeBosonicSector μ k.val) (ψ n)
  have hOuter : HasSum (fun n : ℕ ↦ ‖ψ n‖ ^ 2) (‖ψ‖ ^ 2) :=
    hasSum_exchangeFillingLpNorm (H := fun n : ℕ ↦ ExchangeOccupationHilbertSum (I := Fin n) μ) ψ
  have hS : Summable f := (summable_sigma_of_nonneg (f := f) (fun z ↦ sq_nonneg ‖ψ z.1 z.2‖)).2
    ⟨fun n ↦ (hRow n).summable, hOuter.summable.congr (fun n ↦ (hRow n).tsum_eq.symm)⟩
  have h : HasSum f (‖ψ‖ ^ 2) := hOuter.sigma_of_hasSum hRow hS
  let e := occupationsAllTotalsEquiv S
  have hReindex := e.symm.hasSum_iff.mpr h
  exact hReindex.congr_fun fun _ ↦ rfl

private def exchangeFillingOccupationAmbientWave (ψ : ExchangeOccupationFock μ) :
    ExchangeFillingOccupationAmbient μ :=
  ⟨exchangeFillingOccupationAmbientComponent μ ψ, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (hasSum_exchangeFillingOccupationAmbientComponent μ ψ).summable)⟩

set_option maxHeartbeats 1000000 in
/-- Embed every total-number block of the actual simultaneous bosonic
occupation wave, keeping its sector wave and its full probability norm. -/
def exchangeFillingOccupationFockToAmbient : ExchangeOccupationFock μ →ₗᵢ[ℂ] ExchangeFillingOccupationAmbient μ where
  toLinearMap :=
    { toFun := exchangeFillingOccupationAmbientWave μ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' := by
    intro ψ
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    change ‖exchangeFillingOccupationAmbientWave μ ψ‖ ^ 2 = ‖ψ‖ ^ 2
    exact (hasSum_exchangeFillingLpNorm (exchangeFillingOccupationAmbientWave μ ψ)).unique
      (hasSum_exchangeFillingOccupationAmbientComponent μ ψ)

/-- The ambient wave at a prescribed occupation is exactly the original
bosonic sector reblock, with no loss of phase or mass. -/
theorem exchangeFillingOccupationFockToAmbient_apply (ψ : ExchangeOccupationFock μ) (k : S → ℕ) :
    exchangeFillingOccupationFockToAmbient μ ψ k =
      (ψ (∑ s, k s) ⟨k, (Fintype.card_fin _).symm⟩).val := rfl

end
end BoseEinstein
