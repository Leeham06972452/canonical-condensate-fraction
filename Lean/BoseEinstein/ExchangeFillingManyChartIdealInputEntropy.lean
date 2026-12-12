import BoseEinstein.ExchangeFillingManyChartIdealGibbsInput
import BoseEinstein.ExchangeFillingIdealInputFreeEnergy

/-! Exact entropy of the original canonical and massive ideal input law. -/
namespace BoseEinstein

open scoped BigOperators Classical
noncomputable section

variable {C : Type*} [Fintype C] {b : Box} {v : Interaction}

private def ManyChartIdealFactorIndex (s : SectorSpectralTrial b v) : Option C → Type
  | none => s.Index
  | some _ => ℕ × ExcitedOccupation

private def manyChartIdealFactorEquiv (s : SectorSpectralTrial b v) :
    ManyChartIdealInputLabel s C ≃ (∀ c : Option C, ManyChartIdealFactorIndex s c) where
  toFun x
    | none => x.1
    | some c => x.2 c
  invFun x := (x none, fun c ↦ x (some c))
  left_inv := by rintro ⟨x, y⟩; rfl
  right_inv x := funext fun c ↦ by cases c <;> rfl

set_option maxHeartbeats 950000 in
/-- The actual product law contributes exactly its original canonical entropy
and one original massive ideal entropy for every independent auxiliary torus. -/
theorem hasSum_manyChartIdealInputEntropy (s : SectorSpectralTrial b v) (M : SideLength)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    HasSum (fun a : ManyChartIdealInputLabel s C ↦ Real.negMulLog (manyChartIdealInputWeight s M β u a))
      (s.entropy + Fintype.card C * ∑' x, Real.negMulLog (displacedThermalWeight M β u x)) := by
  let T : Temperature := ⟨β⁻¹, inv_pos.mpr hβ⟩
  let q (c : Option C) : ManyChartIdealFactorIndex s c → ℝ := match c with
    | none => s.weight
    | some _ => displacedThermalWeight M β u
  have hq (i : Option C) (a : ManyChartIdealFactorIndex s i) : 0 ≤ q i a := by
    cases i with
    | none => exact s.weight_nonneg a
    | some c => exact (displacedThermalWeight_pos M β u a).le
  have hW (i : Option C) : HasSum (q i) 1 := by
    cases i with
    | none => exact s.weight_sum
    | some c => exact displacedThermalWeight_hasSum M hβ hu
  have hS (i : Option C) : Summable (fun a ↦ Real.negMulLog (q i a)) := by
    cases i with
    | none => exact (s.canonicalFreeEnergy_le T).2.1
    | some c =>
      change Summable (fun a : ℕ × ExcitedOccupation ↦ Real.negMulLog (displacedThermalWeight M β u a))
      simpa only [Real.negMulLog, neg_mul] using (idealExchangeInputFreeEnergy_eq M hβ hu).2.2.1
  let e := manyChartIdealFactorEquiv (C := C) s
  have h := hasSum_exchangeFillingFiniteProductEntropy q hq hW hS
  have hTotal : (∑ i, ∑' a, Real.negMulLog (q i a)) =
      s.entropy + Fintype.card C * ∑' x, Real.negMulLog (displacedThermalWeight M β u x) := by
    rw [Fintype.sum_option]
    change s.entropy + ∑ _ : C, (∑' x, Real.negMulLog (displacedThermalWeight M β u x)) = _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hTotal]
  refine (e.hasSum_iff.mpr h).congr_fun fun x ↦ ?_
  change Real.negMulLog (manyChartIdealInputWeight s M β u x) = Real.negMulLog (∏ i, q i (e x i))
  rw [Fintype.prod_option]
  rfl

end
end BoseEinstein
