import BoseEinstein.ExchangeFillingNativeManyChartSwap
import BoseEinstein.ExchangeFillingNativeManyChartLabelled

/-! Native stay and transfer probabilities of a simultaneous family of disjoint rotations. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section

open private coefficient destination partner physicalAngle auxiliaryAngle sineCoefficient cosineChange
  from BoseEinstein.ExchangeFillingNativeManyChartLabelled

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M

omit [Fintype C] [DecidableEq C] in
private theorem physicalAngle_zero_of_outside (c : C) {x : Torus L}
    (hx : x ∉ localExchangeCell L (F.physicalOrigin c) (F.H c)) : physicalAngle F c x = 0 := by
  by_contra h
  exact hx (localExchangeInset_subset (F.margin_pos c) (F.support_angle c h))

omit [Fintype C] [DecidableEq C] in
private theorem auxiliaryAngle_zero_of_outside (c : C) {x : Torus M}
    (hx : x ∉ localExchangeCell M (F.auxiliaryOrigin c) (F.H c)) : auxiliaryAngle F c x = 0 := by
  by_contra h
  exact hx (localExchangeInset_subset (F.margin_pos c) (F.support_angle c h))

/-- Every nonzero transfer uses the actual measure-preserving chart swap. -/
theorem destination_eq_chartSwap_of_coefficient_ne {c : C} {x : Point}
    (hx : coefficient F (some c) x ≠ 0) : destination F (some c) x = F.chartSwap c x := by
  classical
  rcases x with (x | ⟨d, z, x⟩)
  · have hCell : x ∈ localExchangeCell L (F.physicalOrigin c) (F.H c) := by
      by_contra h
      exact hx (by simp [coefficient, sineCoefficient, F.physicalAngle_zero_of_outside c h])
    simp [chartSwap, destination, partner, hCell]
  · cases z
    · by_cases hdc : d = c
      · subst d
        have hCell : x ∈ localExchangeCell M (F.auxiliaryOrigin c) (F.H c) := by
          by_contra h
          exact hx (by simp [coefficient, sineCoefficient, F.auxiliaryAngle_zero_of_outside c h])
        simp [chartSwap, destination, partner, hCell]
      · exact (hx (by simp [coefficient, sineCoefficient, hdc])).elim
    · exact (hx (by simp [coefficient, sineCoefficient])).elim

set_option maxHeartbeats 900000 in
/-- Taking the swap changes only the sign of the signed transfer coefficient. -/
theorem coefficient_chartSwap_eq_neg (c : C) (x : Point) :
    coefficient F (some c) (F.chartSwap c x) = -coefficient F (some c) x := by
  classical
  rcases x with (x | ⟨d, z, x⟩)
  · by_cases hx : x ∈ localExchangeCell L (F.physicalOrigin c) (F.H c)
    · have he : auxiliaryAngle F c (localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c) x) =
          physicalAngle F c x := by
        change F.angle c (localExchangeLift M (F.auxiliaryOrigin c)
          (localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c) x)) =
          F.angle c (localExchangeLift L (F.physicalOrigin c) x)
        rw [localExchangeLift_transport L M _ _ (F.auxiliaryFits c) hx]
      simp [chartSwap, coefficient, sineCoefficient, hx, he]
    · simp [chartSwap, coefficient, sineCoefficient, hx, F.physicalAngle_zero_of_outside c hx]
  · cases z
    · by_cases hdc : d = c
      · subst d
        by_cases hx : x ∈ localExchangeCell M (F.auxiliaryOrigin c) (F.H c)
        · have he : physicalAngle F c (localExchangeTransport M L (F.auxiliaryOrigin c) (F.physicalOrigin c) x) =
              auxiliaryAngle F c x := by
            change F.angle c (localExchangeLift L (F.physicalOrigin c)
              (localExchangeTransport M L (F.auxiliaryOrigin c) (F.physicalOrigin c) x)) =
              F.angle c (localExchangeLift M (F.auxiliaryOrigin c) x)
            rw [localExchangeLift_transport M L _ _ (F.physicalFits c) hx]
          simp [chartSwap, coefficient, sineCoefficient, hx, he]
        · simp [chartSwap, coefficient, sineCoefficient, hx, F.auxiliaryAngle_zero_of_outside c hx]
      · simp [chartSwap, coefficient, sineCoefficient, hdc]
    · simp [chartSwap, coefficient, sineCoefficient]

set_option maxHeartbeats 1200000 in
/-- The full list of outgoing one-particle probabilities sums to one,
including unrotated and discarded positions. -/
theorem sum_norm_sq_coefficient (x : Point) : ∑ k : Option C, ‖coefficient F k x‖ ^ 2 = 1 := by
  classical
  have hTrig (r : ℝ) : ‖1 + ((Real.cos r - 1 : ℝ) : ℂ)‖ ^ 2 + ‖(Real.sin r : ℂ)‖ ^ 2 = 1 := by
    have hC : 1 + ((Real.cos r - 1 : ℝ) : ℂ) = (Real.cos r : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hC, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq r
  rw [Fintype.sum_option]
  rcases x with (x | ⟨c, d, x⟩)
  · by_cases hEx : ∃ c, x ∈ localExchangeCell L (F.physicalOrigin c) (F.H c)
    · obtain ⟨c, hc⟩ := hEx
      have hOff (e : C) (he : e ≠ c) : physicalAngle F e x = 0 :=
        F.physicalAngle_zero_of_outside e (Set.disjoint_left.mp (F.physicalDisjoint he.symm) hc)
      have hC : (∑ e, cosineChange F e (Sum.inl x : Point)) = cosineChange F c (Sum.inl x) := by
        rw [Finset.sum_eq_single c]
        · intro e _ he
          simp [cosineChange, hOff e he]
        · simp
      have hS : (∑ e, ‖coefficient F (some e) (Sum.inl x : Point)‖ ^ 2) = ‖coefficient F (some c) (Sum.inl x)‖ ^ 2 := by
        rw [Finset.sum_eq_single c]
        · intro e _ he
          simp [coefficient, sineCoefficient, hOff e he]
        · simp
      change ‖1 + (∑ e, cosineChange F e (Sum.inl x : Point))‖ ^ 2 + _ = _
      rw [hC, hS]
      exact hTrig (physicalAngle F c x)
    · have hOff (e : C) : physicalAngle F e x = 0 := F.physicalAngle_zero_of_outside e (fun h ↦ hEx ⟨e, h⟩)
      simp [coefficient, cosineChange, sineCoefficient, hOff]
  · cases d
    · have hC : (∑ e, cosineChange F e (Sum.inr (c, false, x) : Point)) = cosineChange F c (.inr (c, false, x)) := by
        rw [Finset.sum_eq_single c]
        · intro e _ he
          simp [cosineChange, he.symm]
        · simp
      have hS : (∑ e, ‖coefficient F (some e) (Sum.inr (c, false, x) : Point)‖ ^ 2) =
          ‖coefficient F (some c) (Sum.inr (c, false, x))‖ ^ 2 := by
        rw [Finset.sum_eq_single c]
        · intro e _ he
          simp [coefficient, sineCoefficient, he.symm]
        · simp
      change ‖1 + (∑ e, cosineChange F e (Sum.inr (c, false, x) : Point))‖ ^ 2 + _ = _
      rw [hC, hS]
      simpa only [cosineChange, coefficient, sineCoefficient, Sum.elim_inr, true_and, ite_eq_left rfl,
        norm_neg, and_self, ite_true] using hTrig (auxiliaryAngle F c x)
    · simp [coefficient, cosineChange, sineCoefficient]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
