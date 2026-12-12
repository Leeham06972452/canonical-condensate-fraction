import BoseEinstein.ExchangeFillingFockReblockingWave
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Covariant position tests through the native occupation reblocking. -/

namespace BoseEinstein
open MeasureTheory Filter Set
open scoped ENNReal

open private exchangeOccupationRepresentative exchangeOccupationRepresentative_spec exchangeReblockComponent
  from BoseEinstein.ExchangeFillingFockReblockingWave

noncomputable section

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
variable {X : S → Type*} [∀ s, MeasurableSpace (X s)]
variable (μ : ∀ s, Measure (X s)) [∀ s, SigmaFinite (μ s)]

local instance (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _
local instance (k : ExchangeOccupations S (Fintype.card ι)) : Fintype (ExchangeOccupationFiber k) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2200000 in
/-- Occupation reblocking preserves the expectation of a covariant simultaneous
position test, including its multinomial weight in each species sector. -/
theorem exchangeBosonicReblock_positionTest_expectation
    (u : exchangeBosonicLabelled (I := ι) μ)
    (c : ∀ a : ι → S, ExchangeAssignmentPositions X a → ℝ) (hc : ∀ a, Measurable (c a))
    (d : ∀ k : ExchangeOccupations S (Fintype.card ι), ExchangeSectorPositions X k.val → ℝ)
    (hRel : ∀ (a b : ι → S) (p : Equiv.Perm ι) (hp : b ∘ p = a) x,
      c a (exchangeRelabelPositions a b p hp x) = c b x)
    (hGroup : ∀ (a : ι → S) (k : ExchangeOccupations S (Fintype.card ι)) (ha : exchangeOccupation a = k) x,
      c a (exchangeJoinSector a k ha x) = d k x) :
    (∑ k : ExchangeOccupations S (Fintype.card ι), ∫ x, d k x * ‖(exchangeBosonicReblock μ u k).val x‖ ^ 2
      ∂exchangeSectorMeasure μ k.val) =
      ∑ a : ι → S, ∫ x, c a x * ‖u.val a x‖ ^ 2 ∂(Measure.pi (fun i ↦ μ (a i))) := by
  let w (a : ι → S) := ∫ x, c a x * ‖u.val a x‖ ^ 2 ∂(Measure.pi (fun i ↦ μ (a i)))
  have hMeas (a : ι → S) : Measurable (fun x ↦ c a x * ‖u.val a x‖ ^ 2) :=
    (hc a).mul (((Lp.stronglyMeasurable (u.val a)).measurable.norm).pow_const 2)
  have hSame (a b : ι → S) (h : exchangeOccupation a = exchangeOccupation b) : w a = w b := by
    obtain ⟨p, hp⟩ := exchangeOccupation_eq_iff.1 h.symm
    let F := exchangeRelabelPositions (X := X) a b p hp
    have hm := measurePreserving_exchangeRelabelPositions μ a b p hp
    have he : exchangeRelabelL2 μ a b p hp (u.val a) = u.val b := u.property a b p hp
    have huv := Lp.coeFn_compMeasurePreserving (u.val a) hm
    change exchangeRelabelL2 μ a b p hp (u.val a) =ᵐ[_] (fun x ↦ u.val a (F x)) at huv
    rw [he] at huv
    calc
      _ = ∫ x, c a (F x) * ‖u.val a (F x)‖ ^ 2 ∂(Measure.pi (fun i ↦ μ (b i))) := by
        have hMeasure := congrArg (fun ν : Measure (ExchangeAssignmentPositions X a) ↦
          ∫ x, c a x * ‖u.val a x‖ ^ 2 ∂ν) hm.map_eq
        exact hMeasure.symm.trans (integral_map hm.measurable.aemeasurable (hMeas a).aestronglyMeasurable)
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [huv] with x hx
        rw [hRel a b p hp x, ← hx]
  have hComponent (k : ExchangeOccupations S (Fintype.card ι)) :
      (∫ x, d k x * ‖(exchangeBosonicReblock μ u k).val x‖ ^ 2 ∂exchangeSectorMeasure μ k.val) =
        ∑ a : ExchangeOccupationFiber k, w a.val := by
    let a := exchangeOccupationRepresentative k
    let ha := exchangeOccupationRepresentative_spec k
    let F := exchangeJoinSector (X := X) a k ha
    let n := Fintype.card (ExchangeOccupationFiber k)
    let z := exchangeGroupSector μ a k ha (u.val a)
    have hm := measurePreserving_exchangeJoinSector μ a k ha
    have hz := Lp.coeFn_compMeasurePreserving (u.val a) hm
    change z =ᵐ[_] (fun x ↦ u.val a (F x)) at hz
    have hA := Lp.coeFn_smul ((Real.sqrt (n : ℝ) : ℂ)) z
    calc
      _ = ∫ x, (n : ℝ) * (c a (F x) * ‖u.val a (F x)‖ ^ 2) ∂exchangeSectorMeasure μ k.val := by
        apply integral_congr_ae
        filter_upwards [hA, hz] with x hx hz'
        change d k x * ‖((Real.sqrt (n : ℝ) : ℂ) • z) x‖ ^ 2 = _
        rw [hx, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hz', ← hGroup a k ha x]
        exact mul_left_comm _ _ _
      _ = (n : ℝ) * w a := by
        rw [integral_const_mul]
        congr 1
        have hMeasure := congrArg (fun ν : Measure (ExchangeAssignmentPositions X a) ↦
          ∫ x, c a x * ‖u.val a x‖ ^ 2 ∂ν) hm.map_eq
        exact (integral_map hm.measurable.aemeasurable (hMeas a).aestronglyMeasurable).symm.trans hMeasure
      _ = _ := by
        rw [show (∑ x : ExchangeOccupationFiber k, w x.val) = ∑ _ : ExchangeOccupationFiber k, w a from
          Finset.sum_congr rfl fun x _ ↦ hSame x.val a (x.property.trans ha.symm)]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
  simp_rw [hComponent]
  let e := Equiv.sigmaFiberEquiv (exchangeOccupation (I := ι) (S := S))
  calc
    _ = ∑ x, w (e x) := (Fintype.sum_sigma (fun x ↦ w (e x))).symm
    _ = _ := e.sum_comp w

end
end BoseEinstein
