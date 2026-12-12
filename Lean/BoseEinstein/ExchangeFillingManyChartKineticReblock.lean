import BoseEinstein.ExchangeFillingSpeciesDisintegrationWave
import BoseEinstein.ExchangeFillingOccupationArmSplit

/-! Gradient norm and true occupation reblocking for arbitrarily many disjoint species. -/
namespace BoseEinstein

open Filter MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open private exchangeFibresFin exchangeOccupationRepresentative exchangeOccupationRepresentative_spec
  from BoseEinstein.ExchangeFillingFockReblockingWave
open private exchangeAssignment_quasiMeasurePreserving from BoseEinstein.ExchangeFillingSpeciesDisintegrationWave

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] {X : S → Type*}
variable [∀ s, MeasurableSpace (X s)]
variable (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)]

local notation "TaggedVolume" => Measure.pi (fun _ : I ↦ exchangeSpeciesSumMeasure μ)
local notation "TaggedWave" => Lp ℂ 2 TaggedVolume
local notation "Occ" => ExchangeOccupations S (Fintype.card I)
private abbrev OccupationDirection (k : Occ) := (Σ s, Fin (k.val s)) × Fin 3

local instance manyChartKineticReblockFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

/-- Regroup the exact derivative of the labelled wave with the same orbit multiplier
used for the amplitude itself. -/
def exchangeFillingTaggedReblockedDerivative (D : I × Fin 3 → TaggedWave)
    (k : Occ) (q : OccupationDirection k) : ExchangeSectorL2 μ k.val :=
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  (Real.sqrt (Fintype.card (ExchangeOccupationFiber k))) • exchangeGroupSector μ a k ha
    (exchangeFillingAssignmentIsometry μ (D (exchangeFibresFin a k ha q.1, q.2)) a)

omit [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [∀ s, MeasurableSpace (X s)] in
private theorem exchangeAssignmentInjection_relabel_kinetic (a b : I → S) (σ : Equiv.Perm I) (h : b ∘ σ = a)
    (x : ExchangeAssignmentPositions X b) :
    exchangeAssignmentInjection a (exchangeRelabelPositions a b σ h x) = exchangeAssignmentInjection b x ∘ σ := by
  funext j
  have hTag (s t : S) (e : s = t) (y : X s) : (⟨t, e ▸ y⟩ : Σ s, X s) = ⟨s, y⟩ := by subst t; rfl
  exact hTag _ _ (congrFun h j) (x (σ j))

set_option maxHeartbeats 1250000 in
omit [DecidableEq S] in
private theorem exchangeFillingAssignmentIsometry_relabel_derivative
    (D : I × Fin 3 → TaggedWave)
    (hSym : ∀ (σ : Equiv.Perm I) (q : I × Fin 3), ∀ᵐ x ∂TaggedVolume,
      D q (x ∘ σ) = D (σ q.1, q.2) x)
    {a b : I → S} (p : Equiv.Perm I) (hp : b ∘ p = a) (q : I × Fin 3) :
    exchangeRelabelL2 μ a b p hp (exchangeFillingAssignmentIsometry μ (D q) a) =
      exchangeFillingAssignmentIsometry μ (D (p q.1, q.2)) b := by
  let e := exchangeRelabelPositions (X := X) a b p hp
  let hE := measurePreserving_exchangeRelabelPositions μ a b p hp
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (exchangeFillingAssignmentIsometry μ (D q) a) hE,
    hE.quasiMeasurePreserving.ae (exchangeFillingAssignmentIsometry_ae μ (D q) a),
    exchangeFillingAssignmentIsometry_ae μ (D (p q.1, q.2)) b,
    (exchangeAssignment_quasiMeasurePreserving μ b).ae (hSym p q)] with x hR hA hB hS
  change exchangeRelabelL2 μ a b p hp (exchangeFillingAssignmentIsometry μ (D q) a) x =
    exchangeFillingAssignmentIsometry μ (D (p q.1, q.2)) b x
  calc
    _ = exchangeFillingAssignmentIsometry μ (D q) a (e x) := hR
    _ = D q (exchangeAssignmentInjection a (e x)) := hA
    _ = D (p q.1, q.2) (exchangeAssignmentInjection b x) :=
      (congrArg (D q) (exchangeAssignmentInjection_relabel_kinetic a b p hp x)).trans hS
    _ = _ := hB.symm

private theorem sum_sq_assignmentDerivative_eq_of_occupation (D : I × Fin 3 → TaggedWave)
    (hSym : ∀ (σ : Equiv.Perm I) (q : I × Fin 3), ∀ᵐ x ∂TaggedVolume,
      D q (x ∘ σ) = D (σ q.1, q.2) x)
    {a b : I → S} (h : exchangeOccupation a = exchangeOccupation b) :
    (∑ q, ‖exchangeFillingAssignmentIsometry μ (D q) a‖ ^ 2) =
      ∑ q, ‖exchangeFillingAssignmentIsometry μ (D q) b‖ ^ 2 := by
  obtain ⟨p, hp⟩ := exchangeOccupation_eq_iff.1 h.symm
  have hEq (q : I × Fin 3) : ‖exchangeFillingAssignmentIsometry μ (D q) a‖ =
      ‖exchangeFillingAssignmentIsometry μ (D (p q.1, q.2)) b‖ := by
    rw [← exchangeFillingAssignmentIsometry_relabel_derivative μ D hSym p hp q, LinearIsometry.norm_map]
  simp_rw [hEq]
  exact Equiv.sum_comp (p.prodCongr (Equiv.refl (Fin 3)))
    (fun q ↦ ‖exchangeFillingAssignmentIsometry μ (D q) b‖ ^ 2)

set_option maxHeartbeats 1500000 in
/-- All occupation sectors of a label-equivariant derivative together keep
the exact full kinetic norm in the original tagged coordinates. -/
theorem sum_norm_sq_exchangeFillingTaggedReblockedDerivative (D : I × Fin 3 → TaggedWave)
    (hSym : ∀ (σ : Equiv.Perm I) (q : I × Fin 3), ∀ᵐ x ∂TaggedVolume,
      D q (x ∘ σ) = D (σ q.1, q.2) x) :
    (∑ k : Occ, ∑ q : OccupationDirection k, ‖exchangeFillingTaggedReblockedDerivative μ D k q‖ ^ 2) = ∑ q, ‖D q‖ ^ 2 := by
  let P (a : I → S) := ∑ q, ‖exchangeFillingAssignmentIsometry μ (D q) a‖ ^ 2
  have hSector (k : Occ) : (∑ q : OccupationDirection k, ‖exchangeFillingTaggedReblockedDerivative μ D k q‖ ^ 2) =
      ∑ a : ExchangeOccupationFiber k, P a.val := by
    let a := exchangeOccupationRepresentative k
    let ha := exchangeOccupationRepresentative_spec k
    have hEq (b : ExchangeOccupationFiber k) : P b.val = P a :=
      sum_sq_assignmentDerivative_eq_of_occupation μ D hSym (b.property.trans ha.symm)
    simp_rw [hEq]
    unfold exchangeFillingTaggedReblockedDerivative
    simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), LinearIsometry.norm_map, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ]
    congr 1
    exact Equiv.sum_comp ((exchangeFibresFin a k ha).prodCongr (Equiv.refl (Fin 3)))
      (fun q ↦ ‖exchangeFillingAssignmentIsometry μ (D q) a‖ ^ 2)
  simp_rw [hSector]
  have hFlat : (∑ k : Occ, ∑ a : ExchangeOccupationFiber k, P a.val) = ∑ a : I → S, P a := by
    let e := Equiv.sigmaFiberEquiv (exchangeOccupation (I := I) (S := S))
    calc
      _ = ∑ z, P (e z) := (Fintype.sum_sigma (fun z ↦ P (e z))).symm
      _ = _ := Equiv.sum_comp e P
  rw [hFlat]
  unfold P
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  have hn := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (exchangeFillingAssignmentIsometry μ (D q))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype, LinearIsometry.norm_map] at hn
  exact hn.symm

end
end BoseEinstein
