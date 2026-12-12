import BoseEinstein.ExchangeFillingNativeGroupedKinetic

/-! The true occupation reblocking preserves the total native kinetic mass. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

open private exchangeFibresFin exchangeOccupationRepresentative exchangeOccupationRepresentative_spec
  from BoseEinstein.ExchangeFillingFockReblockingWave
open private measurePreserving_exchangeFillingNativeOfTagged_pi from BoseEinstein.ExchangeFillingNativeOccupationWave
open private exchangeAssignment_quasiMeasurePreserving from BoseEinstein.ExchangeFillingSpeciesDisintegrationWave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (L M : SideLength)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "SpeciesVolume" => exchangeFillingOutputSpeciesVolume L M
local notation "Tori" => exchangeFillingOutputTorus L M
local notation "pointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
  (volume : Measure (Torus M))
local notation "nativeVolume" => Measure.pi fun _ : ι ↦ pointVolume
local notation "NativeWave" => Lp ℂ 2 nativeVolume
local notation "Occupations" => ExchangeOccupations (Option Bool) (Fintype.card ι)

local instance : Fintype Occupations := Fintype.ofFinite _

/-- The derivative of an occupation-sector amplitude has the same
square-root orbit multiplier as the wave itself. -/
def exchangeFillingNativeReblockedDerivative (D : ι × Fin 3 → NativeWave)
    (k : Occupations) (q : (Σ s, Fin (k.val s)) × Fin 3) : ExchangeSectorL2 SpeciesVolume k.val :=
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  (Real.sqrt (Fintype.card (ExchangeOccupationFiber k))) •
    exchangeFillingNativeGroupAssignment L M a k ha (D (exchangeFibresFin a k ha q.1, q.2))

private theorem exchangeFillingNativeAssignmentRestriction_relabel_deriv
    (D : ι × Fin 3 → NativeWave)
    (hSym : ∀ (p : Equiv.Perm ι) (q : ι × Fin 3), ∀ᵐ x ∂nativeVolume,
      D q (x ∘ p) = D (p q.1, q.2) x)
    {a b : ι → Option Bool} (p : Equiv.Perm ι) (hp : b ∘ p = a) (q : ι × Fin 3) :
    exchangeRelabelL2 SpeciesVolume a b p hp (exchangeFillingNativeAssignmentRestriction L M (D q) a) =
      exchangeFillingNativeAssignmentRestriction L M (D (p q.1, q.2)) b := by
  let e := exchangeRelabelPositions (X := Tori) a b p hp
  let hE := measurePreserving_exchangeRelabelPositions SpeciesVolume a b p hp
  have hEmbed (x : ExchangeAssignmentPositions Tori b) : exchangeFillingNativeAssignmentEmbed L M a (e x) =
      exchangeFillingNativeAssignmentEmbed L M b x ∘ p := by
    funext i
    apply congrArg (exchangeFillingNativeOfTagged L M)
    have hi : b (p i) = a i := congrFun hp i
    change Sigma.mk (a i) (hi ▸ x (p i)) = Sigma.mk (b (p i)) (x (p i))
    exact Sigma.ext hi.symm (by rw [eqRec_eq_cast]; exact cast_heq _ _)
  have hEmeas : Measure.QuasiMeasurePreserving (exchangeFillingNativeAssignmentEmbed L M b)
      (Measure.pi fun i ↦ SpeciesVolume (b i)) nativeVolume := by
    exact (measurePreserving_exchangeFillingNativeOfTagged_pi L M).quasiMeasurePreserving.comp
      (exchangeAssignment_quasiMeasurePreserving SpeciesVolume b)
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (exchangeFillingNativeAssignmentRestriction L M (D q) a) hE,
    hE.quasiMeasurePreserving.ae (exchangeFillingNativeAssignmentRestriction_ae L M (D q) a),
    exchangeFillingNativeAssignmentRestriction_ae L M (D (p q.1, q.2)) b, hEmeas.ae (hSym p q)]
    with x hR hA hB hS
  change exchangeRelabelL2 SpeciesVolume a b p hp (exchangeFillingNativeAssignmentRestriction L M (D q) a) x =
    exchangeFillingNativeAssignmentRestriction L M (D (p q.1, q.2)) b x
  calc
    _ = exchangeFillingNativeAssignmentRestriction L M (D q) a (e x) := hR
    _ = D q (exchangeFillingNativeAssignmentEmbed L M a (e x)) := hA
    _ = D (p q.1, q.2) (exchangeFillingNativeAssignmentEmbed L M b x) := (congrArg (D q) (hEmbed x)).trans hS
    _ = _ := hB.symm

private theorem sum_sq_nativeAssignment_kinetic_eq_of_occupation
    (D : ι × Fin 3 → NativeWave)
    (hSym : ∀ (p : Equiv.Perm ι) (q : ι × Fin 3), ∀ᵐ x ∂nativeVolume,
      D q (x ∘ p) = D (p q.1, q.2) x)
    {a b : ι → Option Bool} (h : exchangeOccupation a = exchangeOccupation b) :
    (∑ q, ‖exchangeFillingNativeAssignmentRestriction L M (D q) a‖ ^ 2) =
      ∑ q, ‖exchangeFillingNativeAssignmentRestriction L M (D q) b‖ ^ 2 := by
  obtain ⟨p, hp⟩ := exchangeOccupation_eq_iff.1 h.symm
  have hEq (q : ι × Fin 3) : ‖exchangeFillingNativeAssignmentRestriction L M (D q) a‖ =
      ‖exchangeFillingNativeAssignmentRestriction L M (D (p q.1, q.2)) b‖ := by
    rw [← exchangeFillingNativeAssignmentRestriction_relabel_deriv L M D hSym p hp q, LinearIsometry.norm_map]
  simp_rw [hEq]
  exact Equiv.sum_comp (p.prodCongr (Equiv.refl (Fin 3)))
    (fun q ↦ ‖exchangeFillingNativeAssignmentRestriction L M (D q) b‖ ^ 2)

set_option maxHeartbeats 1300000 in
/-- Label equivariant derivatives disintegrate into actual occupation
sectors, preserving the full output kinetic energy. -/
theorem sum_norm_sq_exchangeFillingNativeReblockedDerivative
    (D : ι × Fin 3 → NativeWave)
    (hSym : ∀ (p : Equiv.Perm ι) (q : ι × Fin 3), ∀ᵐ x ∂nativeVolume,
      D q (x ∘ p) = D (p q.1, q.2) x) :
    (∑ k : Occupations, ∑ q : (Σ s, Fin (k.val s)) × Fin 3,
        ‖exchangeFillingNativeReblockedDerivative L M D k q‖ ^ 2) = ∑ q, ‖D q‖ ^ 2 := by
  let P (a : ι → Option Bool) := ∑ q, ‖exchangeFillingNativeAssignmentRestriction L M (D q) a‖ ^ 2
  have hSector (k : Occupations) : (∑ q : (Σ s, Fin (k.val s)) × Fin 3,
      ‖exchangeFillingNativeReblockedDerivative L M D k q‖ ^ 2) = ∑ a : ExchangeOccupationFiber k, P a.val := by
    let a := exchangeOccupationRepresentative k
    let ha := exchangeOccupationRepresentative_spec k
    have hEq (b : ExchangeOccupationFiber k) : P b.val = P a :=
      sum_sq_nativeAssignment_kinetic_eq_of_occupation L M D hSym (b.property.trans ha.symm)
    simp_rw [hEq]
    unfold exchangeFillingNativeReblockedDerivative
    simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    congr 1
    exact sum_exchangeFillingNativeGroupAssignment_kinetic L M a k ha D
  simp_rw [hSector]
  have hFlat : (∑ k : Occupations, ∑ a : ExchangeOccupationFiber k, P a.val) = ∑ a : ι → Option Bool, P a := by
    let e := Equiv.sigmaFiberEquiv (exchangeOccupation (I := ι) (S := Option Bool))
    calc
      _ = ∑ z, P (e z) := (Fintype.sum_sigma (fun z ↦ P (e z))).symm
      _ = _ := Equiv.sum_comp e P
  rw [hFlat]
  unfold P
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ sum_norm_sq_exchangeFillingNativeAssignmentRestriction L M (D q)

end
end BoseEinstein
