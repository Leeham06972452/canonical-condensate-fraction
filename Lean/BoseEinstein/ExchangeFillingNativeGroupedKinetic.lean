import BoseEinstein.ExchangeFillingNativeAssignmentKinetic

/-! Regrouped kinetic derivatives of each physical, auxiliary and discarded output. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal BigOperators Topology
noncomputable section

open private exchangeFibresFin exchangeFibresFin_species exchangeJoinSector_apply_equiv
  from BoseEinstein.ExchangeFillingFockReblockingWave
open private exchangeFillingNativeAssignmentEmbed_update from BoseEinstein.ExchangeFillingNativeAssignmentKinetic
open private measurePreserving_exchangeFillingNativeOfTagged_pi from BoseEinstein.ExchangeFillingNativeOccupationWave
open private exchangeAssignment_quasiMeasurePreserving from BoseEinstein.ExchangeFillingSpeciesDisintegrationWave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (L M : SideLength)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "Tori" => exchangeFillingOutputTorus L M
local notation "SpeciesVolume" => exchangeFillingOutputSpeciesVolume L M
local notation "pointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
  (volume : Measure (Torus M))
local notation "nativeVolume" => Measure.pi fun _ : ι ↦ pointVolume
local notation "NativeWave" => Lp ℂ 2 nativeVolume

/-- Restrict the native output to one assignment and group together the
particle coordinates in each of its three actual species. -/
def exchangeFillingNativeGroupAssignment (a : ι → Option Bool)
    (k : ExchangeOccupations (Option Bool) (Fintype.card ι)) (ha : exchangeOccupation a = k) :
    NativeWave →L[ℂ] ExchangeSectorL2 SpeciesVolume k.val :=
  (exchangeGroupSector SpeciesVolume a k ha).toContinuousLinearMap.comp
    ((lp.evalCLM ℂ (fun a : ι → Option Bool ↦ ExchangeAssignmentL2 SpeciesVolume a) 2 a).comp
      (exchangeFillingNativeAssignmentRestriction L M).toContinuousLinearMap)

theorem exchangeFillingNativeGroupAssignment_ae (a : ι → Option Bool)
    (k : ExchangeOccupations (Option Bool) (Fintype.card ι)) (ha : exchangeOccupation a = k) (u : NativeWave) :
    exchangeFillingNativeGroupAssignment L M a k ha u =ᵐ[exchangeSectorMeasure SpeciesVolume k.val]
      fun x ↦ u (exchangeFillingNativeAssignmentEmbed L M a (exchangeJoinSector a k ha x)) := by
  let U := exchangeFillingNativeAssignmentRestriction L M u a
  let P := measurePreserving_exchangeJoinSector SpeciesVolume a k ha
  exact (Lp.coeFn_compMeasurePreserving U P).trans
    (P.quasiMeasurePreserving.ae (exchangeFillingNativeAssignmentRestriction_ae L M u a))

private def exchangeFillingGroupedShift (k : (Option Bool) → ℕ)
    (q : Σ s, Fin (k s)) (j : Fin 3) (t : ℝ) (x : ExchangeSectorPositions Tori k) :
    ExchangeSectorPositions Tori k :=
  Function.update x q.1 (Function.update (x q.1) q.2
    (exchangeFillingOutputSpeciesShift L M j t q.1 (x q.1 q.2)))

private theorem exchangeFillingSpeciesShift_transport (j : Fin 3) (t : ℝ) {s r : Option Bool}
    (h : s = r) (x : Tori s) :
    exchangeFillingOutputSpeciesShift L M j t r (h ▸ x) =
      h ▸ exchangeFillingOutputSpeciesShift L M j t s x := by
  subst r
  rfl

private theorem exchangeJoinSector_groupedShift (a : ι → Option Bool)
    (k : ExchangeOccupations (Option Bool) (Fintype.card ι)) (ha : exchangeOccupation a = k)
    (q : Σ s, Fin (k.val s)) (j : Fin 3) (t : ℝ) (x : ExchangeSectorPositions Tori k.val) :
    exchangeJoinSector a k ha (exchangeFillingGroupedShift L M k.val q j t x) =
      Function.update (exchangeJoinSector a k ha x) (exchangeFibresFin a k ha q)
        (exchangeFillingOutputSpeciesShift L M j t (a (exchangeFibresFin a k ha q))
          (exchangeJoinSector a k ha x (exchangeFibresFin a k ha q))) := by
  let e := exchangeFibresFin a k ha
  funext i
  obtain ⟨r, rfl⟩ := e.surjective i
  change exchangeJoinSector a k ha (exchangeFillingGroupedShift L M k.val q j t x) (e r) =
    Function.update (exchangeJoinSector (X := Tori) a k ha x) (e q)
      (exchangeFillingOutputSpeciesShift L M j t (a (e q)) (exchangeJoinSector a k ha x (e q))) (e r)
  by_cases h : r = q
  · subst r
    rw [Function.update_self, exchangeJoinSector_apply_equiv, exchangeJoinSector_apply_equiv]
    rw [exchangeFillingSpeciesShift_transport]
    simp only [exchangeFillingGroupedShift, Function.update_self]
  · rw [Function.update_of_ne (e.injective.ne h), exchangeJoinSector_apply_equiv, exchangeJoinSector_apply_equiv]
    congr 1
    obtain ⟨s, i⟩ := q
    obtain ⟨r, l⟩ := r
    by_cases hr : r = s
    · subst r
      have hl : l ≠ i := fun he ↦ h (he ▸ rfl)
      simp only [exchangeFillingGroupedShift, Function.update_self, Function.update_of_ne hl]
    · simp only [exchangeFillingGroupedShift, Function.update_of_ne hr]

/-- A native slot derivative becomes the ordinary Cartesian derivative
of its own grouped species coordinate. -/
theorem exchangeFillingDirectionalDerivative_grouped (a : ι → Option Bool)
    (k : ExchangeOccupations (Option Bool) (Fintype.card ι)) (ha : exchangeOccupation a = k)
    (q : Σ s, Fin (k.val s)) (j : Fin 3) (V : (ι → Point) → ℂ) (x : ExchangeSectorPositions Tori k.val) :
    exchangeFillingDirectionalDerivative (exchangeFibresFin a k ha q) j V
      (exchangeFillingNativeAssignmentEmbed L M a (exchangeJoinSector a k ha x)) =
      deriv (fun t ↦ V (exchangeFillingNativeAssignmentEmbed L M a
        (exchangeJoinSector a k ha (exchangeFillingGroupedShift L M k.val q j t x)))) 0 := by
  rw [exchangeFillingDirectionalDerivative_assignment]
  simp_rw [exchangeJoinSector_groupedShift]

/-- Grouping the square-integrable derivative gives the actual
derivative of the grouped pointwise wave on each species. -/
theorem exchangeFillingNativeGroupAssignment_ae_deriv
    (o : Torus L) (p : Torus M) {V : (ι → Point) → ℂ} (hV : ExchangeFillingChartSmooth o p p V)
    (a : ι → Option Bool) (k : ExchangeOccupations (Option Bool) (Fintype.card ι)) (ha : exchangeOccupation a = k)
    (q : Σ s, Fin (k.val s)) (j : Fin 3) :
    let D := exchangeFillingDirectionalDerivative (exchangeFibresFin a k ha q) j V
    let hD := memLp_exchangeFillingDirectionalDerivative o p hV (exchangeFibresFin a k ha q) j
    exchangeFillingNativeGroupAssignment L M a k ha (hD.toLp D) =ᵐ[exchangeSectorMeasure SpeciesVolume k.val]
      fun x ↦ deriv (fun t ↦ V (exchangeFillingNativeAssignmentEmbed L M a
        (exchangeJoinSector a k ha (exchangeFillingGroupedShift L M k.val q j t x)))) 0 := by
  intro D hD
  let P := measurePreserving_exchangeJoinSector SpeciesVolume a k ha
  let Q := measurePreserving_exchangeFillingNativeOfTagged_pi (ι := ι) L M
  let R := exchangeAssignment_quasiMeasurePreserving SpeciesVolume a
  filter_upwards [exchangeFillingNativeGroupAssignment_ae L M a k ha (hD.toLp D),
    P.quasiMeasurePreserving.ae (R.ae (Q.quasiMeasurePreserving.ae hD.coeFn_toLp))] with x hG hDrep
  change hD.toLp D (exchangeFillingNativeAssignmentEmbed L M a (exchangeJoinSector a k ha x)) =
    D (exchangeFillingNativeAssignmentEmbed L M a (exchangeJoinSector a k ha x)) at hDrep
  rw [hG, hDrep]
  exact exchangeFillingDirectionalDerivative_grouped L M a k ha q j V x

/-- The grouped kinetic mass of a single assignment sums over exactly
the original label directions for that assignment. -/
theorem sum_exchangeFillingNativeGroupAssignment_kinetic (a : ι → Option Bool)
    (k : ExchangeOccupations (Option Bool) (Fintype.card ι)) (ha : exchangeOccupation a = k)
    (D : ι × Fin 3 → NativeWave) :
    (∑ q : (Σ s, Fin (k.val s)) × Fin 3,
      ‖exchangeFillingNativeGroupAssignment L M a k ha (D (exchangeFibresFin a k ha q.1, q.2))‖ ^ 2) =
      ∑ q : ι × Fin 3, ‖exchangeFillingNativeAssignmentRestriction L M (D q) a‖ ^ 2 := by
  let e := (exchangeFibresFin a k ha).prodCongr (Equiv.refl (Fin 3))
  calc
    _ = ∑ q : (Σ s, Fin (k.val s)) × Fin 3,
        ‖exchangeFillingNativeAssignmentRestriction L M (D (e q)) a‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro q _
      change ‖exchangeGroupSector SpeciesVolume a k ha
        (exchangeFillingNativeAssignmentRestriction L M (D (e q)) a)‖ ^ 2 = _
      rw [LinearIsometry.norm_map]
    _ = _ := Equiv.sum_comp e (fun q ↦ ‖exchangeFillingNativeAssignmentRestriction L M (D q) a‖ ^ 2)

/-- Native output kinetic mass is the sum of the grouped derivatives
over all species assignments. -/
theorem sum_exchangeFillingNativeGroupAssignment_kinetic_all (D : ι × Fin 3 → NativeWave) :
    (∑ a : ι → Option Bool, ∑ q : (Σ s, Fin ((exchangeOccupation a).val s)) × Fin 3,
      ‖exchangeFillingNativeGroupAssignment L M a (exchangeOccupation a) rfl
        (D (exchangeFibresFin a (exchangeOccupation a) rfl q.1, q.2))‖ ^ 2) =
      ∑ q : ι × Fin 3, ‖D q‖ ^ 2 := by
  simp_rw [sum_exchangeFillingNativeGroupAssignment_kinetic]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ sum_norm_sq_exchangeFillingNativeAssignmentRestriction L M (D q)

end
end BoseEinstein
