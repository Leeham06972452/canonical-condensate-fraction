import BoseEinstein.CoherentPoissonPositionFactorial
import BoseEinstein.DeletionTransportTorusExclusions
import BoseEinstein.LocalExchangeScreeningLoss

/-!
# Collision budget for local exchange

The cross-source contribution uses an independent product law. It needs the
auxiliary first intensity bound and the physical count in the enlarged
screening region. The ordered same-source contribution uses the second
factorial bound and the volume of the screening region.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Number of particles in a measurable set of positions. -/
def localExchangePositionCount (W : Set X) (z : CoherentPositionConfiguration X) : ℝ≥0∞ :=
  ∑ i : Fin z.1, W.indicator (fun _ : X ↦ (1 : ℝ≥0∞)) (z.2 i)

/-- Each collision is counted once, with one label from each source. -/
def localExchangeCrossCollision (R : Set (X × Y))
    (p : CoherentPositionConfiguration X × CoherentPositionConfiguration Y) : ℝ≥0∞ :=
  ∑ i : Fin p.1.1, ∑ j : Fin p.2.1,
    R.indicator (fun _ : X × Y ↦ (1 : ℝ≥0∞)) (p.1.2 i, p.2.2 j)

/-- Ordered collisions between distinct labels of a single auxiliary source. -/
def localExchangeAuxCollision (R : Set (Y × Y)) (z : CoherentPositionConfiguration Y) : ℝ≥0∞ :=
  coherentPositionFactorialObservable 2
    (fun x ↦ R.indicator (fun _ : Y × Y ↦ (1 : ℝ≥0∞)) (x 0, x 1)) z

theorem measurable_localExchangePositionCount {W : Set X} (hW : MeasurableSet W) :
    Measurable (localExchangePositionCount W) := by
  refine measurable_coherentPosition_of_sectors fun n ↦ ?_
  change Measurable (fun x : Fin n → X ↦ ∑ i, W.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x i))
  exact Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_const.indicator hW).comp (measurable_pi_apply i)

theorem measurable_localExchangeAuxCollision {R : Set (Y × Y)} (hR : MeasurableSet R) :
    Measurable (localExchangeAuxCollision R) :=
  measurable_coherentPositionFactorialObservable 2
    ((measurable_const.indicator hR).comp
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)))

private theorem measurable_localExchangeNumber (X : Type*) [MeasurableSpace X] :
    Measurable (fun z : CoherentPositionConfiguration X ↦ z.1) :=
  measurable_coherentPosition_of_sectors fun _ ↦ measurable_const

private def localExchangeReadPosition [Nonempty X] (i : ℕ) (z : CoherentPositionConfiguration X) : X :=
  if h : i < z.1 then z.2 ⟨i, h⟩ else Classical.choice inferInstance

private theorem measurable_localExchangeReadPosition [Nonempty X] (i : ℕ) :
    Measurable (localExchangeReadPosition (X := X) i) := by
  refine measurable_coherentPosition_of_sectors fun n ↦ ?_
  by_cases h : i < n
  · simpa only [localExchangeReadPosition, dite_eq_left h] using
      (measurable_pi_apply (⟨i, h⟩ : Fin n) (X := fun _ ↦ X))
  · simpa only [localExchangeReadPosition, dite_eq_right h] using
      (measurable_const (a := (Classical.choice inferInstance : X)))

theorem measurable_localExchangeCrossCollision [Nonempty X] [Nonempty Y]
    {R : Set (X × Y)} (hR : MeasurableSet R) :
    Measurable (localExchangeCrossCollision R) := by
  let f (i j : ℕ) (p : CoherentPositionConfiguration X × CoherentPositionConfiguration Y) :=
    if i < p.1.1 ∧ j < p.2.1 then R.indicator (fun _ ↦ (1 : ℝ≥0∞))
      (localExchangeReadPosition i p.1, localExchangeReadPosition j p.2) else 0
  have hf (i j : ℕ) : Measurable (f i j) := by
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const
        ((measurable_localExchangeNumber X).comp measurable_fst)).inter
        (measurableSet_lt measurable_const ((measurable_localExchangeNumber Y).comp measurable_snd))
    · exact (measurable_const.indicator hR).comp
        (((measurable_localExchangeReadPosition i).comp measurable_fst).prodMk
          ((measurable_localExchangeReadPosition j).comp measurable_snd))
    · exact measurable_const
  have hT : Measurable (fun p ↦ ∑' i : ℕ, ∑' j : ℕ, f i j p) :=
    Measurable.tsum (fun i ↦ Measurable.tsum (hf i))
  convert hT using 1
  funext p
  rw [tsum_eq_sum (s := Finset.range p.1.1) (fun i hi ↦ by
    have h : ¬i < p.1.1 := fun hi' ↦ hi (Finset.mem_range.mpr hi')
    simp [f, h])]
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ∑' j : ℕ, f i j p)]
  unfold localExchangeCrossCollision
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tsum_eq_sum (s := Finset.range p.2.1) (fun j hj ↦ by
    simp [f, show ¬j < p.2.1 from fun h ↦ hj (Finset.mem_range.mpr h)]),
    ← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ f i j p)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [f, localExchangeReadPosition, i.isLt, j.isLt]
/-- Independence reduces the cross collision expectation to one auxiliary
first-intensity test per physical particle. -/
theorem lintegral_localExchangeCrossCollision_le [Nonempty X] [Nonempty Y]
    (P : Measure (CoherentPositionConfiguration X)) [SFinite P]
    (Q : Measure (CoherentPositionConfiguration Y)) [SFinite Q]
    (ν : Measure Y) {W : Set X} {R : Set (X × Y)} (hW : MeasurableSet W)
    (hR : MeasurableSet R) {B C : ℝ≥0∞}
    (hFirst : ∀ V : Set Y, MeasurableSet V →
      (∫⁻ z, localExchangePositionCount V z ∂Q) ≤ C * ν V)
    (hSupport : ∀ x y, (x, y) ∈ R → x ∈ W)
    (hVolume : ∀ x, ν ((fun y ↦ (x, y)) ⁻¹' R) ≤ B) :
    (∫⁻ p, localExchangeCrossCollision R p ∂P.prod Q) ≤
      (C * B) * (∫⁻ z, localExchangePositionCount W z ∂P) := by
  rw [lintegral_prod _ (measurable_localExchangeCrossCollision hR).aemeasurable]
  have hMeas := measurable_localExchangePositionCount hW
  rw [← lintegral_const_mul _ hMeas]
  apply lintegral_mono
  intro x
  let row (i : Fin x.1) := (fun y ↦ (x.2 i, y)) ⁻¹' R
  have hRow (i : Fin x.1) : MeasurableSet (row i) :=
    hR.preimage (measurable_const.prodMk measurable_id)
  change (∫⁻ y, (∑ i : Fin x.1, localExchangePositionCount (row i) y) ∂Q) ≤ _
  rw [lintegral_finsetSum _ (fun i _ ↦ measurable_localExchangePositionCount (hRow i))]
  change _ ≤ (C * B) * ∑ i : Fin x.1, W.indicator (fun _ ↦ 1) (x.2 i)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : x.2 i ∈ W
  · rw [indicator_of_mem hi, mul_one]
    exact (hFirst _ (hRow i)).trans (mul_le_mul_of_nonneg_left (hVolume _) bot_le)
  · rw [indicator_of_notMem hi, mul_zero]
    have hEmpty : row i = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ hi (hSupport _ _ hy)
    simp [hEmpty, localExchangePositionCount]

/-- The second factorial bound counts only distinct auxiliary labels. -/
theorem lintegral_localExchangeAuxCollision_le
    (Q : Measure (CoherentPositionConfiguration Y)) (ν : Measure Y) [SigmaFinite ν]
    {W : Set Y} {R : Set (Y × Y)} (hW : MeasurableSet W) (hR : MeasurableSet R)
    {B C : ℝ≥0∞}
    (hSecond : ∀ F : (Fin 2 → Y) → ℝ≥0∞, Measurable F →
      (∫⁻ z, coherentPositionFactorialObservable 2 F z ∂Q) ≤
        C * (∫⁻ x, F x ∂Measure.pi (fun _ ↦ ν)))
    (hSupport : ∀ x y, (x, y) ∈ R → x ∈ W)
    (hVolume : ∀ x, ν ((fun y ↦ (x, y)) ⁻¹' R) ≤ B) :
    (∫⁻ z, localExchangeAuxCollision R z ∂Q) ≤ C * B * ν W := by
  let F (p : Y × Y) := R.indicator (fun _ : Y × Y ↦ (1 : ℝ≥0∞)) p
  have hF : Measurable F := measurable_const.indicator hR
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Y)
  have hProd : MeasurePreserving e (Measure.pi (fun _ : Fin 2 ↦ ν)) (ν.prod ν) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 ↦ ν)
  calc
    _ ≤ C * (∫⁻ x, F (e x) ∂Measure.pi (fun _ ↦ ν)) :=
      hSecond _ (hF.comp e.measurable)
    _ = C * (∫⁻ x, F x ∂ν.prod ν) := by rw [hProd.lintegral_comp_emb e.measurableEmbedding]
    _ ≤ C * (B * ν W) := by
      gcongr
      rw [lintegral_prod F hF.aemeasurable]
      calc
        _ ≤ ∫⁻ x, W.indicator (fun _ : Y ↦ B) x ∂ν := by
          apply lintegral_mono
          intro x
          let row := (fun y ↦ (x, y)) ⁻¹' R
          have hRow : MeasurableSet row := hR.preimage (measurable_const.prodMk measurable_id)
          change (∫⁻ y, row.indicator (fun _ : Y ↦ 1) y ∂ν) ≤ _
          rw [lintegral_indicator hRow, lintegral_const, one_mul, Measure.restrict_apply_univ]
          by_cases hx : x ∈ W
          · rw [indicator_of_mem hx]
            exact hVolume x
          · rw [indicator_of_notMem hx]
            have hEmpty : row = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ hx (hSupport _ _ hy)
            simp [hEmpty]
        _ = _ := by rw [lintegral_indicator hW, lintegral_const, Measure.restrict_apply_univ]
    _ = _ := by rw [mul_assoc]


/-- Proximity to the physical position transported into the auxiliary chart. -/
def localExchangeCollisionRegion (L : SideLength) (W : Set X) (center : X → Torus L)
    (r : ℝ) : Set (X × Torus L) :=
  {p | p.1 ∈ W ∧ torusDistance L (center p.1) p.2 ≤ r}

theorem measurableSet_localExchangeCollisionRegion (L : SideLength)
    {W : Set X} (hW : MeasurableSet W) {center : X → Torus L} (hcenter : Measurable center)
    (r : ℝ) : MeasurableSet (localExchangeCollisionRegion L W center r) :=
  (measurable_fst hW).inter
    (measurableSet_le ((continuous_torusDistance L).measurable.comp
      ((hcenter.comp measurable_fst).prodMk measurable_snd)) measurable_const)

omit [MeasurableSpace X] in
private theorem measure_localExchangeCollisionRegion_row_le (L : SideLength)
    (W : Set X) (center : X → Torus L) {r : ℝ} (hr : 0 ≤ r) (x : X) :
    (volume : Measure (Torus L)) ((fun y ↦ (x, y)) ⁻¹' localExchangeCollisionRegion L W center r) ≤
      ENNReal.ofReal (4 * Real.pi * r ^ 3) := by
  have hSubset : ((fun y ↦ (x, y)) ⁻¹' localExchangeCollisionRegion L W center r) ⊆
      deletionTorusExclusionBall L (center x) r := fun _ hy ↦ hy.2
  have h := ENNReal.ofReal_le_ofReal (volume_deletionTorusExclusionBall_le L (center x) hr)
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  exact (measure_mono hSubset).trans h

/-- The screened pairs in the independent input law cost at most a cubic
proximity volume times the two relevant occupation bounds. The cross
term uses the physical mean number, and the auxiliary term uses the
volume of the auxiliary screening region. -/
theorem lintegral_localExchangeScreenCollision_le [Nonempty X]
    (L : SideLength)
    (P : Measure (CoherentPositionConfiguration X)) [IsProbabilityMeasure P]
    (Q : Measure (CoherentPositionConfiguration (Torus L))) [SFinite Q]
    {W : Set X} {V : Set (Torus L)} (hW : MeasurableSet W) (hV : MeasurableSet V)
    {center : X → Torus L} (hcenter : Measurable center)
    {r : ℝ} (hr : 0 ≤ r) {C₁ C₂ : ℝ≥0∞}
    (hFirst : ∀ S : Set (Torus L), MeasurableSet S →
      (∫⁻ z, localExchangePositionCount S z ∂Q) ≤ C₁ * volume S)
    (hSecond : ∀ F : (Fin 2 → Torus L) → ℝ≥0∞, Measurable F →
      (∫⁻ z, coherentPositionFactorialObservable 2 F z ∂Q) ≤
        C₂ * (∫⁻ x, F x ∂Measure.pi (fun _ ↦ volume))) :
    (∫⁻ p, (localExchangeCrossCollision (localExchangeCollisionRegion L W center r) p +
        localExchangeAuxCollision (localExchangeCollisionRegion L V id r) p.2) ∂P.prod Q) ≤
      ENNReal.ofReal (4 * Real.pi * r ^ 3) *
        (C₁ * (∫⁻ z, localExchangePositionCount W z ∂P) + C₂ * volume V) := by
  have hR := measurableSet_localExchangeCollisionRegion L hW hcenter r
  have hS := measurableSet_localExchangeCollisionRegion L hV measurable_id r
  have hCross := lintegral_localExchangeCrossCollision_le P Q volume hW hR hFirst
    (fun _ _ hx ↦ hx.1) (measure_localExchangeCollisionRegion_row_le L W center hr)
  have hAux := lintegral_localExchangeAuxCollision_le Q volume hV hS hSecond
    (fun _ _ hx ↦ hx.1) (measure_localExchangeCollisionRegion_row_le L V id hr)
  have hM : Measurable (fun p : CoherentPositionConfiguration X ×
      CoherentPositionConfiguration (Torus L) ↦
        localExchangeAuxCollision (localExchangeCollisionRegion L V id r) p.2) :=
    (measurable_localExchangeAuxCollision hS).comp measurable_snd
  rw [lintegral_add_left (measurable_localExchangeCrossCollision hR),
    lintegral_prod _ hM.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one, mul_add]
  exact add_le_add (hCross.trans_eq (by ac_rfl)) (hAux.trans_eq (by ac_rfl))
end
end BoseEinstein







