import BoseEinstein.IdealAnnulusDensity

/-!
# Positive momentum coordinates for Dirichlet cells

Coordinate hyperplanes have zero volume. For a function invariant under
coordinate reflections, the positive orthant therefore contributes one
eighth of its integral.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped BigOperators

noncomputable section

/-- The open positive orthant of the three momentum coordinates. -/
def positiveMomentumOrthant : Set (Fin 3 → ℝ) := {x | ∀ j, 0 < x j}

theorem isOpen_positiveMomentumOrthant : IsOpen positiveMomentumOrthant := by
  rw [show positiveMomentumOrthant = ⋂ j : Fin 3, {x : Fin 3 → ℝ | 0 < x j} by
    ext x; simp only [positiveMomentumOrthant, mem_ofPred_eq, mem_iInter]]
  exact isOpen_iInter_of_finite (fun j ↦ isOpen_lt continuous_const (continuous_apply j))

/-- Each momentum coordinate can be reflected independently. -/
def momentumCoordinateFlip (s : Fin 3 → Bool) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j ↦ if s j then x j else -x j

theorem momentumEuclideanNorm_flip (s : Fin 3 → Bool) (x : Fin 3 → ℝ) :
    momentumEuclideanNorm (momentumCoordinateFlip s x) = momentumEuclideanNorm x := by
  unfold momentumEuclideanNorm
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  cases h : s j <;> simp [momentumCoordinateFlip, h]

private theorem measurePreserving_momentumCoordinateFlip (s : Fin 3 → Bool) :
    MeasurePreserving (momentumCoordinateFlip s) (volume : Measure (Fin 3 → ℝ)) volume := by
  apply volume_preserving_pi (f := fun j (x : ℝ) ↦ if s j then x else -x)
  intro j
  cases h : s j
  · simpa only [h, Bool.false_eq_true, ↓reduceIte] using (Measure.measurePreserving_neg (volume : Measure ℝ))
  · have hid : MeasurePreserving (fun x : ℝ ↦ x) volume volume := MeasurePreserving.id (volume : Measure ℝ)
    simpa only [h, ↓reduceIte] using hid

theorem volume_momentumCoordinate_eq_zero (j : Fin 3) :
    volume {x : Fin 3 → ℝ | x j = 0} = 0 := by
  let P : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  have hP : P.ker ≠ ⊤ := by
    intro h
    have hOne : (1 : Fin 3 → ℝ) ∈ P.ker := h.symm ▸ Submodule.mem_top
    have hz : (1 : ℝ) = 0 := hOne
    exact one_ne_zero hz
  exact Measure.addHaar_submodule volume P.ker hP

theorem ae_momentumCoordinate_ne_zero : ∀ᵐ x : Fin 3 → ℝ ∂volume, ∀ j, x j ≠ 0 := by
  rw [ae_all_iff]
  intro j
  exact compl_mem_ae_iff.2 (volume_momentumCoordinate_eq_zero j)

theorem volume_frontier_positiveMomentumOrthant : volume (frontier positiveMomentumOrthant) = 0 := by
  have hclosed (j : Fin 3) : IsClosed {x : Fin 3 → ℝ | 0 ≤ x j} :=
    isClosed_le continuous_const (continuous_apply j)
  have hnull := ae_momentumCoordinate_ne_zero
  apply compl_mem_ae_iff.1
  change ∀ᵐ x : Fin 3 → ℝ ∂volume, x ∉ frontier positiveMomentumOrthant
  filter_upwards [hnull] with x hx hfr
  have hnonneg (j : Fin 3) : 0 ≤ x j :=
    closure_minimal (fun y hy ↦ (hy j).le) (hclosed j) (frontier_subset_closure hfr)
  have hpos : x ∈ positiveMomentumOrthant := fun j ↦ (hnonneg j).lt_of_ne (hx j).symm
  exact hfr.2 (isOpen_positiveMomentumOrthant.interior_eq.symm ▸ hpos)

/-- A coordinate-reflection-invariant integrable function has the same
integral in each of the eight sign orthants. -/
theorem integral_positiveMomentumOrthant_eq {f : (Fin 3 → ℝ) → ℝ} (hf : Integrable f volume)
    (hreflect : ∀ s x, f (momentumCoordinateFlip s x) = f x) :
    (∫ x in positiveMomentumOrthant, f x) = (∫ x, f x) / 8 := by
  classical
  let Q (s : Fin 3 → Bool) := momentumCoordinateFlip s ⁻¹' positiveMomentumOrthant
  have hp : MeasurableSet positiveMomentumOrthant := isOpen_positiveMomentumOrthant.measurableSet
  have hQ (s : Fin 3 → Bool) : MeasurableSet (Q s) := (measurePreserving_momentumCoordinateFlip s).measurable hp
  have hIntegral (s : Fin 3 → Bool) :
      (∫ x, (Q s).indicator f x) = ∫ x in positiveMomentumOrthant, f x := by
    let g := positiveMomentumOrthant.indicator f
    have hpres := measurePreserving_momentumCoordinateFlip s
    have hmeas : AEStronglyMeasurable g (volume.map (momentumCoordinateFlip s)) := by
      rw [hpres.map_eq]
      exact (hf.indicator hp).aestronglyMeasurable
    calc
      _ = ∫ x, g (momentumCoordinateFlip s x) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by
          change (Q s).indicator f x = g (momentumCoordinateFlip s x)
          by_cases hx : x ∈ Q s
          · have hx' : momentumCoordinateFlip s x ∈ positiveMomentumOrthant := hx
            rw [indicator_of_mem hx, show g (momentumCoordinateFlip s x) = f (momentumCoordinateFlip s x)
              from indicator_of_mem hx' _, hreflect]
          · have hx' : momentumCoordinateFlip s x ∉ positiveMomentumOrthant := hx
            rw [indicator_of_notMem hx, show g (momentumCoordinateFlip s x) = 0 from indicator_of_notMem hx' _]
      _ = ∫ x, g x ∂volume.map (momentumCoordinateFlip s) :=
        (integral_map hpres.measurable.aemeasurable hmeas).symm
      _ = _ := by rw [hpres.map_eq, integral_indicator hp]
  have hsum : (fun x ↦ ∑ s : Fin 3 → Bool, (Q s).indicator f x) =ᵐ[volume] f := by
    filter_upwards [ae_momentumCoordinate_ne_zero] with x hx
    let s₀ (j : Fin 3) : Bool := decide (0 < x j)
    have hmem : x ∈ Q s₀ := by
      intro j
      by_cases hpos : 0 < x j
      · simpa only [momentumCoordinateFlip, s₀, decide_eq_true hpos, ↓reduceIte] using hpos
      · have hneg : x j < 0 := (le_of_not_gt hpos).lt_of_ne (hx j)
        simpa only [momentumCoordinateFlip, s₀, decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte] using
          neg_pos.2 hneg
    have hunique (s : Fin 3 → Bool) (hs : x ∈ Q s) : s = s₀ := by
      funext j
      have h : 0 < momentumCoordinateFlip s x j := hs j
      cases hb : s j
      · have hn : x j < 0 := by simpa only [momentumCoordinateFlip, hb, Bool.false_eq_true, ↓reduceIte, neg_pos] using h
        exact (decide_eq_false hn.not_gt).symm
      · have hpos : 0 < x j := by simpa only [momentumCoordinateFlip, hb, ↓reduceIte] using h
        exact (decide_eq_true hpos).symm
    change (∑ s : Fin 3 → Bool, (Q s).indicator f x) = f x
    rw [Finset.sum_eq_single s₀, indicator_of_mem hmem]
    · intro s _ hs
      exact indicator_of_notMem (fun h ↦ hs (hunique s h)) _
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have heq := integral_congr_ae hsum
  rw [integral_finsetSum Finset.univ (fun s _ ↦ hf.indicator (hQ s))] at heq
  simp_rw [hIntegral] at heq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul] at heq
  norm_num at heq
  linarith

end
end BoseEinstein
