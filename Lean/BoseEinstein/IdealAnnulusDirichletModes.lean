import BoseEinstein.IdealAnnulusOrthant
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Annular mode sums in a Dirichlet cube

Dirichlet sine modes have positive integer indices and mesh `π/L`.
The positive orthant contributes one eighth of the radial integral,
giving the same continuum normalization as the periodic momentum sum.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

private def twiceSide (L : SideLength) : SideLength :=
  ⟨2 * L.val, mul_pos (by norm_num) L.property⟩

/-- The momentum of a sine mode in a Dirichlet cube of side `L`. -/
def dirichletMomentumNorm (L : SideLength) (k : Mode) : ℝ :=
  momentumEuclideanNorm (momentumGridPoint (Real.pi / L.val) k)

private theorem dirichletMomentumNorm_eq (L : SideLength) (k : Mode) :
    dirichletMomentumNorm L k = momentumNorm (twiceSide L) k := by
  have h : 2 * Real.pi / (2 * L.val) = Real.pi / L.val := by
    field_simp [L.property.ne']
  simp only [dirichletMomentumNorm, momentumEuclideanNorm, momentumGridPoint, momentumNorm, twiceSide, h]

/-- The positive integer modes with Dirichlet momenta in a fixed annulus. -/
def dirichletAnnulusModes (L : SideLength) (r R : ℝ) : Finset Mode :=
  (annulusModes (twiceSide L) r R).filter (fun k ↦ ∀ j, 0 < k j)

theorem mem_dirichletAnnulusModes (L : SideLength) (r R : ℝ) (k : Mode) :
    k ∈ dirichletAnnulusModes L r R ↔
      r ≤ dirichletMomentumNorm L k ∧ dirichletMomentumNorm L k ≤ R ∧ ∀ j, 0 < k j := by
  simp only [dirichletAnnulusModes, Finset.mem_filter, mem_annulusModes, dirichletMomentumNorm_eq, and_assoc]

private theorem momentumGridPoint_mem_positiveOrthant {h : ℝ} (hh : 0 < h) (k : Mode) :
    momentumGridPoint h k ∈ positiveMomentumOrthant ↔ ∀ j, 0 < k j := by
  change (∀ j, 0 < h * (k j : ℝ)) ↔ ∀ j, 0 < k j
  simp only [mul_pos_iff_of_pos_left hh, Int.cast_pos]

/-- The Dirichlet mode sum of a continuous radial function on an annulus
converges to the continuum momentum integral with physical normalization. -/
theorem tendsto_dirichletAnnulusModeSum_per_volume (ρ r R : ℝ) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc r R)) :
    Tendsto (fun b : Box ↦
      (∑ k ∈ dirichletAnnulusModes b.side r R, g (dirichletMomentumNorm b.side k)) / b.volume)
      (thermodynamic ρ) (𝓝 ((∫ x in momentumAnnulus r R, g (momentumEuclideanNorm x)) / (2 * Real.pi) ^ 3)) := by
  let _ : (thermodynamic ρ).IsCountablyGenerated := by unfold thermodynamic; infer_instance
  let h (b : Box) := Real.pi / b.side.val
  let A := momentumAnnulus r R
  let S := A ∩ positiveMomentumOrthant
  let G (x : Fin 3 → ℝ) := g (momentumEuclideanNorm x)
  let f := S.indicator G
  let F := A.indicator G
  have hS : MeasurableSet S := (isClosed_momentumAnnulus r R).measurableSet.inter
    isOpen_positiveMomentumOrthant.measurableSet
  have hGA : ContinuousOn G A := hg.comp continuous_momentumEuclideanNorm.continuousOn (fun _ hx ↦ hx)
  have hCompact : IsCompact A := (isCompact_closedBall (0 : Fin 3 → ℝ) R).of_isClosed_subset
    (isClosed_momentumAnnulus r R) (fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (coordinate_supNorm_le_momentumEuclideanNorm x).trans hx.2)
  obtain ⟨C, hC⟩ := hCompact.exists_bound_of_continuousOn hGA
  have hbound (x : Fin 3 → ℝ) : ‖f x‖ ≤ max C 0 := by
    by_cases hx : x ∈ S
    · rw [show f x = G x from indicator_of_mem hx _]
      exact (hC x hx.1).trans (le_max_left _ _)
    · rw [show f x = 0 from indicator_of_notMem hx _, norm_zero]
      exact le_max_right _ _
  have hout (x : Fin 3 → ℝ) (hx : R < ‖x‖) : f x = 0 := indicator_of_notMem
    (fun hmem ↦ hx.not_ge ((coordinate_supNorm_le_momentumEuclideanNorm x).trans hmem.1.2)) _
  have hfront : volume (frontier S) = 0 :=
    measure_mono_null ((frontier_inter_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right))
      (measure_union_null (volume_frontier_momentumAnnulus r R) volume_frontier_positiveMomentumOrthant)
  have hcont : ∀ᵐ x ∂volume, ContinuousAt f x := by
    filter_upwards [compl_mem_ae_iff.2 hfront] with x hx
    exact (hGA.mono (interior_subset.trans inter_subset_left)).continuousAt_indicator hx
  have hh (b : Box) : 0 < h b := div_pos Real.pi_pos b.side.property
  have ht : Tendsto h (thermodynamic ρ) (𝓝 0) := by
    simpa only [h, div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_side_thermodynamic ρ)) :
        Tendsto (fun b : Box ↦ Real.pi * b.side.val⁻¹) _ (𝓝 (Real.pi * 0)))
  have hmem (b : Box) (k : Mode) : momentumGridPoint (h b) k ∈ S ↔ k ∈ dirichletAnnulusModes b.side r R := by
    rw [mem_dirichletAnnulusModes]
    change (momentumGridPoint (h b) k ∈ A ∧ momentumGridPoint (h b) k ∈ positiveMomentumOrthant) ↔ _
    rw [momentumGridPoint_mem_positiveOrthant (hh b)]
    exact and_assoc
  have hzero (b : Box) (k : Mode) (hk : k ∉ dirichletAnnulusModes b.side r R) :
      f (momentumGridPoint (h b) k) = 0 :=
    indicator_of_notMem (fun hx ↦ hk ((hmem b k).1 hx)) _
  have hsum (b : Box) :
      (∑ k ∈ dirichletAnnulusModes b.side r R, f (momentumGridPoint (h b) k)) =
      ∑ k ∈ dirichletAnnulusModes b.side r R, g (dirichletMomentumNorm b.side k) :=
    Finset.sum_congr rfl (fun k hk ↦ indicator_of_mem ((hmem b k).2 hk) _)
  have hreflect (s : Fin 3 → Bool) (x : Fin 3 → ℝ) : F (momentumCoordinateFlip s x) = F x := by
    have hx : momentumCoordinateFlip s x ∈ A ↔ x ∈ A := by
      unfold A momentumAnnulus
      simp only [mem_ofPred_eq, momentumEuclideanNorm_flip]
    by_cases hx' : x ∈ A
    · rw [show F (momentumCoordinateFlip s x) = G (momentumCoordinateFlip s x) from
        indicator_of_mem (hx.2 hx') _, show F x = G x from indicator_of_mem hx' _]
      simp only [G, momentumEuclideanNorm_flip]
    · rw [show F (momentumCoordinateFlip s x) = 0 from indicator_of_notMem (hx.not.2 hx') _,
        show F x = 0 from indicator_of_notMem hx' _]
  have hIntF : Integrable F volume := (hGA.integrableOn_compact hCompact).integrable_indicator
    (isClosed_momentumAnnulus r R).measurableSet
  have hF : f = positiveMomentumOrthant.indicator F := by
    funext x
    change (A ∩ positiveMomentumOrthant).indicator G x = positiveMomentumOrthant.indicator (A.indicator G) x
    rw [inter_comm, indicator_indicator]
  have hInt : (∫ x, f x) = (∫ x in A, G x) / 8 := by
    rw [hF, integral_indicator isOpen_positiveMomentumOrthant.measurableSet,
      integral_positiveMomentumOrthant_eq hIntF hreflect, integral_indicator (isClosed_momentumAnnulus r R).measurableSet]
  have hlim := (tendsto_momentumGrid_sum_integral hh ht hbound hout hcont
    (fun b ↦ dirichletAnnulusModes b.side r R) hzero).div_const (Real.pi ^ 3)
  have hvalue : (∫ x, f x) / Real.pi ^ 3 = (∫ x in A, G x) / (2 * Real.pi) ^ 3 := by
    rw [hInt]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hvalue] at hlim
  refine hlim.congr' (Eventually.of_forall fun b ↦ ?_)
  rw [hsum]
  dsimp only [h, Box.volume]
  field_simp [b.side.property.ne', Real.pi_ne_zero]

end
end BoseEinstein
