import BoseEinstein.UnfoldedWindingChain
import BoseEinstein.EuclideanHeatChain

/-!
# The return mass of a zero-winding heat chain
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The weight of the internal vertices and winding labels of a chain returning
to its fixed initial position, with zero total displacement. -/
def zeroWindingChainWeight (b : Box) (t : ℝ) (n : ℕ) (X : Configuration b)
    (q : Fin n → WindingEdge b) : ℝ≥0∞ := by
  classical
  let z := unfoldWindingChain b n X q
  let Y := windingChainEnd b n X q
  exact ∑' a : Direction b → ℤ, if (∑ i, z i) + liftWindingEndpoint b Y (X, a) = 0 then
    (∏ i, displacementPDF b t (z i)) * displacementPDF b t (liftWindingEndpoint b Y (X, a))
    else 0

theorem zeroWindingChainWeight_eq (b : Box) (t : ℝ) (n : ℕ) (X : Configuration b)
    (q : Fin n → WindingEdge b) :
    zeroWindingChainWeight b t n X q =
      (∏ i, displacementPDF b t (unfoldWindingChain b n X q i)) *
        displacementPDF b t (-(∑ i, unfoldWindingChain b n X q i)) := by
  classical
  let z := unfoldWindingChain b n X q
  let Y := windingChainEnd b n X q
  obtain ⟨a, ha, hu⟩ := existsUnique_zeroWindingClosing b n X q
  change (∑ i, z i) + liftWindingEndpoint b Y (X, a) = 0 at ha
  have ha' := eq_neg_of_add_eq_zero_right ha
  unfold zeroWindingChainWeight
  refine (tsum_eq_single a (fun r hr ↦ ?_)).trans ?_
  · have hr' : (∑ i, z i) + liftWindingEndpoint b Y (X, r) ≠ 0 := fun h ↦ hr (hu r h)
    exact ite_eq_right hr'
  · rw [ite_eq_left ha, ha']

/-- Unfolding all internal vertices and enforcing zero winding at the
closing edge gives the Euclidean kernel at the accumulated time. -/
theorem lintegral_zeroWindingChainWeight (b : Box) {t : ℝ} (ht : 0 < t) (n : ℕ) (X : Configuration b) :
    (∫⁻ q : Fin n → WindingEdge b, zeroWindingChainWeight b t n X q
      ∂Measure.pi (fun _ : Fin n ↦ windingEdgeMeasure b)) =
      displacementPDF b ((n + 1 : ℕ) * t) 0 := by
  let F (z : Fin n → ConfigurationDisplacement b) := (∏ i, displacementPDF b t (z i)) *
    displacementPDF b t (-(∑ i, z i))
  have hD := measurable_displacementPDF b t
  have hF : Measurable F :=
    (Finset.measurable_fun_prod _ (fun i _ ↦ hD.comp (measurable_pi_apply i))).mul
      (hD.comp ((Finset.measurable_fun_sum _ (fun i _ ↦ measurable_pi_apply i)).neg))
  calc
    _ = ∫⁻ q : Fin n → WindingEdge b, F (unfoldWindingChain b n X q)
        ∂Measure.pi (fun _ : Fin n ↦ windingEdgeMeasure b) :=
      lintegral_congr (zeroWindingChainWeight_eq b t n X)
    _ = ∫⁻ z, F z := (unfoldWindingChain_preserving b n X).lintegral_comp hF
    _ = _ := by simpa only [zero_sub] using lintegral_displacementPDF_chain b ht n 0

end
end BoseEinstein
