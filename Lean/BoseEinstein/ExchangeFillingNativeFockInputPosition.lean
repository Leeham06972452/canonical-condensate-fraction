import BoseEinstein.ExchangeFillingNativeInputPosition
import BoseEinstein.ExchangeFillingNativeFockProduct

/-! Exact physical position tests on the actual total-number native Fock input. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal

open private measurePreserving_exchangeFillingLabelReindex from BoseEinstein.ExchangeFillingNativeFockProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A label-invariant position test of the actual native Fock tensor is its
physical position expectation when the test ignores the auxiliary coordinates
on the ordered branch. -/
theorem exchangeFillingNativeFockTensor_weightedPosition_eq_physical
    (b c : Box) (f : BosonicL2 b) (g : BosonicL2 c) (hg : ‖g‖ = 1)
    (G : (Fin (b.particles + c.particles) → Torus b.side ⊕ Torus c.side) → ℝ)
    (hMeas : Measurable G)
    (hG : MemLp (fun x ↦ (G x : ℂ)) ∞ (Measure.pi fun _ : Fin (b.particles + c.particles) ↦
      localExchangeSumVolume b.side c.side))
    (hSym : ∀ (σ : Equiv.Perm (Fin (b.particles + c.particles))) x, G (x ∘ σ) = G x)
    (Q : Configuration b → ℝ)
    (hTest : ∀ (z : Configuration b × Configuration c),
      G (exchangeFillingEmbedOrderedInput b c z ∘ finSumFinEquiv.symm) = Q z.1) :
    let F := exchangeFillingNativeFockTensor b c f g (b.particles + c.particles)
    (∫ x, G x * ‖F.val x‖ ^ 2 ∂(Measure.pi fun _ : Fin (b.particles + c.particles) ↦
      localExchangeSumVolume b.side c.side)) =
      ∫ X, Q X * ‖f.val X‖ ^ 2 := by
  intro F
  let L := Fin b.particles ⊕ Fin c.particles
  let N := Fin (b.particles + c.particles)
  let e : L ≃ N := finSumFinEquiv
  let native := localExchangeSumVolume b.side c.side
  let U := exchangeFillingNativeBosonicTensor b c f g
  let H (x : L → Torus b.side ⊕ Torus c.side) := G (x ∘ e.symm)
  have hE := measurePreserving_exchangeFillingLabelReindex b.side c.side e
  have hEinv := measurePreserving_exchangeFillingLabelReindex b.side c.side e.symm
  have hH : Measurable H := hMeas.comp hEinv.measurable
  have hHlp : MemLp (fun x ↦ (H x : ℂ)) ∞ (Measure.pi fun _ : L ↦ native) :=
    hG.comp_measurePreserving hEinv
  have hHSym (σ : Equiv.Perm L) (x : L → Torus b.side ⊕ Torus c.side) : H (x ∘ σ) = H x := by
    let τ : Equiv.Perm N := e.symm.trans (σ.trans e)
    have hComp : ((x ∘ σ) ∘ e.symm) = (x ∘ e.symm) ∘ τ := by
      funext i
      simp [τ, Function.comp_apply]
    exact (congrArg G hComp).trans (hSym τ (x ∘ e.symm))
  have hF : F = exchangeFillingNativeBosonicReindex b.side c.side e U := by
    dsimp only [F, exchangeFillingNativeFockTensor, e, U]
    rw [lp.single_apply_self]
  let V (x : L → Torus b.side ⊕ Torus c.side) := H x * ‖U.val x‖ ^ 2
  have hV : Measurable V := hH.mul ((Lp.stronglyMeasurable U.val).measurable.norm.pow_const (2 : ℕ))
  have hInt := integral_map (μ := Measure.pi fun _ : N ↦ native)
    hE.measurable.aemeasurable hV.aestronglyMeasurable
  rw [hE.map_eq] at hInt
  calc
    _ = ∫ x : N → Torus b.side ⊕ Torus c.side, V (x ∘ e) ∂(Measure.pi fun _ : N ↦ native) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving U.val hE] with x hx
      change (exchangeFillingNativeBosonicReindex b.side c.side e U).val x = U.val (x ∘ e) at hx
      unfold V H
      have hGread : (x ∘ e) ∘ e.symm = x := by
        funext i
        simp only [Function.comp_apply, Equiv.apply_symm_apply]
      rw [hF, hx, hGread]
    _ = ∫ x : L → Torus b.side ⊕ Torus c.side, V x ∂(Measure.pi fun _ : L ↦ native) := hInt.symm
    _ = _ := exchangeFillingNativeBosonicTensor_weightedPosition_eq_physical b c f g hg H hH hHlp hHSym Q hTest

end
end BoseEinstein
