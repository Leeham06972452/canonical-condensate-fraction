import BoseEinstein.WarmTransportAcceptedDrawKernel
import BoseEinstein.OpenArmEndpointProduct

/-! The measured route draw first chooses its path, then draws the
physical label at each site independently given that path. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {E Path Label : Type*} [MeasurableSpace E] [MeasurableSpace Path] [MeasurableSpace Label]
  {Site : Type*} [Fintype Site]

/-- The joint path and original-label draw, with one independent label
kernel for each site. -/
def warmTransportRouteLabelDraw (K : Kernel E Path) [IsMarkovKernel K]
    (draw : Site → Kernel (E × Path) Label) [∀ j, IsMarkovKernel (draw j)] :
    Kernel E (Path × (Site → Label)) :=
  K ⊗ₖ openArmProductKernel draw

instance isMarkovKernel_warmTransportRouteLabelDraw (K : Kernel E Path) [IsMarkovKernel K]
    (draw : Site → Kernel (E × Path) Label) [∀ j, IsMarkovKernel (draw j)] :
    IsMarkovKernel (warmTransportRouteLabelDraw K draw) := by
  unfold warmTransportRouteLabelDraw
  infer_instance

theorem warmTransportRouteLabelDraw_apply (K : Kernel E Path) [IsMarkovKernel K]
    (draw : Site → Kernel (E × Path) Label) [∀ j, IsMarkovKernel (draw j)] (e : E) :
    warmTransportRouteLabelDraw K draw e =
      (K e) ⊗ₘ (openArmProductKernel draw).comap (Prod.mk e) measurable_prodMk_left := by
  rw [warmTransportRouteLabelDraw, Kernel.compProd_apply_eq_compProd_sectR]
  rfl

/-- With measurable singletons, the joint mass is the actual path mass
times the product of the site-specific original-label masses. -/
theorem warmTransportRouteLabelDraw_singleton [MeasurableSingletonClass Path] [MeasurableSingletonClass Label]
    (K : Kernel E Path) [IsMarkovKernel K]
    (draw : Site → Kernel (E × Path) Label) [∀ j, IsMarkovKernel (draw j)]
    (e : E) (p : Path) (a : Site → Label) :
    warmTransportRouteLabelDraw K draw e {⟨p, a⟩} = (K e {p}) * ∏ j, draw j (e, p) {a j} := by
  rw [warmTransportRouteLabelDraw_apply, show ({(p, a)} : Set (Path × (Site → Label))) = {p} ×ˢ {a} by
    ext z
    exact Prod.ext_iff]
  rw [Measure.compProd_apply_prod (measurableSet_singleton p) (measurableSet_singleton a),
    lintegral_singleton, mul_comm]
  change (K e {p}) * (Measure.pi (fun j ↦ draw j (e, p))) {a} = _
  rw [Measure.pi_singleton]

/-- If acceptance depends on the proposed path, drawing the labels
does not change the measured acceptance probability. -/
theorem warmTransportRouteLabelDraw_acceptance (K : Kernel E Path) [IsMarkovKernel K]
    (draw : Site → Kernel (E × Path) Label) [∀ j, IsMarkovKernel (draw j)]
    {A : Set (E × Path)} (hA : MeasurableSet A) (e : E) :
    warmTransportRouteAcceptance (warmTransportRouteLabelDraw K draw)
      ((fun z : E × (Path × (Site → Label)) ↦ (z.1, z.2.1)) ⁻¹' A) e =
      warmTransportRouteAcceptance K A e := by
  let B := Prod.mk e ⁻¹' A
  have hB : MeasurableSet B := measurable_prodMk_left hA
  let J := (openArmProductKernel draw).comap (Prod.mk e) measurable_prodMk_left
  have hMap : ((K e) ⊗ₘ J).map Prod.fst = K e := Measure.fst_compProd (K e) J
  change (warmTransportRouteLabelDraw K draw e).real (Prod.fst ⁻¹' B) = (K e).real B
  rw [warmTransportRouteLabelDraw_apply, Measure.real_def, Measure.real_def]
  exact congrArg ENNReal.toReal (((Measure.map_apply measurable_fst hB).symm).trans
    (congrArg (fun μ : Measure Path ↦ μ B) hMap))

end
end BoseEinstein
