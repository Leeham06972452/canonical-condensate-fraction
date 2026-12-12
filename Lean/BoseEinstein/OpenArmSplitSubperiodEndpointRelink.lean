import BoseEinstein.OpenArmSplitSubperiodEndpointModel
import BoseEinstein.OpenArmSubperiodRelinkTested

/-! # The normalized split endpoint kernels under free relinking -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

variable (b : Box) (root : Fin b.particles) (v : Interaction) {r : ℝ} (hr : 0 < r)
variable (τ σ τ' σ' : Equiv.Perm (Fin b.particles))
variable (F : Finset (Fin b.particles)) (hRoot : root ∉ F)
variable (hFrozen : ∀ d i, i ∈ F →
  (subperiodCanonicalAssignment τ σ d).symm i = (subperiodCanonicalAssignment τ' σ' d).symm i)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

include hRoot in
/-- Even the reference fallback at zero tested mass is attached only to
the original anchor, side and endpoint, so relinking preserves the normalized
conditional measure on every fibre. -/
theorem subperiodSplitRecordedArmKernel_relink
    (z : SubperiodSplitFrozenArray b root F) (j : RemainingArm F) (t : Torus b.side) :
    let k := subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen j
    subperiodSplitRecordedArmKernel b root v hr τ σ Finset.univ F radius regularity clearance
        anchorCap visitorCap baseline fill j (z, t) =
      subperiodSplitRecordedArmKernel b root v hr τ' σ' Finset.univ F radius regularity clearance
        anchorCap visitorCap baseline fill k (z, t) := by
  intro k
  let p := subperiodSplitEndpointObservation b root F z (fun _ ↦ t)
  have hEnds (i : RemainingArm F) :
      subperiodSplitMarkPosition b root p.1.1 p.1.2 p.2.1 i.val.1 i.val.2 = t :=
    subperiodSplitEndpointObservation_mark_live b root F z (fun _ ↦ t) i
  have hEnd := (hEnds j).trans (hEnds k).symm
  simp only [subperiodSplitRecordedArmKernel, Kernel.comap_apply]
  change subperiodSplitAcceptedArmKernel b root v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill j ((p.1.1, p.1.2), p.2) =
    subperiodSplitAcceptedArmKernel b root v hr τ' σ' Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill k ((p.1.1, p.1.2), p.2)
  rw [subperiodSplitAcceptedArmKernel_apply, subperiodSplitAcceptedArmKernel_apply]
  have hTest := subperiodSplitTestedArmMeasure_relink b root p.1.1 p.1.2 r radius regularity clearance
    anchorCap visitorCap p.1.1 p.1.2 F hRoot baseline fill τ σ τ' σ' hFrozen v hr p.2 j hEnd
  have hTag : subperiodCanonicalAnchorTag τ' σ' k.val = subperiodCanonicalAnchorTag τ σ j.val :=
    subperiodCanonicalAnchorTag_relink τ σ τ' σ' j.val
  have hSide : k.val.2 = j.val.2 := rfl
  have hKernel : subperiodSplitLiftedKernel b hr root τ σ p.1.1 p.1.2 j.val p.2.1 =
      subperiodSplitLiftedKernel b hr root τ' σ' p.1.1 p.1.2 k.val p.2.1 := by
    simp only [subperiodSplitLiftedKernel, Kernel.comap_apply, subperiodSplitArmPins_eq_observed,
      hTag, hSide, hEnds j, show subperiodSplitMarkPosition b root p.1.1 p.1.2 p.2.1 k.val.1 j.val.2 = t
        from hSide ▸ hEnds k]
  exact congrArg₂ (fun (M K : Measure (SubperiodSplitArm b)) ↦
    if M Set.univ = 0 then K else (M Set.univ)⁻¹ • M) hTest hKernel

include hRoot in
/-- The individual marginals in the physical split endpoint model agree
after relinking as soon as the selected endpoints agree. The choice of
the other endpoint coordinates is immaterial. -/
theorem subperiodSplitEndpointModel_map_eval_relink
    (z : SubperiodSplitFrozenArray b root F)
    (E : Finset (CanonicalSubperiodPair.Edge τ σ F)) (E' : Finset (CanonicalSubperiodPair.Edge τ' σ' F))
    (u u' : SubperiodSplitEndpointIndex root F → Torus b.side) (j : RemainingArm F)
    (hEnd : let k := subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen j
      u (subperiodSplitEndpointIndex b root F j) = u' (subperiodSplitEndpointIndex b root F k)) :
    let k := subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen j
    let m := subperiodSplitEndpointModel b root v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill E z
    let m' := subperiodSplitEndpointModel b root v hr τ' σ' Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill E' z
    (m.sample u).map (fun a ↦ a j) = (m'.sample u').map (fun a ↦ a k) := by
  intro k m m'
  change ((openArmProductKernel (A := fun _ : RemainingArm F ↦ SubperiodSplitArm b) _) u).map (fun a ↦ a j) =
    ((openArmProductKernel (A := fun _ : RemainingArm F ↦ SubperiodSplitArm b) _) u').map (fun a ↦ a k)
  rw [openArmProductKernel_map_eval, openArmProductKernel_map_eval]
  simp only [Kernel.comap_apply]
  rw [← show u (subperiodSplitEndpointIndex b root F j) = u' (subperiodSplitEndpointIndex b root F k) from hEnd]
  exact subperiodSplitRecordedArmKernel_relink b root v hr τ σ τ' σ' F hRoot hFrozen
    radius regularity clearance anchorCap visitorCap baseline fill z j _

end
end BoseEinstein
