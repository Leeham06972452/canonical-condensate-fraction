import BoseEinstein.OpenArmSubperiodRelinkCutoff
import BoseEinstein.OpenArmExpansionRelabel

/-! # Selected physical deficit moments survive free-name relinking -/

namespace BoseEinstein.CanonicalSubperiodPair

open MeasureTheory ProbabilityTheory OpenArmFreezeContext OAI.HardSphere
open scoped BigOperators

noncomputable section

variable {b : Box} (τ σ τ' σ' : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
variable (hFrozen : ∀ d i, i ∈ F →
  (subperiodCanonicalAssignment τ σ d).symm i = (subperiodCanonicalAssignment τ' σ' d).symm i)

local notation "A" => subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen
local notation "R" => relinkEdge τ σ τ' σ' F hFrozen
local notation "V" => RemainingArm F
local notation "Lift" => CanonicalSubperiodLift b
local notation "Paths" => (V → Lift)

variable (v : Interaction) (t : ℝ)

theorem relinkedDeficitMoment (H : Finset (Edge τ σ F)) (ν : Measure Paths) :
    (∫ a, ∏ e ∈ H.map (R).toEmbedding, deficit τ' σ' F v t e (fun j ↦ a j.val) ∂ν) =
      ∫ a, ∏ e ∈ H, deficit τ σ F v t e (fun j ↦ a (A j.val)) ∂ν := by
  apply integral_congr_ae
  filter_upwards with a
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro e _
  simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using
    (deficit_relinkEdge τ σ τ' σ' F hFrozen v t (fun j ↦ a (A j)) e)

set_option maxHeartbeats 900000 in
/-- Relinked moments only require matching the lift laws at the
original anchors incident to the chosen family of edges. -/
theorem selectedDeficitMoment_relink (μ ν : Measure Paths) (H : Finset (Edge τ σ F))
    (hμ : iIndepFun (fun (j : V) (a : Paths) ↦ a j) μ)
    (hν : iIndepFun (fun (j : V) (a : Paths) ↦ a j) ν)
    (hMarginal : ∀ j ∈ openArmSupport (ends τ σ F) H,
      μ.map (fun a ↦ a j) = ν.map (fun a ↦ a (A j))) :
    (∫ a, ∏ e ∈ H.map (R).toEmbedding, deficit τ' σ' F v t e (fun j ↦ a j.val) ∂ν) =
      ∫ a, ∏ e ∈ H, deficit τ σ F v t e (fun j ↦ a j.val) ∂μ := by
  let S := openArmSupport (ends τ σ F) H
  let p (a : Paths) (j : S) := a j.val
  let p' (a : Paths) (j : S) := a (A j.val)
  let insert (e : H) (j : ends τ σ F e.val) : S :=
    ⟨j.val, Finset.mem_biUnion.mpr ⟨e.val, e.property, j.property⟩⟩
  let w (a : S → Lift) : ℝ := ∏ e : H, deficit τ σ F v t e.val (fun j ↦ a (insert e j))
  have hw : Measurable w := Finset.measurable_prod _ fun e _ ↦
    (measurable_deficit τ σ F v t e.val).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (insert e j))
  have hp : Measurable p := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
  have hp' : Measurable p' := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (A j.val)
  have hInd : iIndepFun (fun (j : S) (a : Paths) ↦ a j.val) μ :=
    iIndepFun.precomp (g := Subtype.val) Subtype.val_injective hμ
  have hInd' : iIndepFun (fun (j : S) (a : Paths) ↦ a (A j.val)) ν :=
    iIndepFun.precomp (g := fun j : S ↦ A j.val) ((A).injective.comp Subtype.val_injective) hν
  have hMap : μ.map p = ν.map p' := calc
    _ = Measure.pi (fun j : S ↦ μ.map (fun a : Paths ↦ a j.val)) :=
      iIndepFun.map_fun_eq_pi_map (fun j ↦ (measurable_pi_apply j.val).aemeasurable) hInd
    _ = Measure.pi (fun j : S ↦ ν.map (fun a : Paths ↦ a (A j.val))) :=
      congrArg Measure.pi (funext fun j ↦ hMarginal j.val j.property)
    _ = _ := (iIndepFun.map_fun_eq_pi_map (fun j ↦ (measurable_pi_apply (A j.val)).aemeasurable) hInd').symm
  have hμInt : (∫ a, w a ∂μ.map p) = ∫ a, ∏ e ∈ H, deficit τ σ F v t e (fun j ↦ a j.val) ∂μ := by
    rw [integral_map hp.aemeasurable hw.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with a
    exact Finset.prod_attach H (fun e ↦ deficit τ σ F v t e (fun j ↦ a j.val))
  have hνInt : (∫ a, w a ∂ν.map p') = ∫ a, ∏ e ∈ H, deficit τ σ F v t e (fun j ↦ a (A j.val)) ∂ν := by
    rw [integral_map hp'.aemeasurable hw.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with a
    exact Finset.prod_attach H (fun e ↦ deficit τ σ F v t e (fun j ↦ a (A j.val)))
  rw [relinkedDeficitMoment τ σ τ' σ' F hFrozen v t H ν, ← hνInt, ← hMap, hμInt]

/-- The complete positive selection coefficient, including its Bernoulli
weight, follows the physical lifts when only the selected pins agree. -/
theorem selectionWeight_relink (μ ν : Measure Paths) (edges : Finset (Edge τ σ F)) (q : ℝ) (s : V → Bool)
    (hμ : iIndepFun (fun (j : V) (a : Paths) ↦ a j) μ)
    (hν : iIndepFun (fun (j : V) (a : Paths) ↦ a j) ν)
    (hMarginal : ∀ j, s j = true → μ.map (fun a ↦ a j) = ν.map (fun a ↦ a (A j))) :
    cuttingLabelProbability (fun _ ↦ q) (s ∘ (A).symm) *
      armInteractionExpansion (edges.map (R).toEmbedding) (openArmSupport (ends τ' σ' F)) q
        (fun H ↦ ∫ a, ∏ e ∈ H, deficit τ' σ' F v t e (fun j ↦ a j.val) ∂ν) (s ∘ (A).symm) =
      cuttingLabelProbability (fun _ ↦ q) s * armInteractionExpansion edges (openArmSupport (ends τ σ F)) q
        (fun H ↦ ∫ a, ∏ e ∈ H, deficit τ σ F v t e (fun j ↦ a j.val) ∂μ) s := by
  rw [cuttingLabelProbability_relabel (A) q s]
  congr 1
  apply armInteractionExpansion_relabel (A) (R) (ends τ σ F) (ends τ' σ' F)
    (ends_relinkEdge τ σ τ' σ' F hFrozen) edges q s
  intro H _ hSel
  exact selectedDeficitMoment_relink τ σ τ' σ' F hFrozen v t μ ν H hμ hν (fun j hj ↦ hMarginal j (hSel j hj))

end
end BoseEinstein.CanonicalSubperiodPair
