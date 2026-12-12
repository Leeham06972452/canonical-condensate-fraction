import BoseEinstein.OpenArmWholePeriodCanonicalSelectedLaws
import BoseEinstein.OpenArmExpansionRelabel

/-! The selected whole-period coefficient is invariant under free assignments. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical BigOperators

open private openArm_moment_eq_of_support_marginals from BoseEinstein.OpenArmConditionalMarginals

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (D : Finset (Fin b.particles)) (t : s.FreeRootTag)
variable (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)
variable (hFrozen : ∀ i ∈ t.frozen, s.first i.val ∈ D)
variable (hSelected : ∀ j : RemainingArm t.frozen, t.selection j = true → s.first j.val.1.val ∈ D)
variable (a : CanonicalAssignmentFibre D s.first) (c : CanonicalAssignmentFibre D s.second)

local notation "s'" => s.canonicalFibreStitch D a c hFree
local notation "t'" => s.canonicalFibreFreeRootTag D t hFree hFrozen hSelected a c
local notation "L" => s.canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree t.root t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen
local notation "R" => RemainingArm F
local notation "eR" => s.canonicalFibreSurvivorEquiv D t hFree hFrozen hSelected a c
local notation "eE" => s.canonicalFibreMutualEdgeEquiv D t hFree hFrozen hSelected a c
local notation "tag" => s.canonicalFibreRetagArmEquiv D hFree a c

variable [Fintype s.Exterior]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "μ" => s.openRootNormalizedProductKernel t.root v 0 0 r reg clearance cap visitors F fill
local notation "ν" => openRootNormalizedProductKernel (s') (FreeRootTag.root t') v 0 0 r reg clearance cap visitors F fill
local notation "moment" => fun z (H : Finset (MutualEdge s F)) ↦
  ∫ u, ∏ e ∈ H, s.freezeMutualDeficit F v e (fun j ↦ u (Subtype.val j)) ∂(μ z)
local notation "moment'" => fun z (H : Finset (MutualEdge (s') F)) ↦
  ∫ u, ∏ e ∈ H, freezeMutualDeficit (s') F v e (fun j ↦ u (Subtype.val j)) ∂(ν (L z))

set_option maxHeartbeats 1400000 in
/-- Each supported physical moment is unchanged by relinking the free
marks. All random variables inside the moment come from recorded arms. -/
theorem canonicalFibreSelectedMoment_eq (z : Z) (H : Finset (s.MutualEdge F))
    (hSel : ∀ j ∈ openArmSupport Sym2.toFinset H, t.selection j = true) :
    moment' z (H.map (eE).toEmbedding) = moment z H := by
  let X (j : R) (u : R → s.FreezeArm) := u j
  let Y (j : R) (u : R → (s').FreezeArm) := (tag).symm (u (eR j))
  have hX (j : R) : Measurable (X j) := measurable_pi_apply j
  have hY (j : R) : Measurable (Y j) := (tag).symm.measurable.comp (measurable_pi_apply (eR j))
  have hIX : iIndepFun X (μ z) := s.iIndepFun_openRootNormalizedProductKernel t.root v 0 0 r reg clearance cap visitors F fill z
  have hIY : iIndepFun Y (ν (L z)) :=
    ((iIndepFun.precomp (g := eR) (eR).injective
      ((s').iIndepFun_openRootNormalizedProductKernel (t').root v 0 0 r reg clearance cap visitors F fill (L z))).comp
        (fun _ ↦ (tag).symm) fun _ ↦ (tag).symm.measurable)
  have hMarginal (j : R) (hj : j ∈ openArmSupport Sym2.toFinset H) : (μ z).map (X j) = (ν (L z)).map (Y j) := by
    have hTest := s.map_canonicalFibreNormalizedSelectedArm D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill z j (hSel j hj)
    change (μ z).map (fun u ↦ u j) = (ν (L z)).map ((tag).symm ∘ fun u ↦ u (eR j))
    erw [← Measure.map_map (tag).symm.measurable (measurable_pi_apply (eR j)),
      s.map_eval_openRootNormalizedProductKernel t 0 0 r reg clearance cap visitors fill v z j,
      (s').map_eval_openRootNormalizedProductKernel (t') 0 0 r reg clearance cap visitors fill v (L z) (eR j)]
    erw [← hTest, Measure.map_map (tag).symm.measurable (tag).measurable]
    simp only [MeasurableEquiv.symm_comp_self, Measure.map_id]
  have hMoment := openArm_moment_eq_of_support_marginals (A := fun _ : R ↦ s.FreezeArm)
    Sym2.toFinset H (s.freezeMutualDeficit F v) (s.measurable_freezeMutualDeficit F v)
    X Y hX hY hIX hIY hMarginal
  refine Eq.trans ?_ hMoment.symm
  apply integral_congr_ae
  filter_upwards with u
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro e _
  change (s').freezeMutualDeficit F v (Sym2.map eR e) (fun j ↦ u j.val) =
    s.freezeMutualDeficit F v e (fun j ↦ Y j.val u)
  have hDef := s.canonicalFibreFreezeMutualDeficit_eq D t hFree hFrozen hSelected a c v 0 0 z e (fun j ↦ Y j u)
  change (s').freezeMutualDeficit F v (Sym2.map eR e)
    (fun j ↦ (tag) ((tag).symm (u (eR ((eR).symm j.val))))) = _ at hDef
  exact (congrArg ((s').freezeMutualDeficit F v (Sym2.map eR e))
    (funext fun j ↦ ((tag).apply_symm_apply _).trans
      (congrArg u ((eR).apply_symm_apply j.val)))).symm.trans hDef

set_option maxHeartbeats 1600000 in
/-- The actual positive expansion coefficient is a function of the
recorded selection and physical paths, independently of free assignments. -/
theorem canonicalFibreOpenRootSelectionWeight_eq (z : Z) (q : ℝ) :
    (s').openRootSelectionWeight (t').root v 0 0 r reg clearance cap visitors F fill (L z) q (t').selection =
      s.openRootSelectionWeight t.root v 0 0 r reg clearance cap visitors F fill z q t.selection := by
  let A : R ≃ R := eR
  let B : Sym2 R ≃ Sym2 R := eE
  let ends : Sym2 R → Finset R := Sym2.toFinset
  let oldMoment : Finset (Sym2 R) → ℝ := moment z
  let newMoment : Finset (Sym2 R) → ℝ := moment' z
  have hSel : t.selection ∘ A.symm = t.selection := by
    funext j
    obtain ⟨i, rfl⟩ := A.surjective j
    change t.selection (A.symm (A i)) = t.selection (A i)
    rw [A.symm_apply_apply]
    exact (s.canonicalFibreSurvivorEquiv_selection D t hFree hFrozen hSelected a c i).symm
  let edges : Finset (Sym2 R) := s.openRootObservedCutoff t.root 0 r cap F z
  let newEdges : Finset (Sym2 R) := (s').openRootObservedCutoff (t').root 0 r cap F (L z)
  have hGraph : edges.map B.toEmbedding = newEdges :=
    s.canonicalFibreOpenRootObservedCutoff_map D t hFree hFrozen hSelected a c r cap 0 z
  have hEnds (e : Sym2 R) : ends (B e) = (ends e).map A.toEmbedding :=
    s.canonicalFibreMutualEdgeEquiv_ends D t hFree hFrozen hSelected a c e
  have hMoment (H : Finset (Sym2 R)) (_hH : H ⊆ edges)
      (h : ∀ j ∈ openArmSupport ends H, t.selection j = true) :
      newMoment (H.map B.toEmbedding) = oldMoment H :=
    s.canonicalFibreSelectedMoment_eq D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill z H h
  have hExpand := armInteractionExpansion_relabel A B ends ends hEnds edges q t.selection oldMoment newMoment hMoment
  rw [hGraph, hSel] at hExpand
  exact congrArg ((cuttingLabelProbability (fun _ ↦ q) t.selection) * ·) hExpand

end
end BoseEinstein.OpenArmWholePeriodStitch
