import BoseEinstein.CuttingRetainedForm

/-!
# Smooth approximation inside the Dirichlet cell

The smooth symmetric interior tests are already linear. Consequently the
Dirichlet domain is the graph-norm closure of those tests themselves.
-/

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

private abbrev SmoothBosonic (b : Box) (v : Interaction) (f : SmoothTest b v) : Prop :=
  ∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X

private theorem tsupport_wave_add_subset {b : Box} (f g : Configuration b → ℂ) :
    tsupport (f + g) ⊆ tsupport f ∪ tsupport g := by
  exact (closure_mono (Function.support_add _ _)).trans closure_union.le

private theorem add_mem_cuttingDirichletCore (b : Box) (v : Interaction) (w : ℝ)
    {x y : hilbertFormDomain b v} (hx : x ∈ cuttingDirichletCore b v w)
    (hy : y ∈ cuttingDirichletCore b v w) : x + y ∈ cuttingDirichletCore b v w := by
  obtain ⟨f, hf, hfs, rfl⟩ := hx
  obtain ⟨g, hg, hgs, rfl⟩ := hy
  let u := SmoothTest.ofContDiff b v (f.toFun + g.toFun) (f.smooth.add g.smooth)
    ((tsupport_wave_add_subset _ _).trans (union_subset f.support_allowed g.support_allowed))
  have hu : SmoothBosonic b v u := by
    intro σ X
    change f.toFun (relabelConfiguration b σ X) + g.toFun (relabelConfiguration b σ X) = f.toFun X + g.toFun X
    rw [hf, hg]
  refine ⟨u, hu, (tsupport_wave_add_subset _ _).trans (union_subset hfs hgs), ?_⟩
  apply formEmbedding_injective b v
  apply Subtype.ext
  rw [map_add]
  change (formEmbedding b v (f.toBosonicFormTrial hf)).val + (formEmbedding b v (g.toBosonicFormTrial hg)).val =
    (formEmbedding b v (u.toBosonicFormTrial hu)).val
  rw [SmoothTest.formEmbedding_toBosonicFormTrial, SmoothTest.formEmbedding_toBosonicFormTrial,
    SmoothTest.formEmbedding_toBosonicFormTrial]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add f.jet.1 g.jet.1, f.memLp.coeFn_toLp, g.memLp.coeFn_toLp, u.memLp.coeFn_toLp] with X h hF hG hU
  change (f.jet.1 + g.jet.1) X = u.jet.1 X
  rw [h]
  change f.jet.1 X + g.jet.1 X = u.jet.1 X
  rw [show f.jet.1 X = f.toFun X from hF, show g.jet.1 X = g.toFun X from hG,
    show u.jet.1 X = u.toFun X from hU]
  rfl

private theorem smul_mem_cuttingDirichletCore (b : Box) (v : Interaction) (w : ℝ)
    (z : ℂ) {x : hilbertFormDomain b v} (hx : x ∈ cuttingDirichletCore b v w) :
    z • x ∈ cuttingDirichletCore b v w := by
  obtain ⟨f, hf, hfs, rfl⟩ := hx
  have hs : tsupport (z • f.toFun) ⊆ tsupport f.toFun :=
    tsupport_smul_subset_right (fun _ : Configuration b ↦ z) f.toFun
  let u := SmoothTest.ofContDiff b v (z • f.toFun) (f.smooth.const_smul z) (hs.trans f.support_allowed)
  have hu : SmoothBosonic b v u := by
    intro σ X
    change z • f.toFun (relabelConfiguration b σ X) = z • f.toFun X
    rw [hf]
  refine ⟨u, hu, hs.trans hfs, ?_⟩
  apply formEmbedding_injective b v
  apply Subtype.ext
  rw [map_smul]
  change z • (formEmbedding b v (f.toBosonicFormTrial hf)).val = (formEmbedding b v (u.toBosonicFormTrial hu)).val
  rw [SmoothTest.formEmbedding_toBosonicFormTrial, SmoothTest.formEmbedding_toBosonicFormTrial]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul z f.jet.1, f.memLp.coeFn_toLp, u.memLp.coeFn_toLp] with X h hF hU
  change (z • f.jet.1) X = u.jet.1 X
  rw [h]
  change z • (f.jet.1 X) = u.jet.1 X
  rw [show f.jet.1 X = f.toFun X from hF, show u.jet.1 X = u.toFun X from hU]
  rfl

private theorem zero_mem_cuttingDirichletCore (b : Box) (v : Interaction) (w : ℝ) :
    (0 : hilbertFormDomain b v) ∈ cuttingDirichletCore b v w := by
  have hs : tsupport (0 : Configuration b → ℂ) = ∅ := by simp [tsupport]
  let u := SmoothTest.ofContDiff b v 0 contDiff_const (hs ▸ empty_subset _)
  have hu : SmoothBosonic b v u := fun _ _ ↦ rfl
  refine ⟨u, hu, hs ▸ empty_subset _, ?_⟩
  apply formEmbedding_injective b v
  apply Subtype.ext
  rw [map_zero]
  change (0 : ConfigurationL2 b) = (formEmbedding b v (u.toBosonicFormTrial hu)).val
  rw [SmoothTest.formEmbedding_toBosonicFormTrial]
  exact (MemLp.toLp_zero u.memLp).symm

/-- The interior smooth core is a submodule of the wave-function form domain. -/
def cuttingDirichletSmoothSubmodule (b : Box) (v : Interaction) (w : ℝ) : Submodule ℂ (hilbertFormDomain b v) where
  carrier := cuttingDirichletCore b v w
  zero_mem' := zero_mem_cuttingDirichletCore b v w
  add_mem' := add_mem_cuttingDirichletCore b v w
  smul_mem' := smul_mem_cuttingDirichletCore b v w

theorem coe_cuttingDirichletDomain_eq_closure_core (b : Box) (v : Interaction) (w : ℝ) :
    (cuttingDirichletDomain b v w : Set (HilbertJet b)) =
      closure (Subtype.val '' cuttingDirichletCore b v w) := by
  have h : Submodule.span ℂ (cuttingDirichletCore b v w) = cuttingDirichletSmoothSubmodule b v w :=
    le_antisymm (Submodule.span_le.2 (fun _ hx ↦ hx)) (fun _ hx ↦ Submodule.subset_span hx)
  rw [cuttingDirichletDomain, h, Submodule.topologicalClosure_coe, Submodule.map_coe]
  rfl

end
end BoseEinstein
