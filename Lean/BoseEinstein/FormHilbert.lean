import BoseEinstein.FourierGradient
import BoseEinstein.HardSphereSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Hilbert space of gradient jets

The smooth tests generate a closed form domain in the Hilbert norm of the
wavefunction and its first derivatives. The Fourier gradient identity makes
the wavefunction projection injective.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem coordinateDerivative_add (b : Box) {f g : Configuration b → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : LiftedConfiguration b ↦ f (projectConfiguration b Y)))
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : LiftedConfiguration b ↦ g (projectConfiguration b Y)))
    (p : Direction b) :
    coordinateDerivative b (f + g) p = coordinateDerivative b f p + coordinateDerivative b g p := by
  funext X
  simp only [coordinateDerivative, Pi.add_apply]
  rw [fderiv_fun_add (hf.differentiable (by simp)).differentiableAt
    (hg.differentiable (by simp)).differentiableAt]
  rfl

private theorem coordinateDerivative_smul (b : Box) (c : ℂ) {f : Configuration b → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : LiftedConfiguration b ↦ f (projectConfiguration b Y)))
    (p : Direction b) :
    coordinateDerivative b (c • f) p = c • coordinateDerivative b f p := by
  funext X
  simp only [coordinateDerivative, Pi.smul_apply]
  rw [fderiv_fun_const_smul (hf.differentiable (by simp)).differentiableAt c]
  rfl

private theorem coordinateDerivative_zero (b : Box) (p : Direction b) :
    coordinateDerivative b 0 p = 0 := by
  funext X
  simp [coordinateDerivative]

set_option maxHeartbeats 400000 in
/-- The jets of smooth tests before closure. -/
def smoothJetSubmodule (b : Box) (v : Interaction) : Submodule ℂ (Jet b) where
  carrier := Set.range (SmoothTest.jet (b := b) (v := v))
  zero_mem' := by
    have h₀ : MemLp (0 : Configuration b → ℂ) 2 volume := MemLp.zero
    let f : SmoothTest b v :=
      ⟨0, contDiff_const, by simp, h₀, fun p ↦ coordinateDerivative_zero b p |>.symm ▸ h₀⟩
    refine ⟨f, Prod.ext ?_ (funext fun p ↦ ?_)⟩
    · exact MemLp.toLp_zero h₀
    · refine (MemLp.toLp_congr (f.partial_memLp p) h₀ (Filter.EventuallyEq.of_eq (coordinateDerivative_zero b p))).trans ?_
      exact MemLp.toLp_zero h₀
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    let h : SmoothTest b v :=
      ⟨f.toFun + g.toFun, f.smooth.add g.smooth,
        (closure_mono (Function.support_add _ _)).trans <| by
          rw [closure_union]
          exact Set.union_subset f.support_allowed g.support_allowed,
        f.memLp.add g.memLp, fun p ↦
          (coordinateDerivative_add b f.smooth g.smooth p).symm ▸ (f.partial_memLp p).add (g.partial_memLp p)⟩
    refine ⟨h, Prod.ext (MemLp.toLp_add f.memLp g.memLp) (funext fun p ↦ ?_)⟩
    exact (MemLp.toLp_congr (h.partial_memLp p) ((f.partial_memLp p).add (g.partial_memLp p))
      (Filter.EventuallyEq.of_eq (coordinateDerivative_add b f.smooth g.smooth p))).trans
        (MemLp.toLp_add (f.partial_memLp p) (g.partial_memLp p))
  smul_mem' := by
    rintro c _ ⟨f, rfl⟩
    let h : SmoothTest b v :=
      ⟨c • f.toFun, f.smooth.const_smul c,
        (tsupport_smul_subset_right (fun _ : Configuration b ↦ c) f.toFun).trans f.support_allowed, f.memLp.const_smul c, fun p ↦
          (coordinateDerivative_smul b c f.smooth p).symm ▸ (f.partial_memLp p).const_smul c⟩
    refine ⟨h, Prod.ext (MemLp.toLp_const_smul c f.memLp) (funext fun p ↦ ?_)⟩
    exact (MemLp.toLp_congr (h.partial_memLp p) ((f.partial_memLp p).const_smul c)
      (Filter.EventuallyEq.of_eq (coordinateDerivative_smul b c f.smooth p))).trans
        (MemLp.toLp_const_smul c (f.partial_memLp p))

private def closedJetSubmodule (b : Box) (v : Interaction) : Submodule ℂ (Jet b) :=
  (smoothJetSubmodule b v).topologicalClosure ⊓
    (bosonicSubmodule b).comap (LinearMap.fst ℂ _ _)

@[simp] private theorem mem_closedJetSubmodule (b : Box) (v : Interaction) (u : Jet b) :
    u ∈ closedJetSubmodule b v ↔ u ∈ formDomain b v := by
  change _ ∧ u.1 ∈ bosonicSubmodule b ↔ _
  rw [mem_bosonicSubmodule]
  rfl

private theorem isClosed_closedJetSubmodule (b : Box) (v : Interaction) :
    IsClosed (closedJetSubmodule b v : Set (Jet b)) :=
  (smoothJetSubmodule b v).isClosed_topologicalClosure.inter
    ((isClosed_bosonicSubmodule b).preimage continuous_fst)

abbrev HilbertJet (b : Box) := PiLp 2 (fun _ : Option (Direction b) ↦ ConfigurationL2 b)

private def optionJetEquiv (b : Box) :
    (Option (Direction b) → ConfigurationL2 b) ≃L[ℂ] Jet b where
  toLinearEquiv := LinearEquiv.piOptionEquivProd ℂ
  continuous_toFun := (continuous_apply none).prodMk (continuous_pi (fun p ↦ continuous_apply (some p)))
  continuous_invFun := continuous_pi fun p ↦ by
    cases p with
    | none => exact continuous_fst
    | some p => exact (continuous_apply p).comp continuous_snd

/-- The Hilbert norm of the finite gradient graph gives its usual topology. -/
def hilbertJetEquiv (b : Box) : HilbertJet b ≃L[ℂ] Jet b :=
  (PiLp.continuousLinearEquiv 2 ℂ _).trans (optionJetEquiv b)

theorem hilbertJet_inner {b : Box} (u w : HilbertJet b) :
    ⟪u, w⟫_ℂ = ⟪(hilbertJetEquiv b u).1, (hilbertJetEquiv b w).1⟫_ℂ +
      ∑ p : Direction b, ⟪(hilbertJetEquiv b u).2 p, (hilbertJetEquiv b w).2 p⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_option]
  rfl

theorem hilbertJet_norm_sq {b : Box} (u : HilbertJet b) :
    ‖u‖ ^ 2 = ‖(hilbertJetEquiv b u).1‖ ^ 2 + ∑ p : Direction b, ‖(hilbertJetEquiv b u).2 p‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  rfl

/-- The closed gradient domain, with the graph norm. -/
def hilbertFormDomain (b : Box) (v : Interaction) : Submodule ℂ (HilbertJet b) :=
  (closedJetSubmodule b v).comap (hilbertJetEquiv b).toLinearMap

theorem mem_hilbertFormDomain (b : Box) (v : Interaction) (u : HilbertJet b) :
    u ∈ hilbertFormDomain b v ↔ hilbertJetEquiv b u ∈ formDomain b v :=
  mem_closedJetSubmodule b v _

theorem isClosed_hilbertFormDomain (b : Box) (v : Interaction) :
    IsClosed (hilbertFormDomain b v : Set (HilbertJet b)) :=
  (isClosed_closedJetSubmodule b v).preimage (hilbertJetEquiv b).continuous

instance (b : Box) (v : Interaction) : CompleteSpace (hilbertFormDomain b v) :=
  (isClosed_hilbertFormDomain b v).isComplete.completeSpace_coe

/-- The wavefunction component of a jet in the bosonic form domain. -/
def formEmbedding (b : Box) (v : Interaction) : hilbertFormDomain b v →L[ℂ] BosonicL2 b :=
  ((ContinuousLinearMap.fst ℂ _ _).comp ((hilbertJetEquiv b).toContinuousLinearMap.comp
    (hilbertFormDomain b v).subtypeL)).codRestrict (bosonicSubmodule b) fun u ↦
      (mem_bosonicSubmodule b _).2 ((mem_hilbertFormDomain b v u.val).1 u.property).2

theorem formEmbedding_val (b : Box) (v : Interaction) (u : hilbertFormDomain b v) :
    (formEmbedding b v u).val = (hilbertJetEquiv b u.val).1 := rfl

theorem formEmbedding_injective (b : Box) (v : Interaction) :
    Function.Injective (formEmbedding b v) := by
  intro u w huw
  apply Subtype.ext
  apply (hilbertJetEquiv b).injective
  exact formDomain_eq_of_fst_eq b v ((mem_hilbertFormDomain b v u.val).1 u.property)
    ((mem_hilbertFormDomain b v w.val).1 w.property) (congrArg Subtype.val huw)

end
end BoseEinstein
