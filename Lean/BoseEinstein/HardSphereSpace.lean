import BoseEinstein.BosonicSpace
import Mathlib.MeasureTheory.Function.Holder

/-!
# The symmetric hard-sphere configuration space

The collision-free region is invariant under particle relabelling. The
bosonic functions supported in that region form a closed Hilbert subspace by
zero extension.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

theorem torusDistance_comm (L : SideLength) (x y : Torus L) :
    torusDistance L x y = torusDistance L y x := by
  unfold torusDistance
  congr 1
  exact Finset.sum_congr rfl (fun j _ ↦ by rw [dist_comm])

theorem mem_hardSphereDomain_iff_ne (b : Box) (a : ℝ) (X : Configuration b) :
    X ∈ hardSphereDomain b a ↔
      ∀ i j : Fin b.particles, i ≠ j → a < torusDistance b.side (X i) (X j) := by
  rw [mem_hardSphereDomain]
  constructor
  · intro h i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h i j hlt
    · rw [torusDistance_comm]
      exact h j i hgt
  · intro h i j hij
    exact h i j hij.ne

theorem relabelConfiguration_mem_hardSphereDomain (b : Box) (a : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
    relabelConfiguration b σ X ∈ hardSphereDomain b a ↔ X ∈ hardSphereDomain b a := by
  simp only [mem_hardSphereDomain_iff_ne, relabelConfiguration_apply]
  constructor
  · intro h i j hij
    simpa only [Equiv.apply_symm_apply] using h (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
  · intro h i j hij
    exact h (σ i) (σ j) (σ.injective.ne hij)

private def hardSphereExterior (b : Box) (a : ℝ) : Configuration b → ℂ :=
  (hardSphereDomain b a)ᶜ.indicator (fun _ ↦ 1)

private theorem hardSphereExterior_memLp (b : Box) (a : ℝ) :
    MemLp (hardSphereExterior b a) ∞ (volume : Measure (Configuration b)) := by
  have h := (isOpen_hardSphereDomain b a).measurableSet.compl
  refine memLp_top_of_bound (measurable_const.indicator h).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun X ↦ by
    by_cases hX : X ∈ hardSphereDomain b a <;> simp [hardSphereExterior, hX]

private def hardSphereExteriorOperator (b : Box) (a : ℝ) :
    ConfigurationL2 b →L[ℂ] ConfigurationL2 b :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 ((hardSphereExterior_memLp b a).toLp _)

private theorem hardSphereExteriorOperator_ae_eq (b : Box) (a : ℝ) (ψ : ConfigurationL2 b) :
    hardSphereExteriorOperator b a ψ =ᵐ[volume] fun X ↦ hardSphereExterior b a X * ψ X := by
  refine ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) ((hardSphereExterior_memLp b a).toLp _) ψ).trans ?_
  filter_upwards [(hardSphereExterior_memLp b a).coeFn_toLp] with X hX
  change (hardSphereExterior_memLp b a).toLp (hardSphereExterior b a) X * ψ X = _
  rw [hX]

/-- Bosonic functions that vanish almost everywhere on the forbidden configurations. -/
def hardSphereSubmodule (b : Box) (a : ℝ) : Submodule ℂ (BosonicL2 b) :=
  ((hardSphereExteriorOperator b a).comp (bosonicSubmodule b).subtypeL).ker

abbrev HardSphereL2 (b : Box) (a : ℝ) := hardSphereSubmodule b a

instance hardSphereNormedAddCommGroup (b : Box) (a : ℝ) :
    NormedAddCommGroup (HardSphereL2 b a) :=
  Submodule.normedAddCommGroup (hardSphereSubmodule b a)

instance hardSphereInnerProductSpace (b : Box) (a : ℝ) :
    InnerProductSpace ℂ (HardSphereL2 b a) :=
  Submodule.innerProductSpace (hardSphereSubmodule b a)

theorem isClosed_hardSphereSubmodule (b : Box) (a : ℝ) :
    IsClosed (hardSphereSubmodule b a : Set (BosonicL2 b)) :=
  ((hardSphereExteriorOperator b a).comp (bosonicSubmodule b).subtypeL).isClosed_ker

instance (b : Box) (a : ℝ) : CompleteSpace (HardSphereL2 b a) :=
  (isClosed_hardSphereSubmodule b a).isComplete.completeSpace_coe

private theorem hardSphereExteriorOperator_eq_zero_iff (b : Box) (a : ℝ) (ψ : ConfigurationL2 b) :
    hardSphereExteriorOperator b a ψ = 0 ↔
      ∀ᵐ X ∂(volume : Measure (Configuration b)), X ∉ hardSphereDomain b a → ψ X = 0 := by
  have he := hardSphereExteriorOperator_ae_eq b a ψ
  constructor
  · intro h
    rw [h] at he
    filter_upwards [he, Lp.coeFn_zero ℂ (2 : ℝ≥0∞) (volume : Measure (Configuration b))] with X hX hz hdom
    have hind : hardSphereExterior b a X = 1 := Set.indicator_of_mem hdom _
    simpa only [hind, one_mul, hz, Pi.zero_apply] using hX.symm
  · intro h
    apply Lp.ext
    filter_upwards [he, h, Lp.coeFn_zero ℂ (2 : ℝ≥0∞) (volume : Measure (Configuration b))] with X hX h0 hz
    rw [hX, hz]
    by_cases hdom : X ∈ hardSphereDomain b a
    · simp [hardSphereExterior, hdom]
    · rw [h0 hdom, mul_zero, Pi.zero_apply]

theorem mem_hardSphereSubmodule (b : Box) (a : ℝ) (ψ : BosonicL2 b) :
    ψ ∈ hardSphereSubmodule b a ↔
      ∀ᵐ X ∂(volume : Measure (Configuration b)), X ∉ hardSphereDomain b a → ψ.val X = 0 :=
  hardSphereExteriorOperator_eq_zero_iff b a ψ.val

theorem formDomain_supported_hardSphere (b : Box) (a : {a : ℝ // 0 < a}) (u : Jet b)
    (hu : u ∈ formDomain b (.hardSphere a)) : ∃ ψ : HardSphereL2 b a.val, ψ.val.val = u.1 := by
  let A : Jet b →L[ℂ] ConfigurationL2 b :=
    (hardSphereExteriorOperator b a.val).comp (ContinuousLinearMap.fst ℂ _ _)
  have hs : Set.range (SmoothTest.jet (b := b) (v := .hardSphere a)) ⊆ (A.ker : Set (Jet b)) := by
    rintro _ ⟨f, rfl⟩
    change hardSphereExteriorOperator b a.val (f.memLp.toLp f.toFun) = 0
    apply (hardSphereExteriorOperator_eq_zero_iff b a.val _).2
    filter_upwards [f.memLp.coeFn_toLp] with X hX hdom
    rw [hX]
    by_contra hn
    exact hdom (f.support_allowed (subset_tsupport _ hn))
  have hz : u ∈ A.ker := closure_minimal hs A.isClosed_ker hu.1
  let ψ : BosonicL2 b := ⟨u.1, (mem_bosonicSubmodule b _).2 hu.2⟩
  exact ⟨⟨ψ, hz⟩, rfl⟩

end
end BoseEinstein
