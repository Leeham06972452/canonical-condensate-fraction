import BoseEinstein.CuttingDirichletSpectrum
import BoseEinstein.CuttingDirichletCore
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Orthonormal approximation by smooth Dirichlet form trials
-/

namespace BoseEinstein

open Filter Set Topology InnerProductSpace
open scoped InnerProductSpace

noncomputable section

section RelativeGramSchmidt

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]

private def formGramSchmidt (J : V →L[ℂ] H) (f : ι → V) (i : ι) : V :=
  (wellFounded_lt : WellFounded ((· < ·) : ι → ι → Prop)).fix (C := fun _ ↦ V)
    (fun i previous ↦ f i - ∑ j : Finset.Iio i,
      (⟪J (previous j (Finset.mem_Iio.1 j.property)), J (f i)⟫_ℂ /
        (‖J (previous j (Finset.mem_Iio.1 j.property))‖ : ℂ) ^ 2) • previous j (Finset.mem_Iio.1 j.property)) i

private theorem formGramSchmidt_eq (J : V →L[ℂ] H) (f : ι → V) (i : ι) :
    formGramSchmidt J f i = f i - ∑ j : Finset.Iio i,
      (⟪J (formGramSchmidt J f j), J (f i)⟫_ℂ /
        (‖J (formGramSchmidt J f j)‖ : ℂ) ^ 2) • formGramSchmidt J f j := by
  unfold formGramSchmidt
  rw [WellFounded.fix_eq]

private theorem map_formGramSchmidt (J : V →L[ℂ] H) (f : ι → V) (i : ι) :
    J (formGramSchmidt J f i) = gramSchmidt ℂ (J ∘ f) i := by
  refine (wellFounded_lt : WellFounded ((· < ·) : ι → ι → Prop)).induction
    (C := fun i ↦ J (formGramSchmidt J f i) = gramSchmidt ℂ (J ∘ f) i) i ?_
  intro i ih
  rw [formGramSchmidt_eq, map_sub, map_sum, gramSchmidt]
  congr 1
  have hTerm (j : Finset.Iio i) :
      J ((⟪J (formGramSchmidt J f j), J (f i)⟫_ℂ / (‖J (formGramSchmidt J f j)‖ : ℂ) ^ 2) • formGramSchmidt J f j) =
        (ℂ ∙ gramSchmidt ℂ (J ∘ f) j).starProjection ((J ∘ f) i) := by
    rw [map_smul, ih j (Finset.mem_Iio.1 j.property), Submodule.starProjection_singleton, ← Complex.ofReal_pow]
    rfl
  exact Finset.sum_congr rfl (fun j _ ↦ hTerm j)

private theorem formGramSchmidt_mem (J : V →L[ℂ] H) (S : Submodule ℂ V) (f : ι → V)
    (hf : ∀ i, f i ∈ S) (i : ι) : formGramSchmidt J f i ∈ S := by
  refine (wellFounded_lt : WellFounded ((· < ·) : ι → ι → Prop)).induction
    (C := fun i ↦ formGramSchmidt J f i ∈ S) i ?_
  intro i ih
  rw [formGramSchmidt_eq]
  exact S.sub_mem (hf i) (S.sum_mem (fun j _ ↦ S.smul_mem _ (ih j (Finset.mem_Iio.1 j.property))))

private theorem tendsto_formGramSchmidt (J : V →L[ℂ] H) {f : ℕ → ι → V} {u : ι → V}
    (hF : ∀ i, Tendsto (fun m ↦ f m i) atTop (𝓝 (u i)))
    (hO : Orthonormal ℂ (J ∘ u)) (i : ι) :
    Tendsto (fun m ↦ formGramSchmidt J (f m) i) atTop (𝓝 (u i)) := by
  refine (wellFounded_lt : WellFounded ((· < ·) : ι → ι → Prop)).induction
    (C := fun i ↦ Tendsto (fun m ↦ formGramSchmidt J (f m) i) atTop (𝓝 (u i))) i ?_
  intro i ih
  ·
    let a (j : Finset.Iio i) (m : ℕ) := J (formGramSchmidt J (f m) j.val)
    let b (m : ℕ) := J (f m i)
    have hb : Tendsto b atTop (𝓝 (J (u i))) := (J.continuous.tendsto _).comp (hF i)
    have hterm (j : Finset.Iio i) : Tendsto (fun m ↦
        (⟪a j m, b m⟫_ℂ / (‖a j m‖ : ℂ) ^ 2) • formGramSchmidt J (f m) j.val) atTop (𝓝 (0 : V)) := by
      have hj := ih j.val (Finset.mem_Iio.1 j.property)
      have ha : Tendsto (a j) atTop (𝓝 (J (u j.val))) := (J.continuous.tendsto _).comp hj
      have hn : Tendsto (fun m ↦ (‖a j m‖ : ℂ)) atTop (𝓝 (‖J (u j.val)‖ : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp ha.norm
      have ho : ⟪J (u j.val), J (u i)⟫_ℂ = 0 := hO.2 (Finset.mem_Iio.1 j.property).ne
      have h1 : ‖J (u j.val)‖ = 1 := hO.norm_eq_one j.val
      have hne : (‖J (u j.val)‖ : ℂ) ^ 2 ≠ 0 := by rw [h1, Complex.ofReal_one, one_pow]; exact one_ne_zero
      have hCoef := (ha.inner hb).div (hn.pow 2) hne
      rw [ho, zero_div] at hCoef
      change Tendsto (fun m ↦ ⟪a j m, b m⟫_ℂ / (‖a j m‖ : ℂ) ^ 2) atTop (𝓝 0) at hCoef
      simpa only [zero_smul] using hCoef.smul hj
    have hSum := tendsto_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) ↦ hterm j)
    have h := (hF i).sub hSum
    simp only [Finset.sum_const_zero, sub_zero] at h
    refine h.congr (fun m ↦ ?_)
    rw [formGramSchmidt_eq]

private def normalizeFormGramSchmidt (J : V →L[ℂ] H) (f : Fin n → V) (i : Fin n) : V :=
  (‖J (formGramSchmidt J f i)‖ : ℂ)⁻¹ • formGramSchmidt J f i

private theorem map_normalizeFormGramSchmidt (J : V →L[ℂ] H) (f : Fin n → V) (i : Fin n) :
    J (normalizeFormGramSchmidt J f i) = gramSchmidtNormed ℂ (J ∘ f) i := by
  rw [normalizeFormGramSchmidt, map_smul, map_formGramSchmidt, gramSchmidtNormed]
  rfl

private theorem exists_orthonormal_coreSequence_fin (J : V →L[ℂ] H) (S : Submodule ℂ V) (u : Fin n → V)
    (hU : ∀ i, u i ∈ closure (S : Set V)) (hO : Orthonormal ℂ (J ∘ u)) :
    ∃ A : ℕ → Fin n → V, (∀ m i, A m i ∈ S) ∧
      (∀ i, Tendsto (fun m ↦ A m i) atTop (𝓝 (u i))) ∧
      ∀ᶠ m in atTop, Orthonormal ℂ (J ∘ A m) := by
  choose f hf hfT using (fun i ↦ mem_closure_iff_seq_limit.1 (hU i))
  let F (m : ℕ) (i : Fin n) := f i m
  let A (m : ℕ) (i : Fin n) := normalizeFormGramSchmidt J (F m) i
  have hM (m : ℕ) (i : Fin n) : A m i ∈ S :=
    S.smul_mem _ (formGramSchmidt_mem J S (F m) (fun j ↦ hf j m) i)
  have hT (i : Fin n) : Tendsto (fun m ↦ A m i) atTop (𝓝 (u i)) := by
    have hg := tendsto_formGramSchmidt J (f := F) hfT hO i
    have hJ := (J.continuous.tendsto _).comp hg
    have h₀ : ‖J (u i)‖ = 1 := hO.norm_eq_one i
    have hn : Tendsto (fun m ↦ (‖J (formGramSchmidt J (F m) i)‖ : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      have h := (Complex.continuous_ofReal.tendsto _).comp hJ.norm
      change Tendsto (fun m ↦ (‖J (formGramSchmidt J (F m) i)‖ : ℂ)) atTop (𝓝 (‖J (u i)‖ : ℂ)) at h
      rwa [h₀, Complex.ofReal_one] at h
    simpa only [A, normalizeFormGramSchmidt, inv_one, one_smul] using
      (hn.inv₀ (one_ne_zero : (1 : ℂ) ≠ 0)).smul hg
  have hNonzero (i : Fin n) : ∀ᶠ m in atTop, J (A m i) ≠ 0 :=
    ((J.continuous.tendsto _).comp (hT i)).eventually_ne
      (by intro h; have h₀ : ‖J (u i)‖ = 1 := hO.norm_eq_one i; rw [h, norm_zero] at h₀; exact zero_ne_one h₀)
  refine ⟨A, hM, hT, ?_⟩
  filter_upwards [Filter.eventually_all.2 hNonzero] with m hm
  have hMap (i : Fin n) : J (A m i) = gramSchmidtNormed ℂ (J ∘ F m) i :=
    map_normalizeFormGramSchmidt J (F m) i
  let e (i : Fin n) : {i // gramSchmidtNormed ℂ (J ∘ F m) i ≠ 0} := ⟨i, hMap i ▸ hm i⟩
  have he : Function.Injective e := fun _ _ h ↦ congrArg Subtype.val h
  change Orthonormal ℂ (fun i ↦ J (A m i))
  simp_rw [hMap]
  exact (gramSchmidtNormed_orthonormal' (J ∘ F m)).comp e he

/-- A finite family orthonormal after a continuous embedding can be
approximated by families in a dense linear core while keeping orthonormality. -/
theorem exists_orthonormal_coreSequence {I : Type*} [Fintype I] (J : V →L[ℂ] H)
    (S : Submodule ℂ V) (u : I → V) (hU : ∀ i, u i ∈ closure (S : Set V))
    (hO : Orthonormal ℂ (J ∘ u)) :
    ∃ A : ℕ → I → V, (∀ m i, A m i ∈ S) ∧
      (∀ i, Tendsto (fun m ↦ A m i) atTop (𝓝 (u i))) ∧
      ∀ᶠ m in atTop, Orthonormal ℂ (J ∘ A m) := by
  let e := Fintype.equivFin I
  obtain ⟨A, hA, ht, ho⟩ := exists_orthonormal_coreSequence_fin J S (u ∘ e.symm)
    (fun j ↦ hU (e.symm j)) (hO.comp e.symm e.symm.injective)
  refine ⟨fun m i ↦ A m (e i), fun m i ↦ hA m (e i), ?_, ?_⟩
  · intro i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using ht (e i)
  · exact ho.mono (fun m hm ↦ hm.comp e e.injective)

end RelativeGramSchmidt

end
end BoseEinstein
