import BoseEinstein.HardSphereGibbs
import OAI.Analysis.HardSphere.FormDomain.HilbertJet

/-!
# Compatibility with OpenAI's hard-sphere Dirichlet form

The two form domains are built from the same smooth Dirichlet tests.
A bosonic eigenform satisfies the full weak equation by permutation
averaging, so its eigenfunction is also an eigenvector of OpenAI's
resolvent on the full labelled Hilbert space.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

set_option maxHeartbeats 1100000

namespace HardSphereCompatibility

open OAI.HardSphere

variable (b : Box) (a : {a : ℝ // 0 < a})

theorem allowed_eq :
    allowed b.particles b.side a.val = hardSphereDomain b a.val := by
  ext X
  exact (mem_hardSphereDomain b a.val X).symm

theorem dirichletDomain_eq :
    dirichletDomain b.particles b.side a.val =
      closure (Set.range (BoseEinstein.SmoothTest.jet (b := b) (v := .hardSphere a))) := by
  unfold dirichletDomain
  congr 1
  ext u
  constructor
  · rintro ⟨f, rfl⟩
    have hspec := f.support_allowed
    rw [allowed_eq b a] at hspec
    exact ⟨⟨f.toFun, f.smooth, hspec, f.memLp, f.partial_memLp⟩, rfl⟩
  · rintro ⟨f, rfl⟩
    have hspec : tsupport f.toFun ⊆ hardSphereDomain b a.val := f.support_allowed
    rw [← allowed_eq b a] at hspec
    exact ⟨⟨f.toFun, f.smooth, HasCompactSupport.of_compactSpace _, hspec, f.memLp, f.partial_memLp⟩, rfl⟩

theorem mem_hardSphereForm_iff {u : BoseEinstein.Jet b} :
    u ∈ formDomain b (.hardSphere a) ↔
      u ∈ dirichletDomain b.particles b.side a.val ∧ bosonic u.1 := by
  rw [dirichletDomain_eq b a]
  rfl

private theorem permute_form_eq {u : BoseEinstein.Jet b}
    (hu : u ∈ formDomain b (.hardSphere a)) (σ : Equiv.Perm (Fin b.particles)) :
    permutationJet σ u = u := by
  have h := (mem_hardSphereForm_iff b a).1 hu
  have hscalar : (permutationJet σ u).1 = u.1 := (bosonic_iff_pullback u.1).1 h.2 σ
  have hpu : permutationJet σ u ∈ formDomain b (.hardSphere a) :=
    (mem_hardSphereForm_iff b a).2 ⟨permutationJet_mem_domain σ h.1, hscalar.symm ▸ h.2⟩
  exact formDomain_eq_of_fst_eq b (.hardSphere a) hpu hu hscalar

private theorem eigenform_full_weakEq (i : HardSphereEigenIndex b a)
    (v : BoseEinstein.Jet b) (hv : v ∈ dirichletDomain b.particles b.side a.val) :
    let u := BoseEinstein.hilbertJetEquiv b (hardSphereEigenform b a i).val
    (∑ p : BoseEinstein.Direction b, ⟪u.2 p, v.2 p⟫_ℂ) =
      (hardSphereEigenenergy b a i : ℂ) * ⟪u.1, v.1⟫_ℂ := by
  let U := hardSphereEigenform b a i
  let u := BoseEinstein.hilbertJetEquiv b U.val
  have hu : u ∈ formDomain b (.hardSphere a) := (mem_hilbertFormDomain b _ _).1 U.property
  have hbos : bosonic u.1 := ((mem_hardSphereForm_iff b a).1 hu).2
  let V : BoseEinstein.Jet b := ∑ σ : Equiv.Perm (Fin b.particles), permutationJet σ v
  have hVd : V ∈ dirichletDomain b.particles b.side a.val := by
    change V ∈ dirichletSubmodule b.particles b.side a.val
    exact Submodule.sum_mem _ (fun σ _ ↦ permutationJet_mem_domain σ hv)
  have hVb : bosonic V.1 := by
    simp only [V, Prod.fst_sum]
    exact bosonic_sum_permutationPullback v.1
  let W : hilbertFormDomain b (.hardSphere a) :=
    ⟨(BoseEinstein.hilbertJetEquiv b).symm V, (mem_hilbertFormDomain b _ _).2 (by
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (mem_hardSphereForm_iff b a).2 ⟨hVd, hVb⟩)⟩
  have hW : BoseEinstein.hilbertJetEquiv b W.val = V :=
    (BoseEinstein.hilbertJetEquiv b).apply_symm_apply V
  have hEq := hardSphereEigenform_weakEq b a i W
  dsimp only at hEq
  rw [hW] at hEq
  change Variational.gradientPairing u V =
    (hardSphereEigenenergy b a i : ℂ) * ⟪u.1, V.1⟫_ℂ at hEq
  have hg (σ : Equiv.Perm (Fin b.particles)) :
      Variational.gradientPairing u (permutationJet σ v) = Variational.gradientPairing u v := by
    calc
      _ = Variational.gradientPairing (permutationJet σ u) (permutationJet σ v) := by
        rw [permute_form_eq b a hu σ]
      _ = _ := gradientPairing_permutationJet σ u v
  have hi (σ : Equiv.Perm (Fin b.particles)) : ⟪u.1, (permutationJet σ v).1⟫_ℂ = ⟪u.1, v.1⟫_ℂ := by
    calc
      _ = ⟪permutationPullback σ u.1, permutationPullback σ v.1⟫_ℂ := by
        rw [(bosonic_iff_pullback u.1).1 hbos σ]
        rfl
      _ = _ := inner_permutationPullback σ u.1 v.1
  simp only [V, gradientPairing_sum_right, hg, Prod.fst_sum, inner_sum, hi,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hEq
  let c : ℂ := Fintype.card (Equiv.Perm (Fin b.particles))
  have hc : c ≠ 0 := by
    change (Fintype.card (Equiv.Perm (Fin b.particles)) : ℂ) ≠ 0
    exact_mod_cast Fintype.card_ne_zero (α := Equiv.Perm (Fin b.particles))
  change Variational.gradientPairing u v = (hardSphereEigenenergy b a i : ℂ) * ⟪u.1, v.1⟫_ℂ
  apply mul_left_cancel₀ hc
  calc
    _ = (hardSphereEigenenergy b a i : ℂ) * (c * ⟪u.1, v.1⟫_ℂ) := hEq
    _ = _ := mul_left_comm _ _ _

/-- The zero extension of a bosonic Dirichlet eigenfunction is an
eigenfunction of the full labelled resolvent. -/
theorem formResolvent_hardSphereEigenvector (i : HardSphereEigenIndex b a) :
    formResolvent b.particles b.side a.val (hardSphereEigenvector b a i).val =
      (i.1.re : ℂ) • (hardSphereEigenvector b a i).val := by
  let U := hardSphereEigenform b a i
  let u := BoseEinstein.hilbertJetEquiv b U.val
  let ψ := (hardSphereEigenvector b a i).val
  have hu : u ∈ formDomain b (.hardSphere a) := (mem_hilbertFormDomain b _ _).1 U.property
  have hψ : u.1 = ψ := congrArg (fun g : HardSphereL2 b a.val ↦ g.val.val)
    (hardSphereFormEmbedding_hardSphereEigenform b a i)
  let e := OAI.HardSphere.hilbertJetEquiv b.particles b.side
  let w : hilbertDomain b.particles b.side a.val :=
    ⟨e.symm u, by
      change e (e.symm u) ∈ dirichletDomain b.particles b.side a.val
      rw [e.apply_symm_apply]
      exact ((mem_hardSphereForm_iff b a).1 hu).1⟩
  have hw : e w.val = u := e.apply_symm_apply u
  let J := scalarEmbedding b.particles b.side a.val
  have hJ (v : hilbertDomain b.particles b.side a.val) : J v = (e v.val).1 := rfl
  have hμ : (i.1.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hardSphereEigenvalue_pos b a i).ne'
  have hAdj : J.adjoint ψ = (i.1.re : ℂ) • w := by
    apply ext_inner_right ℂ
    intro v
    have hv : e v.val ∈ dirichletDomain b.particles b.side a.val := v.property
    have hgrad := eigenform_full_weakEq b a i (e v.val) hv
    change (∑ p : BoseEinstein.Direction b, ⟪u.2 p, (e v.val).2 p⟫_ℂ) =
      (hardSphereEigenenergy b a i : ℂ) * ⟪u.1, (e v.val).1⟫_ℂ at hgrad
    let P (z : BoseEinstein.Jet b) := ⟪z.1, (e v.val).1⟫_ℂ
    let Q (z : BoseEinstein.Jet b) := ∑ p : BoseEinstein.Direction b, ⟪z.2 p, (e v.val).2 p⟫_ℂ
    have hraw : ⟪w, v⟫_ℂ = P (e w.val) + Q (e w.val) :=
      OAI.HardSphere.hilbertJet_inner w.val v.val
    have hpair : P u = ⟪ψ, J v⟫_ℂ :=
      congrArg₂ (fun x y : ConfigurationL2 b ↦ ⟪x, y⟫_ℂ) hψ (hJ v).symm
    have scalar (r : ℝ) (x : ℂ) :
        x + ((r⁻¹ - 1 : ℝ) : ℂ) * x = (r : ℂ)⁻¹ * x := by
      rw [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one]
      ring
    have hinner : ⟪w, v⟫_ℂ = (i.1.re : ℂ)⁻¹ * ⟪ψ, J v⟫_ℂ := calc
      _ = P (e w.val) + Q (e w.val) := hraw
      _ = P u + Q u := congrArg (fun z ↦ P z + Q z) hw
      _ = P u + (hardSphereEigenenergy b a i : ℂ) * P u := congrArg (fun x ↦ P u + x) hgrad
      _ = (i.1.re : ℂ)⁻¹ * P u := scalar i.1.re (P u)
      _ = _ := congrArg (fun x ↦ (i.1.re : ℂ)⁻¹ * x) hpair
    calc
      _ = ⟪ψ, J v⟫_ℂ := J.adjoint_inner_left v ψ
      _ = (i.1.re : ℂ) * ((i.1.re : ℂ)⁻¹ * ⟪ψ, J v⟫_ℂ) := (mul_inv_cancel_left₀ hμ _).symm
      _ = (i.1.re : ℂ) * ⟪w, v⟫_ℂ := (congrArg (fun x ↦ (i.1.re : ℂ) * x) hinner).symm
      _ = _ := by
        simpa only [Complex.conj_ofReal] using (inner_smul_left w v (i.1.re : ℂ)).symm
  change J (J.adjoint ψ) = (i.1.re : ℂ) • ψ
  calc
    _ = J ((i.1.re : ℂ) • w) := congrArg J hAdj
    _ = (i.1.re : ℂ) • J w := map_smul J _ _
    _ = _ := congrArg (fun x : ConfigurationL2 b ↦ (i.1.re : ℂ) • x)
      ((hJ w).trans ((congrArg Prod.fst hw).trans hψ))

end HardSphereCompatibility
end
end BoseEinstein
