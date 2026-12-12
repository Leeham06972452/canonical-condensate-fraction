import BoseEinstein.CuttingCanonicalEigenjets
import BoseEinstein.CuttingProductL2
import BoseEinstein.SymmetricSmoothFormCore

/-! Product form-core approximation for the physical and auxiliary inputs. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace
noncomputable section

section ProductL2

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

private theorem norm_cutProductL2 (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    ‖cutProductL2 u v‖ = ‖u‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  have h := inner_cutProductL2 u u v v
  simp only [inner_self_eq_norm_sq_to_K] at h
  change (Complex.ofReal ‖cutProductL2 u v‖) ^ 2 = (Complex.ofReal ‖u‖) ^ 2 * (Complex.ofReal ‖v‖) ^ 2 at h
  simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_inj, mul_pow] using h

set_option maxHeartbeats 900000 in
private theorem continuous_cutProductL2 :
    Continuous (fun uv : Lp ℂ 2 μ × Lp ℂ 2 ν ↦ cutProductL2 uv.1 uv.2) := by
  apply continuous_iff_continuousAt.mpr
  intro uv
  let z (ab : Lp ℂ 2 μ × Lp ℂ 2 ν) := cutProductL2 ab.1 ab.2
  change Tendsto z (𝓝 uv) (𝓝 (z uv))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hSq (ab : Lp ℂ 2 μ × Lp ℂ 2 ν) : ‖z ab - z uv‖ ^ 2 =
      (‖ab.1‖ * ‖ab.2‖) ^ 2 - 2 * (⟪ab.1, uv.1⟫_ℂ * ⟪ab.2, uv.2⟫_ℂ).re +
        (‖uv.1‖ * ‖uv.2‖) ^ 2 := by
    dsimp only [z]
    rw [norm_sub_sq (𝕜 := ℂ), inner_cutProductL2, norm_cutProductL2, norm_cutProductL2]
    rfl
  have hFirst : Continuous (fun ab : Lp ℂ 2 μ × Lp ℂ 2 ν ↦ (‖ab.1‖ * ‖ab.2‖) ^ 2) :=
    (continuous_fst.norm.mul continuous_snd.norm).pow 2
  have hI₁ : Continuous (fun ab : Lp ℂ 2 μ × Lp ℂ 2 ν ↦ ⟪ab.1, uv.1⟫_ℂ) :=
    continuous_fst.inner continuous_const
  have hI₂ : Continuous (fun ab : Lp ℂ 2 μ × Lp ℂ 2 ν ↦ ⟪ab.2, uv.2⟫_ℂ) :=
    continuous_snd.inner continuous_const
  have hI : Continuous (fun ab : Lp ℂ 2 μ × Lp ℂ 2 ν ↦ 2 * (⟪ab.1, uv.1⟫_ℂ * ⟪ab.2, uv.2⟫_ℂ).re) :=
    continuous_const.mul (Complex.continuous_re.comp (hI₁.mul hI₂))
  have hCont : Continuous (fun ab : Lp ℂ 2 μ × Lp ℂ 2 ν ↦ ‖z ab - z uv‖ ^ 2) := by
    simp_rw [hSq]
    exact (hFirst.sub hI).add continuous_const
  have hRoot : Continuous (fun ab : Lp ℂ 2 μ × Lp ℂ 2 ν ↦ ‖z ab - z uv‖) := by
    have h := Real.continuous_sqrt.comp hCont
    change Continuous (fun ab ↦ Real.sqrt (‖z ab - z uv‖ ^ 2)) at h
    simpa only [Real.sqrt_sq_eq_abs, abs_norm] using h
  have hT := (hRoot.continuousAt (x := uv)).tendsto
  change Tendsto (fun ab ↦ ‖z ab - z uv‖) (𝓝 uv) (𝓝 ‖z uv - z uv‖) at hT
  rwa [sub_self, norm_zero] at hT

end ProductL2

variable (b c : Box)

local notation "ProductL2" => Lp ℂ 2 (Measure.prod (volume : Measure (Configuration b))
  (volume : Measure (Configuration c)))

/-- The product input wave with its physical and auxiliary derivatives.
Each directional component is the tensor product of the differentiated
factor and the other input wave. -/
def exchangeFillingProductJet (u : Jet b) (v : Jet c) :
    ProductL2 × (Direction b ⊕ Direction c → ProductL2) :=
  (cutProductL2 u.1 v.1, Sum.elim (fun i ↦ cutProductL2 (u.2 i) v.1)
    (fun j ↦ cutProductL2 u.1 (v.2 j)))

/-- Convergence in the two actual form graphs gives convergence of the
product input and all its coordinate derivatives. -/
theorem continuous_exchangeFillingProductJet :
    Continuous (fun x : Jet b × Jet c ↦ exchangeFillingProductJet b c x.1 x.2) := by
  have hw₁ : Continuous (fun x : Jet b × Jet c ↦ x.1.1) := continuous_fst.comp continuous_fst
  have hw₂ : Continuous (fun x : Jet b × Jet c ↦ x.2.1) := continuous_fst.comp continuous_snd
  have hP : Continuous (fun uv : ConfigurationL2 b × ConfigurationL2 c ↦ cutProductL2 uv.1 uv.2) :=
    continuous_cutProductL2
  apply Continuous.prodMk
  · exact hP.comp (hw₁.prodMk hw₂)
  · apply continuous_pi
    intro d
    cases d with
    | inl d =>
      have hd : Continuous (fun x : Jet b × Jet c ↦ x.1.2 d) :=
        (continuous_apply d).comp (continuous_snd.comp continuous_fst)
      exact hP.comp (hd.prodMk hw₂)
    | inr d =>
      have hd : Continuous (fun x : Jet b × Jet c ↦ x.2.2 d) :=
        (continuous_apply d).comp (continuous_snd.comp continuous_snd)
      exact hP.comp (hw₁.prodMk hd)

/-- A physical Gibbs form vector is approximated by pointwise symmetric
smooth tests. For hard spheres these tests have topological support in
the allowed configuration set, as required by the Dirichlet form. -/
theorem exists_exchangeFillingSmoothFormSeq (v : Interaction) {u : Jet b} (hu : u ∈ formDomain b v) :
    ∃ f : ℕ → SmoothTest b v,
      (∀ k (σ : Equiv.Perm (Fin b.particles)) X,
        (f k).toFun (relabelConfiguration b σ X) = (f k).toFun X) ∧
      Tendsto (fun k ↦ (f k).jet) atTop (𝓝 u) := by
  obtain ⟨z, hz, hzu⟩ := mem_closure_iff_seq_limit.mp (mem_closure_symmetricSmoothJets b v hu)
  choose f hf hEq using hz
  exact ⟨f, hf, by simpa only [hEq] using hzu⟩

/-- The bounded-repulsion Gibbs eigenjet has smooth periodic form
approximants with the same particle number and bosonic symmetry. -/
theorem exists_exchangeFillingBoundedEigenCoreSequence (v : BoundedRepulsion) (i : BoundedEigenIndex b v) :
    ∃ f : ℕ → SmoothTest b (.bounded v),
      (∀ k (σ : Equiv.Perm (Fin b.particles)) X,
        (f k).toFun (relabelConfiguration b σ X) = (f k).toFun X) ∧
      Tendsto (fun k ↦ (f k).jet) atTop (𝓝 (boundedEigenJet b v i)) :=
  exists_exchangeFillingSmoothFormSeq b (.bounded v) (boundedEigenJet_mem_formDomain b v i)

/-- The hard-sphere Gibbs eigenjet is approximated within its actual
Dirichlet form core, with the hard-core supports retained. -/
theorem exists_exchangeFillingHardSphereEigenCoreSequence (a : {a : ℝ // 0 < a})
    (i : HardSphereEigenIndex b a) :
    ∃ f : ℕ → SmoothTest b (.hardSphere a),
      (∀ k (σ : Equiv.Perm (Fin b.particles)) X,
        (f k).toFun (relabelConfiguration b σ X) = (f k).toFun X) ∧
      Tendsto (fun k ↦ (f k).jet) atTop (𝓝 (hardSphereEigenJet b a i)) :=
  exists_exchangeFillingSmoothFormSeq b (.hardSphere a) (hardSphereEigenJet_mem_formDomain b a i)

end
end BoseEinstein
