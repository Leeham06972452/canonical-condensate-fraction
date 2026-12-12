import BoseEinstein.SampledPathPairing

/-!
# Strong continuity of weighted path propagation

Contractivity and the semigroup law reduce time continuity to the limit
at zero. At zero the free operator converges to the identity and the
bounded potential contributes an error of order elapsed time.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal Topology

noncomputable section

/-- Soft path propagation extended to negative parameters by its value at zero. -/
def softConfigurationHeat (b : Box) (v : BoundedRepulsion) (t : ℝ) :
    ConfigurationL2 b →L[ℂ] ConfigurationL2 b :=
  softPathTransition b v (max 0 t) (le_max_left _ _)

theorem softConfigurationHeat_of_nonneg (b : Box) (v : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t) :
    softConfigurationHeat b v t = softPathTransition b v t ht := by
  let F (r : {r : ℝ // 0 ≤ r}) := softPathTransition b v r r.property
  have he : (⟨max 0 t, le_max_left _ _⟩ : {r : ℝ // 0 ≤ r}) = ⟨t, ht⟩ := Subtype.ext (max_eq_right ht)
  change F ⟨max 0 t, le_max_left _ _⟩ = F ⟨t, ht⟩
  rw [he]

@[simp] theorem softConfigurationHeat_zero (b : Box) (v : BoundedRepulsion) :
    softConfigurationHeat b v 0 = ContinuousLinearMap.id ℂ (ConfigurationL2 b) :=
  (softConfigurationHeat_of_nonneg b v (le_refl 0)).trans (softPathTransition_zero b v)

theorem softConfigurationHeat_norm_le (b : Box) (v : BoundedRepulsion) (t : ℝ) :
    ‖softConfigurationHeat b v t‖ ≤ 1 :=
  softPathTransition_norm_le b v (le_max_left 0 t)

theorem softConfigurationHeat_contraction (b : Box) (v : BoundedRepulsion) (t : ℝ) (g : ConfigurationL2 b) :
    ‖softConfigurationHeat b v t g‖ ≤ ‖g‖ := by
  have h := (ContinuousLinearMap.le_opNorm (softConfigurationHeat b v t) g).trans
    (mul_le_mul_of_nonneg_right (softConfigurationHeat_norm_le b v t) (norm_nonneg g))
  simpa only [one_mul] using h

theorem softConfigurationHeat_add (b : Box) (v : BoundedRepulsion) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    softConfigurationHeat b v (s + t) = (softConfigurationHeat b v s).comp (softConfigurationHeat b v t) := by
  rcases hs.eq_or_lt with hz | hs'
  · subst s
    simp only [zero_add, softConfigurationHeat_zero, ContinuousLinearMap.id_comp]
  rcases ht.eq_or_lt with hz | ht'
  · subst t
    simp only [add_zero, softConfigurationHeat_zero, ContinuousLinearMap.comp_id]
  rw [softConfigurationHeat_of_nonneg b v (add_nonneg hs ht), softConfigurationHeat_of_nonneg b v hs,
    softConfigurationHeat_of_nonneg b v ht, softPathTransition_add b v s t hs' ht']

private theorem continuous_freeTransition_apply (b : Box) (g : ConfigurationL2 b) :
    Continuous (fun t ↦ freeTransition b.particles b.side t g) := by
  let J := (samplePull b 0 0).toContinuousLinearMap
  have hEq (t : ℝ) : freeTransition b.particles b.side t g = J.adjoint (samplePull b t 1 g) := by
    rw [← samplePathPull_endpointPull b t 1 g]
    exact (sampleInitial_adjoint_samplePathPull b t (endpointPull b.particles b.side t 1 g)).symm
  simp_rw [hEq]
  exact J.adjoint.continuous.comp (continuous_samplePull b 1 g)

private theorem freeTransition_zero_apply (b : Box) (v : BoundedRepulsion) (g : ConfigurationL2 b) :
    freeTransition b.particles b.side 0 g = g := by
  obtain ⟨C, hC, hV⟩ := (Interaction.bounded v).pairEnergy_bounded b
  have h := norm_softPathTransition_sub_freeTransition_le b v (le_refl 0) hC hV
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, softPathTransition_zero] at h
  exact DFunLike.congr_fun h.symm g

theorem tendsto_softConfigurationHeat_zero (b : Box) (v : BoundedRepulsion) (g : ConfigurationL2 b) :
    Tendsto (fun t ↦ softConfigurationHeat b v t g) (𝓝 0) (𝓝 g) := by
  let F (t : ℝ) := freeTransition b.particles b.side (max 0 t) g
  obtain ⟨C, hC, hV⟩ := (Interaction.bounded v).pairEnergy_bounded b
  have hBound (t : ℝ) : ‖softConfigurationHeat b v t g - F t‖ ≤ max 0 t * C * ‖g‖ := by
    change ‖(softPathTransition b v (max 0 t) (le_max_left _ _) -
      freeTransition b.particles b.side (max 0 t)) g‖ ≤ _
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_softPathTransition_sub_freeTransition_le b v (le_max_left _ _) hC hV) (norm_nonneg _))
  have hlimit : Tendsto (fun t : ℝ ↦ max 0 t * C * ‖g‖) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ max 0 t * C * ‖g‖) :=
      ((continuous_const.max continuous_id).mul continuous_const).mul continuous_const
    simpa only [ContinuousAt, max_self, zero_mul] using hc.continuousAt (x := (0 : ℝ))
  have hdiff : Tendsto (fun t ↦ softConfigurationHeat b v t g - F t) (𝓝 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimit
        (fun _ ↦ norm_nonneg _) hBound)
  have hf : Continuous F := (continuous_freeTransition_apply b g).comp (continuous_const.max continuous_id)
  have hF : Tendsto F (𝓝 0) (𝓝 g) := by
    simpa only [ContinuousAt, F, max_self, freeTransition_zero_apply b v g] using hf.continuousAt (x := (0 : ℝ))
  simpa only [sub_add_cancel, zero_add] using hdiff.add hF

private theorem norm_softConfigurationHeat_sub_le (b : Box) (v : BoundedRepulsion) (g : ConfigurationL2 b)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖softConfigurationHeat b v s g - softConfigurationHeat b v t g‖ ≤
      ‖softConfigurationHeat b v |s - t| g - g‖ := by
  have hordered (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      ‖softConfigurationHeat b v y g - softConfigurationHeat b v x g‖ ≤
        ‖softConfigurationHeat b v (y - x) g - g‖ := by
    have h := softConfigurationHeat_add b v hx (sub_nonneg.mpr hxy)
    rw [add_sub_cancel] at h
    rw [h, ContinuousLinearMap.comp_apply, ← map_sub]
    exact softConfigurationHeat_contraction b v x _
  rcases le_total s t with hst | hts
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    exact hordered s t hs hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hordered t s ht hts

theorem continuousOn_softConfigurationHeat (b : Box) (v : BoundedRepulsion) (g : ConfigurationL2 b) :
    ContinuousOn (fun t ↦ softConfigurationHeat b v t g) (Ici 0) := by
  intro s hs
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : Continuous (fun t : ℝ ↦ |t - s|) := (continuous_id.sub continuous_const).abs
  have hC : Tendsto (fun t : ℝ ↦ |t - s|) (𝓝[Ici 0] s) (𝓝 0) := by
    have h := hc.continuousAt (x := s)
    exact (by simpa only [ContinuousAt, sub_self, abs_zero] using h :
      Tendsto (fun t : ℝ ↦ |t - s|) (𝓝 s) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have hg := ((tendsto_softConfigurationHeat_zero b v g).comp hC).sub
    (tendsto_const_nhds (x := g) (f := 𝓝[Ici 0] s))
  have hlim : Tendsto (fun t ↦ ‖softConfigurationHeat b v |t - s| g - g‖) (𝓝[Ici 0] s) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, norm_zero] using hg.norm
  have hpos : ∀ᶠ t : ℝ in 𝓝[Ici 0] s, 0 ≤ t := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ ↦ norm_nonneg _)) (hpos.mono (fun _ ht ↦ norm_softConfigurationHeat_sub_le b v g ht hs))

end
end BoseEinstein
