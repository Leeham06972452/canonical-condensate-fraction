import BoseEinstein.CanonicalSubperiodTerminalNativeRouteKernel

/-! # Both endpoint kernels have the same original-root mixture -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

open private toSignedMeasure_finite_scaled_sum from BoseEinstein.CanonicalSubperiodTerminalNativeRouteKernel

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)

local notation "F" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "s" => Sigma.snd (Sigma.fst j)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "τ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd j))
local notation "σ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd (Sigma.snd j)))
local notation "Anchor" => CanonicalSubperiodPairAnchor b j
local notation "Free" => CanonicalFreeMarks D
local notation "Pos" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "E[" c "]" => CanonicalSubperiodPairCellFibre b j c
local notation "tag[" m "]" => canonicalSubperiodPairOriginalRootTag b F s τ σ m
local notation "emb[" c "," root "]" => canonicalSubperiodPairCellRouteEmbedding b j c root
local notation "initial" => canonicalRepresentativeFreeAnchors D τ

private theorem nativeLabelKernel_toSignedMeasure_eq_fixedRootSum
    {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m) (κ : Kernel E[c] (c.1 → Pos))
    [IsMarkovKernel κ] (a : c.1) (e : E[c]) :
    ∃ h : IsFiniteMeasure (canonicalSubperiodPairCellLabelKernel b j c κ a e),
    @Measure.toSignedMeasure _ _ (canonicalSubperiodPairCellLabelKernel b j c κ a e) h =
      (Fintype.card Free : ℝ)⁻¹ • ∑ root : Free,
        deletionCanonicalUniformRouteLaw b tag[root] emb[c, root] a
          (canonicalSubperiodPairCellRouteHeld b j c root e) e.1 e.2.1 (κ e) := by
  have := isMarkovKernel_canonicalSubperiodPairCellLabelKernel b j c κ a
  refine ⟨inferInstance, ?_⟩
  let M (root : Free) := canonicalSubperiodPairCellFixedRootRouteMeasure b j c root a e (κ e)
  choose hM he using (fun root : Free ↦ canonicalSubperiodPairCellFixedRootRouteMeasure_toSignedMeasure
    b j c root a e (κ e))
  let := hM
  have hCard : 0 < (Fintype.card Free : ℝ≥0∞) := by
    let : Nonempty Free := ⟨(initial).symm a.val⟩
    exact_mod_cast (Fintype.card_pos (α := Free))
  obtain ⟨hF, hSigned⟩ := toSignedMeasure_finite_scaled_sum (Fintype.card Free : ℝ≥0∞)⁻¹
    (ENNReal.inv_lt_top.mpr hCard).ne M
  have hEq : canonicalSubperiodPairCellLabelKernel b j c κ a e =
      (Fintype.card Free : ℝ≥0∞)⁻¹ • ∑ root, M root :=
    canonicalSubperiodPairCellLabelKernel_eq_fixedRootSum b j c κ a e
  refine (Measure.toSignedMeasure_congr hEq).trans ?_
  rw [hSigned, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  exact congrArg (fun z : SignedMeasure Ω ↦ (Fintype.card Free : ℝ)⁻¹ • z)
    (Finset.sum_congr rfl fun root _ ↦ he root)

variable (v : Interaction) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "weight" => canonicalSubperiodPairCellEndpointWeight b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "intensity" => canonicalSubperiodTerminalCellIntensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "sampler" => canonicalSubperiodPairCellEndpointSampler b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1700000 in
/-- At positive intensity the endpoint kernel is the common uniform
original-root average of the physically weighted fixed-tag laws that
enter the two-route total variation comparison. -/
theorem canonicalSubperiodPairCellEndpointSampler_toSignedMeasure_eq_fixedRootSum
    {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m) (κ : Kernel E[c] (c.1 → Pos))
    [IsMarkovKernel κ] (site : Child m) {denom : ℝ} (hD : 0 ≤ denom)
    (Q : Set Pos) (fallback : Ω) (e : E[c])
    (hPos : 0 < intensity hm ⟨j, c⟩ site denom Q e) :
    ∃ h : IsFiniteMeasure (sampler hm c κ site denom Q fallback e),
      @Measure.toSignedMeasure _ _ (sampler hm c κ site denom Q fallback e) h =
        (Fintype.card Free : ℝ)⁻¹ • ∑ root : Free, ∑ a : c.1,
          (weight hm c a site denom Q e / intensity hm ⟨j, c⟩ site denom Q e) •
          deletionCanonicalUniformRouteLaw b tag[root] emb[c, root] a
            (canonicalSubperiodPairCellRouteHeld b j c root e) e.1 e.2.1 (κ e) := by
  let K := canonicalSubperiodPairCellLabelKernel b j c κ
  let ρ (a : c.1) := weight hm c a site denom Q e / intensity hm ⟨j, c⟩ site denom Q e
  have hρ (a : c.1) : 0 ≤ ρ a := div_nonneg
    (canonicalSubperiodPairCellEndpointWeight_nonneg b j v hr radius regularity clearance anchorCap visitorCap
      baseline fill hm c a site hD Q e) hPos.le
  have (a : c.1) : IsMarkovKernel (K a) := isMarkovKernel_canonicalSubperiodPairCellLabelKernel b j c κ a
  let M (a : c.1) := (ρ a).toNNReal • K a e
  have (a : c.1) : IsFiniteMeasure (M a) := by unfold M; infer_instance
  have hMeasure : sampler hm c κ site denom Q fallback e = ∑ a, M a := by
    change (if deletionLabelWeight (fun a ↦ weight hm c a site denom Q) e = 0 then _
      else ∑ a, ENNReal.ofReal (ρ a) • K a e) = _
    have hn : deletionLabelWeight (fun a ↦ weight hm c a site denom Q) e ≠ 0 := hPos.ne'
    rw [ite_eq_right hn]
    rfl
  obtain ⟨h, he⟩ := toSignedMeasure_finite_scaled_sum (1 : ℝ≥0∞) (by simp) M
  simp only [one_smul, ENNReal.toReal_one] at h he
  let hFinite : IsFiniteMeasure (sampler hm c κ site denom Q fallback e) := hMeasure.symm ▸ h
  refine ⟨hFinite, (Measure.toSignedMeasure_congr hMeasure).trans (he.trans ?_)⟩
  have hScaled (a : c.1) : (M a).toSignedMeasure =
      ρ a • ((K a) e).toSignedMeasure := by
    rw [show (M a).toSignedMeasure = ((ρ a).toNNReal • (K a e)).toSignedMeasure from rfl,
      Measure.toSignedMeasure_smul, NNReal.smul_def, Real.coe_toNNReal _ (hρ a)]
  simp_rw [hScaled]
  let B (root : Free) (a : c.1) := deletionCanonicalUniformRouteLaw b tag[root] emb[c, root] a
    (canonicalSubperiodPairCellRouteHeld b j c root e) e.1 e.2.1 (κ e)
  have hRoot (a : c.1) : (K a e).toSignedMeasure = (Fintype.card Free : ℝ)⁻¹ • ∑ root : Free, B root a := by
    obtain ⟨_, h⟩ := nativeLabelKernel_toSignedMeasure_eq_fixedRootSum b j c κ a e
    exact h
  simp_rw [hRoot, smul_comm (ρ _) ((Fintype.card Free : ℝ)⁻¹), Finset.smul_sum]
  rw [Finset.sum_comm]

end
end BoseEinstein
