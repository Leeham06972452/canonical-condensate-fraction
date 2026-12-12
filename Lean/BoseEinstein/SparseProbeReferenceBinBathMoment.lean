import BoseEinstein.SparseProbeReferenceBinCoupling

/-! The reference proposal needs no additional path moment assumption
in the cubic physical bath-contact bound. -/

namespace BoseEinstein

open Finset MeasureTheory ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal

noncomputable section

theorem sparseProbeReferenceOscillation_memLp {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp sparseProbeReferenceOscillation p sparseProbeReferenceNoiseLaw := by
  unfold sparseProbeReferenceOscillation
  apply memLp_finsetSum
  intro j _
  let G := gaussianReal 0 1
  have hEval : MeasurePreserving (fun ω : SparseProbeReferenceNoise ↦ ω j)
      sparseProbeReferenceNoiseLaw ((G.prod G).prod bridgeLaw) :=
    measurePreserving_eval (fun _ : Fin 3 ↦ (G.prod G).prod bridgeLaw) j
  have hA : MeasurePreserving (fun ω : SparseProbeReferenceNoise ↦ (ω j).1.2)
      sparseProbeReferenceNoiseLaw G :=
    measurePreserving_snd.comp (measurePreserving_fst.comp hEval)
  have hB : MeasurePreserving (fun ω : SparseProbeReferenceNoise ↦ (ω j).2)
      sparseProbeReferenceNoiseLaw bridgeLaw := measurePreserving_snd.comp hEval
  have hG : MemLp (id : ℝ → ℝ) p G := IsGaussian.memLp_id G p hp
  have hPath : MemLp (id : C(Time, ℝ) → C(Time, ℝ)) p bridgeLaw := IsGaussian.memLp_id bridgeLaw p hp
  convert (hG.norm.comp_measurePreserving hA).add (hPath.norm.comp_measurePreserving hB) using 1
  funext ω
  simp only [Pi.add_apply, Function.comp_apply, id_eq, Real.norm_eq_abs]

private theorem sparseProbeReferenceOscillation_measurable : Measurable sparseProbeReferenceOscillation := by
  unfold sparseProbeReferenceOscillation
  exact Finset.measurable_sum _ fun j _ ↦
    (measurable_pi_apply j).fst.snd.abs.add (measurable_pi_apply j).snd.norm

private theorem sparseProbe_referenceNormCube_finite (R₀ Γ : ℝ) (hR₀ : 0 ≤ R₀) (hΓ : 0 ≤ Γ) :
    (∫⁻ p, ENNReal.ofReal ((1 + R₀ + 3 * Γ * sparseProbeReferenceOscillation p) ^ 3)
      ∂sparseProbeReferenceNoiseLaw) ≠ ∞ := by
  let f (p : SparseProbeReferenceNoise) := 1 + R₀ + 3 * Γ * sparseProbeReferenceOscillation p
  have hF₁ : MemLp (fun _ : SparseProbeReferenceNoise ↦ 1 + R₀) 3 sparseProbeReferenceNoiseLaw := memLp_const _
  have hF₂ : MemLp (fun p ↦ 3 * Γ * sparseProbeReferenceOscillation p) 3 sparseProbeReferenceNoiseLaw :=
    (sparseProbeReferenceOscillation_memLp (by norm_num : (3 : ℝ≥0∞) ≠ ∞)).const_mul (3 * Γ)
  have hF : MemLp f 3 sparseProbeReferenceNoiseLaw := hF₁.add hF₂
  have hf (p : SparseProbeReferenceNoise) : 0 ≤ f p := by
    unfold f
    have h := sparseProbeReferenceOscillation_nonneg p
    positivity
  have hI : Integrable (fun p ↦ (f p) ^ 3) sparseProbeReferenceNoiseLaw := by
    have hEq : (fun p ↦ ‖f p‖ ^ 3) = fun p ↦ f p ^ 3 := by
      funext p
      rw [Real.norm_eq_abs, abs_of_nonneg (hf p)]
    exact hEq ▸ hF.integrable_norm_pow (by norm_num : (3 : ℕ) ≠ 0)
  change (∫⁻ p, ENNReal.ofReal ((f p) ^ 3) ∂sparseProbeReferenceNoiseLaw) ≠ ∞
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun p ↦ pow_nonneg (hf p) _)]
  exact ENNReal.ofReal_ne_top

private theorem sparseProbeReferenceCenter_eq_translate (L : SideLength) (x : Point) (v : ℝ≥0)
    (p : SparseProbeReferenceNoise) :
    sparseProbeReferencePathCenter L x v p = localTorusPositionProject L x +
      localTorusPositionProject L (fun j ↦ Real.sqrt (2 * (v : ℝ)) * (p j).1.1) :=
  localTorusPositionProject_add L x _

set_option maxHeartbeats 1200000 in
/-- The common reference law has the physical cubic bath-contact
estimate on all probe cells in a bin. The bath input is its buffered
one-path domination and common-translate spatial density cap. -/
theorem exists_sparseProbe_sum_referenceBinBathContact_le {R₀ Γ : ℝ} (hR₀ : 0 ≤ R₀) (hΓ : 0 ≤ Γ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
      ∀ {I : Type*} [Fintype I] (b : Box) (v : Interaction) (T : Temperature)
        (w : Torus b.side → ℝ) (q : ℝ≥0∞) (branch : Bool) (a d : Time)
        {u R : ℝ}, 0 < u → 0 ≤ R → R ≤ u * R₀ → sparseProbeBathBinDuration T a d ≤ u ^ 2 →
      ∀ (center : I → Point) (V D : ℝ≥0) (σ : ℝ),
        Real.sqrt (4 * (D : ℝ)) ≤ Γ * u → |σ| ≤ Γ * u →
      ∀ {density : Torus b.side → ℝ≥0∞}, Measurable density →
        ∀ [SFinite ((volume : Measure (Torus b.side)).withDensity density)] (A C : ℝ≥0∞),
        (∀ z : Torus b.side, ∑ i, density (z + localTorusPositionProject b.side (center i)) ≤ A) →
        sparseProbeBathIntensity b v T w q branch a d ≤ C •
          (sparseProbeFreeBathLaw b.side (sparseProbeBathBinDuration T a d) density false +
           sparseProbeFreeBathLaw b.side (sparseProbeBathBinDuration T a d) density true) →
        (∑ i, sparseProbeBinContactExpectation b.side R
          ((sparseProbeReferenceBinRecord (center i) V D σ).map (sparseProbeReadBinRecord b.side))
          (sparseProbeBathIntensity b v T w q branch a d)) ≤ ENNReal.ofReal (u ^ 3) * (C * (A * K)) := by
  obtain ⟨K, hK, hMoment⟩ := exists_sparseProbe_contactMoment_le_of_proposalMoment
  let Scale (p : SparseProbeReferenceNoise) := 3 * Γ * sparseProbeReferenceOscillation p
  let J := (∫⁻ p, ENNReal.ofReal ((1 + R₀ + Scale p) ^ 3) ∂sparseProbeReferenceNoiseLaw)
  have hJ : J ≠ ∞ := sparseProbe_referenceNormCube_finite R₀ Γ hR₀ hΓ
  refine ⟨2 * K * J, ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hK) hJ, ?_⟩
  intro I _ b v T w q branch a d u R hu hR hRange hBin center V D σ hD hσ density hDensity _ A C hCap hDom
  let s := sparseProbeBathBinDuration T a d
  let proposal (i : I) := sparseProbeReferencePathFromNoise b.side (center i) V D σ
  let start (_ : Bool) (i : I) := sparseProbeReferencePathCenter b.side (center i) V
  let newRadius (p : SparseProbeReferenceNoise) := u * Scale p
  let oldRadius (f : HalfIncrementPath) := 3 * ‖f‖
  let oldScale (f : HalfIncrementPath) := oldRadius f / u
  have hScale (p) : 0 ≤ Scale p :=
    mul_nonneg (by positivity) (sparseProbeReferenceOscillation_nonneg p)
  have hNear (rev : Bool) (i : I) (p : SparseProbeReferenceNoise) (t : Time) :
      torusDistance b.side (start rev i p) (proposal i p t 0) ≤ newRadius p := by
    refine (sparseProbeReferencePath_near_start b.side (center i) V D σ
      (mul_nonneg hΓ hu.le) hD hσ p t).trans_eq ?_
    unfold newRadius Scale
    ring
  have hStarts (rev : Bool) (p : SparseProbeReferenceNoise) (f : HalfIncrementPath) (z : Torus b.side) :
      ∑ i, density (z + start rev i p) ≤ (fun (_ : Bool) (_ : SparseProbeReferenceNoise) (_ : HalfIncrementPath) ↦ A) rev p f := by
    let shift := localTorusPositionProject b.side (fun j ↦ Real.sqrt (2 * (V : ℝ)) * (p j).1.1)
    have hEq (i : I) : z + start rev i p = (z + shift) + localTorusPositionProject b.side (center i) := by
      unfold start
      rw [sparseProbeReferenceCenter_eq_translate]
      change z + (localTorusPositionProject b.side (center i) + shift) = _
      abel
    simp_rw [hEq]
    exact hCap (z + shift)
  have hNorm (f : HalfIncrementPath) : oldRadius f ≤ u * oldScale f := by
    unfold oldRadius oldScale
    rw [mul_div_cancel₀ _ hu.ne']
  have hMoment' (rev : Bool) :
      (∫⁻ p, ∫⁻ f, A * ENNReal.ofReal (4 * Real.pi * (R₀ + Scale p + oldScale f) ^ 3)
        ∂freeHalfIncrementLaw s ∂sparseProbeReferenceNoiseLaw) ≤ K * (A * J) := by
    have h := hMoment sparseProbeReferenceNoiseLaw hu hBin hR₀ Scale hScale
      (fun _ ↦ A) (fun _ _ ↦ A) (fun _ f ↦ by
        apply le_mul_of_one_le_right'
        have hY : 0 ≤ (3 * ‖f‖) / u := by positivity
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith only [hY])))
    refine h.trans_eq ?_
    have hMeas : Measurable (fun p : SparseProbeReferenceNoise ↦ ENNReal.ofReal ((1 + R₀ + Scale p) ^ 3)) :=
      (((sparseProbeReferenceOscillation_measurable.const_mul _).const_add _).pow_const 3).ennreal_ofReal
    rw [lintegral_const_mul A hMeas]
  have hContact := sparseProbe_sum_contactExpectation_tilted_le b v T w q branch a d hu hR hRange
    sparseProbeReferenceNoiseLaw hDensity proposal
    (fun i ↦ measurable_sparseProbeReferencePathFromNoise b.side (center i) V D σ)
    start newRadius Scale oldRadius oldScale (fun p ↦ mul_nonneg hu.le (hScale p)) (fun _ ↦ by unfold oldRadius; positivity)
    (fun _ ↦ le_rfl) hNorm hNear (sparseProbe_freeBathRadius_le b.side)
    (fun _ _ _ ↦ A) hStarts C hDom (fun _ ↦ K * (A * J)) hMoment'
  have hRead (i : I) : sparseProbeReferenceNoiseLaw.map (proposal i) =
      (sparseProbeReferenceBinRecord (center i) V D σ).map (sparseProbeReadBinRecord b.side) :=
    map_sparseProbeReferencePathFromNoise b.side (center i) V D σ
  simp_rw [hRead] at hContact
  refine hContact.trans_eq ?_
  rw [← two_mul]
  ac_rfl

end
end BoseEinstein
