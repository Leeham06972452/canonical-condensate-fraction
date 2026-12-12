import BoseEinstein.CuttingAssignmentEntropy
import BoseEinstein.CuttingGibbsVariational
import BoseEinstein.CuttingMarginals
import BoseEinstein.CuttingOutcomeEnergy

/-!
# Entropy and free energy of the retained Dirichlet mixture
-/

namespace BoseEinstein

noncomputable section

/-- The retained particle number and its Dirichlet spectral index. -/
abbrev CuttingRetainedIndex (b : Box) (v : Interaction) (w : ℝ) :=
  Σ n : Fin (b.particles + 1), CuttingDirichletIndex ⟨n.val, b.side⟩ v w

/-- Read the retained outcome and forget the label assignment and discarded modes. -/
def cuttingRetainedOutcome (b : Box) (v : Interaction) (w : ℝ)
    (a : CuttingOutcome b v w) : CuttingRetainedIndex b v w :=
  ⟨⟨cuttingRetainedCount a.1, Nat.lt_succ_of_le
    ((Nat.le_add_right _ _).trans_eq (cuttingRetainedCount_add_discardedCount a.1))⟩, a.2.1⟩

/-- Dirichlet energy of the retained state. -/
def cuttingRetainedOutcomeEnergy (b : Box) (v : Interaction) (w : ℝ)
    (a : CuttingRetainedIndex b v w) : ℝ :=
  cuttingDirichletEnergy ⟨a.1.val, b.side⟩ v w a.2

/-- Kinetic energy carried away in the discarded modes. -/
def cuttingDiscardedOutcomeEnergy (b : Box) (v : Interaction) (w : ℝ)
    (a : CuttingOutcome b v w) : ℝ :=
  occupationKineticEnergy b.side (assignmentOccupation a.2.2)

theorem cuttingOutcomeEnergy_eq_parts (b : Box) (v : Interaction) (w : ℝ)
    (a : CuttingOutcome b v w) :
    cuttingOutcomeEnergy b v w a =
      cuttingRetainedOutcomeEnergy b v w (cuttingRetainedOutcome b v w a) +
        cuttingDiscardedOutcomeEnergy b v w a := rfl

private abbrev CuttingReferenceIndex (b : Box) :=
  (Fin b.particles → Bool) × (Σ n : ℕ, ModeAssignment n)

private def cuttingDiscardedKey (b : Box) (v : Interaction) (w : ℝ)
    (a : CuttingOutcome b v w) : CuttingReferenceIndex b :=
  (a.1, ⟨cuttingDiscardedCount a.1, a.2.2⟩)

set_option maxHeartbeats 850000 in
private theorem cuttingDiscardedKey_injective_on_retained (b : Box) (v : Interaction) (w : ℝ)
    (q : CuttingRetainedIndex b v w) :
    Function.Injective (fun a : {a // cuttingRetainedOutcome b v w a = q} ↦ cuttingDiscardedKey b v w a.val) := by
  rintro ⟨⟨s, u, k⟩, h₁⟩ ⟨⟨t, v', l⟩, h₂⟩ h
  have hs : s = t := congrArg (fun a : CuttingReferenceIndex b ↦ a.1) h
  subst t
  have hd : (⟨cuttingDiscardedCount s, k⟩ : Σ n, ModeAssignment n) = ⟨cuttingDiscardedCount s, l⟩ :=
    congrArg (fun a : CuttingReferenceIndex b ↦ a.2) h
  have hk : k = l := eq_of_heq ((Sigma.mk.inj_iff).mp hd).2
  have hu : u = v' := eq_of_heq ((Sigma.mk.inj_iff).mp (h₁.trans h₂.symm)).2
  subst k
  subst u
  rfl

private def cuttingDiscardedReference (b : Box) (T : Temperature) (penalty : ℝ)
    (a : CuttingReferenceIndex b) : ℝ :=
  cuttingAssignmentReferenceWeight penalty a.1 * collarReferenceWeight b.side T a.2

private theorem cuttingDiscardedReference_pos (b : Box) (T : Temperature) (penalty : ℝ)
    (a : CuttingReferenceIndex b) : 0 < cuttingDiscardedReference b T penalty a :=
  mul_pos (cuttingAssignmentReferenceWeight_pos penalty a.1) (collarReferenceWeight_pos b.side T a.2)

private theorem hasSum_cuttingDiscardedReference (b : Box) (T : Temperature) (penalty : ℝ) :
    HasSum (cuttingDiscardedReference b T penalty) 1 := by
  let p := cuttingAssignmentReferenceWeight (N := b.particles) penalty
  let F := cuttingDiscardedReference b T penalty
  have hP := hasSum_cuttingAssignmentReferenceWeight b.particles penalty
  have hQ := hasSum_collarReferenceWeight b.side T
  have hRows (s : Fin b.particles → Bool) : HasSum (fun a ↦ F (s, a)) (p s) := by
    change HasSum (fun a ↦ p s * collarReferenceWeight b.side T a) (p s)
    simpa only [mul_one] using hQ.mul_left (p s)
  have hS : Summable F :=
    (summable_prod_of_nonneg (fun a ↦ (cuttingDiscardedReference_pos b T penalty a).le)).2
      ⟨fun s ↦ (hRows s).summable, by
        change Summable (fun s ↦ ∑' a, F (s, a))
        rw [show (fun s ↦ ∑' a, F (s, a)) = p from funext (fun s ↦ (hRows s).tsum_eq)]
        exact hP.summable⟩
  exact ((hS.hasSum.prod_fiberwise hRows).unique hP) ▸ hS.hasSum

private def cuttingConditionalReference (b : Box) (v : Interaction) (w : ℝ) (T : Temperature)
    (penalty : ℝ) (a : CuttingOutcome b v w) : ℝ :=
  cuttingDiscardedReference b T penalty (cuttingDiscardedKey b v w a)

private theorem cuttingConditionalReference_fiber_le (b : Box) (v : Interaction) (w : ℝ)
    (T : Temperature) (penalty : ℝ) (q : CuttingRetainedIndex b v w) :
    Summable (fun a : {a // cuttingRetainedOutcome b v w a = q} ↦
        cuttingConditionalReference b v w T penalty a.val) ∧
      discreteMarginal (cuttingRetainedOutcome b v w) (cuttingConditionalReference b v w T penalty) q ≤ 1 := by
  let F := cuttingDiscardedReference b T penalty
  let e (a : {a // cuttingRetainedOutcome b v w a = q}) := cuttingDiscardedKey b v w a.val
  have he : Function.Injective e := cuttingDiscardedKey_injective_on_retained b v w q
  have hF := hasSum_cuttingDiscardedReference b T penalty
  have hs := hF.summable.comp_injective he
  refine ⟨hs, ?_⟩
  change (∑' a, F (e a)) ≤ 1
  exact (Summable.tsum_le_tsum_of_inj e he
    (fun a _ ↦ (cuttingDiscardedReference_pos b T penalty a).le) (fun _ ↦ le_rfl) hs hF.summable).trans_eq hF.tsum_eq

private theorem neg_log_cuttingConditionalReference (b : Box) (v : Interaction) (w : ℝ)
    (T : Temperature) (penalty : ℝ) (a : CuttingOutcome b v w) :
    -Real.log (cuttingConditionalReference b v w T penalty a) =
      cuttingDiscardedOutcomeEnergy b v w a / T.val +
        (cuttingDiscardedCount a.1 : ℝ) * (penalty + Real.log (2 * oneParticleHeatTrace b.side T)) +
        (Real.log 2 + b.particles * Real.log (1 + Real.exp (-penalty))) := by
  unfold cuttingConditionalReference cuttingDiscardedReference cuttingDiscardedKey
  rw [Real.log_mul (cuttingAssignmentReferenceWeight_pos penalty a.1).ne'
    (collarReferenceWeight_pos b.side T _).ne', neg_add,
    neg_log_cuttingAssignmentReferenceWeight, neg_log_collarReferenceWeight]
  unfold cuttingDiscardedOutcomeEnergy
  ring

private theorem summable_cuttingRetainedBoltzmannWeight (b : Box) (v : Interaction) (w : ℝ)
    (T : Temperature) : Summable (boltzmannWeight (cuttingRetainedOutcomeEnergy b v w) T) := by
  apply (summable_sigma_of_nonneg (fun a ↦ (boltzmannWeight_pos (cuttingRetainedOutcomeEnergy b v w) T a).le)).2
  exact ⟨fun n ↦ (cuttingDirichletPartitionFunction_le ⟨n.val, b.side⟩ v w T).1, (hasSum_fintype _).summable⟩

set_option maxHeartbeats 850000 in
/-- The retained free-energy cost is bounded by that of the measured cut,
up to the entropy of the label assignment and a finite cost per discarded particle. -/
theorem cuttingRetained_freeEnergy_le (b : Box) (v : Interaction) (w : ℝ) (T : Temperature)
    (penalty : ℝ) (p : CuttingOutcome b v w → ℝ) (hp : ∀ a, 0 ≤ p a) (hP : HasSum p 1)
    (hE : Summable (fun a ↦ p a * cuttingOutcomeEnergy b v w a)) :
    let r := discreteMarginal (cuttingRetainedOutcome b v w) p
    Summable (fun a ↦ Real.negMulLog (p a)) ∧ Summable (fun a ↦ Real.negMulLog (r a)) ∧
      (∑' a, r a * cuttingRetainedOutcomeEnergy b v w a) - T.val * (∑' a, Real.negMulLog (r a)) ≤
        (∑' a, p a * cuttingOutcomeEnergy b v w a) - T.val * (∑' a, Real.negMulLog (p a)) +
          T.val * ((∑' a, p a * (cuttingDiscardedCount a.1 : ℝ)) *
            (penalty + Real.log (2 * oneParticleHeatTrace b.side T)) +
            (Real.log 2 + b.particles * Real.log (1 + Real.exp (-penalty)))) := by
  let key := cuttingRetainedOutcome b v w
  let r := discreteMarginal key p
  let R := cuttingRetainedOutcomeEnergy b v w
  let D := cuttingDiscardedOutcomeEnergy b v w
  let E := cuttingOutcomeEnergy b v w
  let q := cuttingConditionalReference b v w T penalty
  let m (a : CuttingOutcome b v w) := (cuttingDiscardedCount a.1 : ℝ)
  let c := penalty + Real.log (2 * oneParticleHeatTrace b.side T)
  let z := Real.log 2 + b.particles * Real.log (1 + Real.exp (-penalty))
  have hEq (a : CuttingOutcome b v w) : E a = R (key a) + D a := cuttingOutcomeEnergy_eq_parts b v w a
  have hr₀ (a : CuttingRetainedIndex b v w) : 0 ≤ R a := cuttingDirichletEnergy_nonneg _ _ _ _
  have hd₀ (a : CuttingOutcome b v w) : 0 ≤ D a := occupationKineticEnergy_nonneg _ _
  have hM := hP.summable.mul_right (b.particles : ℝ)
  have hm : Summable (fun a ↦ p a * m a) := hM.of_nonneg_of_le
    (fun a ↦ mul_nonneg (hp a) (Nat.cast_nonneg _)) (fun a ↦ mul_le_mul_of_nonneg_left
      (by
        change (cuttingDiscardedCount a.1 : ℝ) ≤ (b.particles : ℝ)
        exact_mod_cast (Nat.le_add_left _ _).trans_eq (cuttingRetainedCount_add_discardedCount a.1)) (hp a))
  have hD := hE.of_nonneg_of_le (fun a ↦ mul_nonneg (hp a) (hd₀ a)) (fun a ↦
    mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (hr₀ (key a))).trans_eq (hEq a).symm) (hp a))
  have hR' := hE.of_nonneg_of_le (fun a ↦ mul_nonneg (hp a) (hr₀ (key a))) (fun a ↦
    mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (hd₀ a)).trans_eq (hEq a).symm) (hp a))
  have hR₁ := hasSum_discreteMarginal_mul key hP.summable R hR'.hasSum
  have hZₛ := summable_cuttingRetainedBoltzmannWeight b v w T
  have hNonempty : Nonempty (CuttingRetainedIndex b v w) := by
    by_contra! hi
    have h := (discreteMarginal_hasSum key hP).tsum_eq
    rw [tsum_empty] at h
    exact zero_ne_one h
  have hZ := @partitionFunction_pos _ hNonempty R T hZₛ
  have hS := (spectralFreeEnergy_le_meanEnergy_sub_entropy R r T (discreteMarginal_nonneg key hp)
    (discreteMarginal_hasSum key hP) hR₁ hZₛ hZ).1
  have hLog (a : CuttingOutcome b v w) : -Real.log (q a) = D a / T.val + m a * c + z :=
    neg_log_cuttingConditionalReference b v w T penalty a
  have hCross : HasSum (fun a ↦ p a * -Real.log (q a))
      ((∑' a, p a * D a) / T.val + (∑' a, p a * m a) * c + z) := by
    have h := ((hD.hasSum.div_const T.val).add (hm.hasSum.mul_right c)).add (hP.mul_right z)
    rw [one_mul] at h
    refine h.congr_fun (fun a ↦ ?_)
    rw [hLog]
    ring
  obtain ⟨hPₛ, hEntropy⟩ := entropy_le_discreteMarginal_entropy_add_reference key p q hp hP
    (fun a ↦ cuttingDiscardedReference_pos b T penalty _) (cuttingConditionalReference_fiber_le b v w T penalty)
    hS hCross
  have hTotal : (∑' a, r a * R a) + (∑' a, p a * D a) = ∑' a, p a * E a := by
    rw [hR₁.tsum_eq]
    refine ((hR'.hasSum.add hD.hasSum).congr_fun (fun a ↦ ?_)).unique hE.hasSum
    change p a * E a = p a * R (key a) + p a * D a
    rw [hEq, mul_add]
  have hT := mul_le_mul_of_nonneg_left hEntropy T.property.le
  rw [mul_add T.val, mul_add T.val, mul_add T.val, mul_div_cancel₀ _ T.property.ne'] at hT
  refine ⟨hPₛ, hS, ?_⟩
  change (∑' a, r a * R a) - T.val * (∑' a, Real.negMulLog (r a)) ≤
    (∑' a, p a * E a) - T.val * (∑' a, Real.negMulLog (p a)) + T.val * ((∑' a, p a * m a) * c + z)
  rw [mul_add]
  linarith only [hT, hTotal]

end
end BoseEinstein
