import BoseEinstein.DeletionTransportSubperiodBathClocks

/-! # The finite visitor bath of a retained subperiod arm -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

noncomputable section

variable {b : Box} (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (t : ℝ) (z : FrozenArm F → CanonicalSubperiodLift b) (j : RemainingArm F)

/-- Only recorded same-half visitors to the observed candidate anchor
can affect an individually confined arm. This list does not depend on
its proposed endpoint or sampled noise. -/
def subperiodLocalFrozenBath (anchor : Torus b.side) (radius : ℝ) : Finset (FrozenArm F) :=
  Finset.univ.filter fun f ↦ j.val.2 = f.val.2 ∧ ∃ s : Time,
    torusDistance b.side anchor (openArmPinnedSamplePath b.side t (z f).2 s 0) < 12 * radius

set_option maxHeartbeats 1000000 in
/-- A nonvisitor is invisible to the actual hard and soft arm factor.
The remaining product is over the recorded local frozen bath. -/
theorem canonicalSubperiodLiftedFactors_eq_localBath (v : Interaction)
    (anchor : Torus b.side) {radius : ℝ} (hRadius : 0 < radius) (hRange : confinementRange v ≤ radius)
    (a : CanonicalSubperiodLift b)
    (hConf : openArmPinnedSamplePath b.side t a.2 ∈ deletionArmConfined b.side anchor (10 * radius)) :
    canonicalSubperiodLiftedFactor b v t τ σ F 0 (.inr (.inl j)) z (fun _ ↦ a) *
      canonicalSubperiodLiftedFactor b v t τ σ F 1 (.inr (.inl j)) z (fun _ ↦ a) =
    ∏ f : subperiodLocalFrozenBath F t z j anchor radius, ENNReal.ofReal (openArmCanonicalPairWeight b.side v
      (canonicalSubperiodBathTimes τ σ F t z j f).overlap (canonicalSubperiodBathTimes τ σ F t z j f).phase
      (openArmPinnedSamplePath b.side t a.2, openArmPinnedSamplePath b.side t (z f).2)) := by
  let H := subperiodLocalFrozenBath F t z j anchor radius
  let γ := openArmPinnedSamplePath b.side t a.2
  let T (f : FrozenArm F) := canonicalSubperiodBathTimes τ σ F t z j f
  let pair (f : FrozenArm F) := (γ, openArmPinnedSamplePath b.side t (z f).2)
  let weight (f : FrozenArm F) := ENNReal.ofReal
    (openArmCanonicalPairWeight b.side v (T f).overlap (T f).phase (pair f))
  have hOne (f : FrozenArm F) (hf : f ∉ H) : weight f = 1 := by
    have hNoContact : pair f ∉ openArmCanonicalContact b.side (T f).overlap (confinementRange v) := by
      rintro ⟨n, ⟨s, q⟩, hn, hNear⟩
      have hHalf := ((canonicalSubperiodBathTimes_overlap_iff τ σ F t z j f n s q).mp hn).1
      have hDist := torusDistance_triangle b.side anchor (γ s 0) (openArmPinnedSamplePath b.side t (z f).2 q 0)
      have hVisitor : torusDistance b.side anchor (openArmPinnedSamplePath b.side t (z f).2 q 0) < 12 * radius :=
        by linarith only [hDist, hConf s, hNear, hRange, hRadius]
      exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHalf, q, hVisitor⟩)
    have hz := openArmCanonicalPairDeficit_eq_zero_of_notMem_contact b.side v (T f)
      (canonicalSubperiodBathTimes_phase_ae_overlap τ σ F t z j f) (pair f) hNoContact
    have h := sub_eq_zero.mp hz
    change ENNReal.ofReal (openArmCanonicalPairWeight b.side v (T f).overlap (T f).phase (pair f)) = 1
    rw [← h, ENNReal.ofReal_one]
  rw [canonicalSubperiodLiftedFactors_eq_bath]
  change (∏ f : FrozenArm F, weight f) = ∏ f : H, weight f
  calc
    _ = ∏ f ∈ H, weight f :=
      (Finset.prod_subset (Finset.subset_univ _) (fun f _ hf ↦ hOne f hf)).symm
    _ = _ := (Finset.prod_attach H weight).symm

end
end BoseEinstein
