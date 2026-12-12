import BoseEinstein.FreePinnedPathLaw

/-!
# Finite products of pinned label groups
-/

namespace BoseEinstein

open Set MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Restrict a path to the labels in each group of a finite partition. -/
def groupPathSplit (b : Box) {g : ℕ} (n : Fin g → ℕ) (e : (Σ i, Fin (n i)) ≃ Fin b.particles)
    (ω : ConfigurationPath b.particles b.side) : ∀ i, ConfigurationPath (n i) b.side :=
  fun i ↦ restrictConfigurationPath b (fun j ↦ e ⟨i, j⟩) ω

theorem measurable_groupPathSplit (b : Box) {g : ℕ} (n : Fin g → ℕ)
    (e : (Σ i, Fin (n i)) ≃ Fin b.particles) : Measurable (groupPathSplit b n e) :=
  measurable_pi_iff.mpr (fun i ↦ (continuous_restrictConfigurationPath b (fun j ↦ e ⟨i, j⟩)).measurable)

private def headTailGroupEquiv {g : ℕ} (n : Fin (g + 1) → ℕ) :
    Fin (n 0) ⊕ (Σ i : Fin g, Fin (n i.succ)) ≃ Σ i, Fin (n i) where
  toFun := Sum.elim (fun j ↦ ⟨0, j⟩) (fun j ↦ ⟨j.1.succ, j.2⟩)
  invFun j := Fin.cases (motive := fun i ↦ Fin (n i) → Fin (n 0) ⊕ (Σ i : Fin g, Fin (n i.succ)))
    Sum.inl (fun i k ↦ Sum.inr ⟨i, k⟩) j.1 j.2
  left_inv := by rintro (j | ⟨i, j⟩) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    induction i using Fin.cases <;> rfl

set_option maxHeartbeats 1300000 in
private theorem freePinnedPathLaw_groupRectangle {t : ℝ} (ht : 0 < t) (g : ℕ) :
    ∀ (b : Box) (n : Fin g → ℕ) (e : (Σ i, Fin (n i)) ≃ Fin b.particles) (x : LabelledEndpoints b)
      (A : ∀ i, Set (ConfigurationPath (n i) b.side)), (∀ i, MeasurableSet (A i)) →
      freePinnedPathLaw b t x (groupPathSplit b n e ⁻¹' univ.pi A) =
        ∏ i, freePinnedPathLaw (b.withParticles (n i)) t (restrictEndpoints b (fun j ↦ e ⟨i, j⟩) x) (A i) := by
  induction g with
  | zero =>
    intro b n e x A _
    let _ := isProbabilityMeasure_freePinnedPathLaw b ht x
    have h : groupPathSplit b n e ⁻¹' univ.pi A = univ := by
      ext ω
      simp
    rw [h, measure_univ, Fin.prod_univ_zero]
  | succ g ih =>
    intro b n e x A hA
    let n' (i : Fin g) := n i.succ
    let k := Fintype.card (Σ i, Fin (n' i))
    let tail : (Σ i, Fin (n' i)) ≃ Fin k := Fintype.equivFin _
    let f : Fin (n 0) ⊕ Fin k ≃ Fin b.particles :=
      (Equiv.sumCongr (Equiv.refl _) tail.symm).trans ((headTailGroupEquiv n).trans e)
    let I (j : Fin (n 0)) := f (.inl j)
    let J (j : Fin k) := f (.inr j)
    let B := b.withParticles k
    let x' := restrictEndpoints b J x
    let G (ω : ConfigurationPath b.particles b.side) :=
      (restrictConfigurationPath b I ω, restrictConfigurationPath b J ω)
    let A' (i : Fin g) := A i.succ
    let E := groupPathSplit B n' tail ⁻¹' univ.pi A'
    have hI (j : Fin (n 0)) : I j = e ⟨0, j⟩ := rfl
    have hJ (i : Fin g) (j : Fin (n' i)) : J (tail ⟨i, j⟩) = e ⟨i.succ, j⟩ := by
      change e (headTailGroupEquiv n (.inr (tail.symm (tail ⟨i, j⟩)))) = e ⟨i.succ, j⟩
      rw [tail.symm_apply_apply]
      rfl
    have hHead (ω : ConfigurationPath b.particles b.side) : (G ω).1 = groupPathSplit b n e ω 0 := by
      apply ContinuousMap.ext
      intro s
      funext j
      change ω s (I j) = ω s (e ⟨0, j⟩)
      rw [hI]
    have hTail (ω : ConfigurationPath b.particles b.side) (i : Fin g) :
        groupPathSplit B n' tail (G ω).2 i = groupPathSplit b n e ω i.succ := by
      apply ContinuousMap.ext
      intro s
      funext j
      change ω s (J (tail ⟨i, j⟩)) = ω s (e ⟨i.succ, j⟩)
      rw [hJ]
    have hE : MeasurableSet E :=
      (measurable_groupPathSplit B n' tail) (MeasurableSet.univ_pi (fun i ↦ hA i.succ))
    have hG : Measurable G := ((continuous_restrictConfigurationPath b I).prodMk
      (continuous_restrictConfigurationPath b J)).measurable
    have hSet : groupPathSplit b n e ⁻¹' univ.pi A = G ⁻¹' (A 0 ×ˢ E) := by
      ext ω
      simp only [mem_preimage, mem_prod, E, mem_univ_pi, hHead, hTail, A']
      exact ⟨fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩, fun h i ↦ Fin.cases h.1 h.2 i⟩
    rw [hSet, ← Measure.map_apply hG ((hA 0).prod hE)]
    have hSplit := freePinnedPathLaw_split b f ht x
    change (freePinnedPathLaw b t x).map G = _ at hSplit
    let _ := isProbabilityMeasure_freePinnedPathLaw B ht x'
    rw [hSplit]
    change ((freePinnedPathLaw (b.withParticles (n 0)) t (restrictEndpoints b I x)).prod
      (freePinnedPathLaw B t x')) (A 0 ×ˢ E) = _
    rw [Measure.prod_prod]
    rw [ih B n' tail x' A' (fun i ↦ hA i.succ), Fin.prod_univ_succ]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have hx : restrictEndpoints B (fun j ↦ tail ⟨i, j⟩) x' =
        restrictEndpoints b (fun j ↦ e ⟨i.succ, j⟩) x := by
      apply Prod.ext <;> funext j
      · change x.1 (J (tail ⟨i, j⟩)) = x.1 (e ⟨i.succ, j⟩)
        rw [hJ]
      · change x.2 (J (tail ⟨i, j⟩)) = x.2 (e ⟨i.succ, j⟩)
        rw [hJ]
    rw [hx]

/-- The free pinned path law factors over every finite partition of its
particle labels. Each factor uses the original endpoints on its labels. -/
theorem freePinnedPathLaw_split_groups (b : Box) {g : ℕ} (n : Fin g → ℕ)
    (e : (Σ i, Fin (n i)) ≃ Fin b.particles) {t : ℝ} (ht : 0 < t) (x : LabelledEndpoints b) :
    (freePinnedPathLaw b t x).map (groupPathSplit b n e) =
      Measure.pi (fun i ↦ freePinnedPathLaw (b.withParticles (n i)) t (restrictEndpoints b (fun j ↦ e ⟨i, j⟩) x)) := by
  let _ (i : Fin g) := isProbabilityMeasure_freePinnedPathLaw (b.withParticles (n i)) ht
    (restrictEndpoints b (fun j ↦ e ⟨i, j⟩) x)
  refine (Measure.pi_eq ?_).symm
  intro A hA
  rw [Measure.map_apply (measurable_groupPathSplit b n e) (MeasurableSet.univ_pi hA)]
  exact freePinnedPathLaw_groupRectangle ht g b n e x A hA

end
end BoseEinstein
