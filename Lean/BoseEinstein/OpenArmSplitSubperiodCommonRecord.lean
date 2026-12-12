import BoseEinstein.OpenArmSplitSubperiodLiftedLaw

/-! # Common subperiod data after removing a surviving root -/
namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open OpenArmFreezeContext
open scoped ENNReal

noncomputable section

/-- The exterior reference samples only midpoint-to-anchor paths, so it
does not depend on either prescribed root position. -/
theorem subperiodSplitRecordLaw_eq (b : Box) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles)) (x y x' y' : Torus b.side) {l : ℝ} (hl : 0 < l) :
    subperiodSplitRecordLaw b root τ σ x y l = subperiodSplitRecordLaw b root τ σ x' y' l := by
  have h (z : SubperiodOpenRootEndpointData b root) :
      subperiodEndpointRecordKernel b (subperiodOpenRootPins b root τ x) (subperiodOpenRootPins b root σ y)
        (measurable_subperiodOpenRootPins b root τ x) (measurable_subperiodOpenRootPins b root σ y) l z =
        subperiodEndpointRecordKernel b (subperiodOpenRootPins b root τ x') (subperiodOpenRootPins b root σ y')
          (measurable_subperiodOpenRootPins b root τ x') (measurable_subperiodOpenRootPins b root σ y') l z := by
    rw [subperiodEndpointRecordKernel_apply b _ _ _ _ hl, subperiodEndpointRecordKernel_apply b _ _ _ _ hl]
    rfl
  unfold subperiodSplitRecordLaw subperiodEndpointRecordLaw
  congr 1
  ext z : 1
  exact h z

/-- Changing the distinguished mark does not change any other arm's pinned
endpoints, including their actual original anchor label. -/
theorem subperiodSplitArmPins_eq_of_ne_root (b : Box) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles)) (x y x' y' : Torus b.side)
    (j : Fin b.particles × Fin 2) (hj : j.1 ≠ root) (z : SubperiodSplitRecord b root) :
    subperiodSplitArmPins b root τ σ x y j z = subperiodSplitArmPins b root τ σ x' y' j z := by
  rw [subperiodSplitArmPins_eq_observed, subperiodSplitArmPins_eq_observed]
  have h₁ := subperiodSplitMarkPosition_bath b root x y z ⟨j.1, hj⟩ j.2
  have h₂ := subperiodSplitMarkPosition_bath b root x' y' z ⟨j.1, hj⟩ j.2
  change (_, fun _ : Fin 1 ↦ subperiodSplitMarkPosition b root x y z j.1 j.2) =
    (_, fun _ : Fin 1 ↦ subperiodSplitMarkPosition b root x' y' z j.1 j.2)
  rw [show subperiodSplitMarkPosition b root x y z j.1 j.2 =
    subperiodSplitMarkPosition b root x' y' z j.1 j.2 from h₁.trans h₂.symm]

/-- The entire unweighted record law, with the frozen lifted trajectories
included, is common to every endpoint pair when the distinguished mark survives. -/
theorem subperiodSplitFrozenPrior_eq (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles)) (x y x' y' : Torus b.side) (F : Finset (Fin b.particles)) (hF : root ∉ F) :
    (subperiodSplitRecordLaw b root τ σ x y l ⊗ₘ
      openArmProductKernel (fun j : FrozenArm F ↦ subperiodSplitLiftedKernel b hr root τ σ x y j.val)) =
      (subperiodSplitRecordLaw b root τ σ x' y' l ⊗ₘ
        openArmProductKernel (fun j : FrozenArm F ↦ subperiodSplitLiftedKernel b hr root τ σ x' y' j.val)) := by
  have hκ (j : FrozenArm F) : subperiodSplitLiftedKernel b hr root τ σ x y j.val =
      subperiodSplitLiftedKernel b hr root τ σ x' y' j.val := by
    ext z : 1
    have hj : j.val.1 ≠ root := fun e ↦ hF (e ▸ j.property)
    simp only [subperiodSplitLiftedKernel, Kernel.comap_apply]
    rw [subperiodSplitArmPins_eq_of_ne_root b root τ σ x y x' y' _ hj z]
  rw [subperiodSplitRecordLaw_eq b root τ σ x y x' y' hl]
  have hProd : openArmProductKernel (fun j : FrozenArm F ↦ subperiodSplitLiftedKernel b hr root τ σ x y j.val) =
      openArmProductKernel (fun j : FrozenArm F ↦ subperiodSplitLiftedKernel b hr root τ σ x' y' j.val) := by
    ext z : 1
    change Measure.pi _ = Measure.pi _
    simp only [hκ]
  rw [hProd]

/-- The part of the four free heat factors that remains after exposing the
two individual free heat factors of the distinguished root. -/
def subperiodSplitCommonHeat (b : Box) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles)) (l r : ℝ) (z : SubperiodSplitRecord b root) : ℝ≥0∞ :=
  let K := bridgeEndpointKernel b l (fun _ ↦ 1)
  let bath (d : Fin 2) := ∏ i ∈ Finset.univ.erase root,
    if h : i ≠ root then
      freeTorusHeatKernel b.side r ((subperiodHalfAt z.2 d).1 ((subperiodCanonicalAssignment τ σ d).symm i))
        (z.1.2 ⟨i, h⟩) else 0
  (K (z.1.1, z.2.1.1) * K (z.1.1, z.2.2.1)) * (bath 0 * bath 1)

/-- All dependence of the free heat normalization on the split root is
carried by its two separate single-particle factors. -/
theorem subperiodSplitHeat_eq_common_mul (b : Box) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side) (l r : ℝ) (z : SubperiodSplitRecord b root) :
    subperiodSplitHeat b root τ σ x y l r z = subperiodSplitCommonHeat b root τ σ l r z *
      (freeTorusHeatKernel b.side r (z.2.1.1 (τ.symm root)) x *
        freeTorusHeatKernel b.side r (z.2.2.1 (σ.symm root)) y) := by
  classical
  let K := bridgeEndpointKernel b l (fun _ ↦ 1)
  let f (π : Equiv.Perm (Fin b.particles)) (Y : Configuration b) (u : Torus b.side) (i : Fin b.particles) :=
    freeTorusHeatKernel b.side r (Y (π.symm i)) ((splitRootConfiguration b root).symm (u, z.1.2) i)
  let bath (π : Equiv.Perm (Fin b.particles)) (Y : Configuration b) := ∏ i ∈ Finset.univ.erase root,
    if h : i ≠ root then freeTorusHeatKernel b.side r (Y (π.symm i)) (z.1.2 ⟨i, h⟩) else 0
  have hHeat (π : Equiv.Perm (Fin b.particles)) (Y : Configuration b) (u : Torus b.side) :
      bridgeEndpointKernel b r (fun _ ↦ 1) (Y, relabelConfiguration b π
        ((splitRootConfiguration b root).symm (u, z.1.2))) =
        bath π Y * freeTorusHeatKernel b.side r (Y (π.symm root)) u := by
    rw [bridgeEndpointKernel_const_one_eq_prod]
    have hProd : (∏ i : Fin b.particles, freeTorusHeatKernel b.side r (Y i)
        (relabelConfiguration b π ((splitRootConfiguration b root).symm (u, z.1.2)) i)) = ∏ i, f π Y u i := by
      rw [← Equiv.prod_comp π.symm]
      simp only [relabelConfiguration_apply, Equiv.apply_symm_apply, f]
    rw [hProd, ← Finset.prod_erase_mul _ _ (Finset.mem_univ root)]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      have hne := (Finset.mem_erase.mp hi).1
      have hiU := (subperiodSplitMarkPosition_bath b root u u z ⟨i, hne⟩ 0)
      change (splitRootConfiguration b root).symm (u, z.1.2) i = z.1.2 ⟨i, hne⟩ at hiU
      simp only [f, dite_eq_left hne, hiU]
    · have hu := subperiodSplitMarkPosition_root b root u u z 0
      exact congrArg (freeTorusHeatKernel b.side r (Y (π.symm root))) hu
  change (K (z.1.1, z.2.1.1) * _) * (K (z.1.1, z.2.2.1) * _) = _
  simp only [subperiodOpenRootPins, hHeat]
  have hTake (a₁ a₂ c₁ c₂ h₁ h₂ : ℝ≥0∞) :
      (a₁ * (c₁ * h₁)) * (a₂ * (c₂ * h₂)) = ((a₁ * a₂) * (c₁ * c₂)) * (h₁ * h₂) := by ac_rfl
  exact hTake _ _ _ _ _ _

namespace OpenArmFreezeContext

variable {I A X P V : Type*} [DecidableEq I]

/-- Separation with a surviving split mark consists of common bath
separation and an independent test for each end of that mark. -/
theorem endsSeparated_splitRoot_iff (C : OpenArmFreezeContext I A X P V)
    {S F : Finset I} {root : I} (hS : root ∈ S) (hF : root ∉ F)
    (d : I → OpenArmFreezeRecord A X) (ends : I → Fin 2 → X) (bath : I → X)
    (hRecorded : ∀ j ∈ F, ∀ t, (d j t).2 = ends j t)
    (hBath : ∀ j, j ≠ root → ∀ t, ends j t = bath j) :
    C.EndsSeparated S F d ends ↔
      (∀ i ∈ S.erase root, i ∉ F → ∀ j ∈ S.erase root, j ≠ i → ¬ C.markClose (bath i) (bath j)) ∧
        ∀ s, ∀ j ∈ S.erase root, ¬ C.markClose (ends root s) (bath j) := by
  have hEnd (j : I) (t : Fin 2) : (if j ∈ F then (d j t).2 else ends j t) = ends j t := by
    by_cases hj : j ∈ F
    · simp only [hj, ite_true, hRecorded j hj t]
    · simp only [hj, ite_false]
  unfold EndsSeparated
  simp only [hEnd]
  constructor
  · intro h
    constructor
    · intro i hi hiF j hj hji
      obtain ⟨hir, hiS⟩ := Finset.mem_erase.mp hi
      obtain ⟨hjr, hjS⟩ := Finset.mem_erase.mp hj
      simpa only [hBath i hir, hBath j hjr] using h i hiS hiF j hjS hji 0 0
    · intro s j hj
      obtain ⟨hjr, hjS⟩ := Finset.mem_erase.mp hj
      simpa only [hBath j hjr] using h root hS hF j hjS hjr s 0
  · rintro ⟨hbath, hroot⟩ i hi hiF j hj hji s t h
    by_cases hir : i = root
    · subst i
      exact hroot s j (Finset.mem_erase.mpr ⟨hji, hj⟩) (hBath j hji t ▸ h)
    · by_cases hjr : j = root
      · subst j
        exact hroot t i (Finset.mem_erase.mpr ⟨hir, hi⟩) (hBath i hir s ▸ C.markClose_symm h)
      · exact hbath i (Finset.mem_erase.mpr ⟨hir, hi⟩) hiF j (Finset.mem_erase.mpr ⟨hjr, hj⟩) hji
          (hBath i hir s ▸ hBath j hjr t ▸ h)

end OpenArmFreezeContext

/-- The two tests at the distinguished root depend separately on `x` and
`y`, and every bath separation test is independent of these endpoints. -/
theorem subperiodSplitEndsSeparated_iff (b : Box) (root : Fin b.particles) (x y : Torus b.side)
    (r radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
    {S F : Finset (Fin b.particles)} (hS : root ∈ S) (hF : root ∉ F)
    (z : SubperiodSplitRecord b root) (fill : SubperiodSplitArm b) (frozen : FrozenArm F → SubperiodSplitArm b) :
    let D := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
    let ends := D.markPosition z
    let recorded := splitArmRecord F ends frozen (fun _ ↦ fill)
    let C := D.sampledLayout.context (z, recorded)
    let bath (i : Fin b.particles) := if h : i ≠ root then z.1.2 ⟨i, h⟩ else 0
    C.EndsSeparated S F recorded ends ↔
      (∀ i ∈ S.erase root, i ∉ F → ∀ j ∈ S.erase root, j ≠ i → clearance < torusDistance b.side (bath i) (bath j)) ∧
        (∀ j ∈ S.erase root, clearance < torusDistance b.side x (bath j)) ∧
        (∀ j ∈ S.erase root, clearance < torusDistance b.side y (bath j)) := by
  intro D ends recorded C bath
  have hBath (i : Fin b.particles) (hi : i ≠ root) (s : Fin 2) : ends i s = bath i := by
    change subperiodSplitMarkPosition b root x y z i s = bath i
    simpa only [bath, dite_eq_left hi] using subperiodSplitMarkPosition_bath b root x y z ⟨i, hi⟩ s
  have hRoot (d : Fin 2) : ends root d = subperiodHalfAt (x, y) d := by
    change subperiodSplitMarkPosition b root x y z root d = _
    exact subperiodSplitMarkPosition_root b root x y z d
  have hx₀ : ends root 0 = x := hRoot 0
  have hy₁ : ends root 1 = y := by
    rw [hRoot, show (1 : Fin 2) = (0 : Fin 1).succ from rfl]
    rfl
  rw [C.endsSeparated_splitRoot_iff hS hF recorded ends bath (fun _ _ _ ↦ rfl) hBath]
  have hClose (p q : Torus b.side) : C.markClose p q ↔ torusDistance b.side p q ≤ clearance := Iff.rfl
  simp only [hClose, not_le]
  constructor
  · rintro ⟨hc, hends⟩
    exact ⟨hc, fun j hj ↦ hx₀ ▸ hends 0 j hj, fun j hj ↦ hy₁ ▸ hends 1 j hj⟩
  · rintro ⟨hc, hx, hy⟩
    refine ⟨hc, fun s ↦ ?_⟩
    fin_cases s
    · change ∀ j ∈ S.erase root, clearance < torusDistance b.side (ends root 0) (bath j)
      simpa only [hx₀] using hx
    · change ∀ j ∈ S.erase root, clearance < torusDistance b.side (ends root 1) (bath j)
      simpa only [hy₁] using hy

end
end BoseEinstein
