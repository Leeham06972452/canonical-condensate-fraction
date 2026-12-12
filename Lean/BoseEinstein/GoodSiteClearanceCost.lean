import BoseEinstein.DeletionTransportNormalizeExterior
import BoseEinstein.DeletionTransportRetainedUnary
import BoseEinstein.DeletionTransportRouteComparisonCaps
import BoseEinstein.DeletionTransportRouteDeletion
import BoseEinstein.DeletionTransportSubperiodRouteCaps

/-!
# Single-site clearance cost for retained marks

Conditioning on the other retained positions leaves the normalized unary
density restricted by their clearance balls. Only labels with sufficiently
close incoming anchors can contribute a ball to this mask.
-/

namespace BoseEinstein

open Filter MeasureTheory Set

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- With all other coordinates fixed, the full Gibbs weight factors into
the exterior weight and the unary density with its single-site mask. -/
theorem deletionCompleteGibbsWeight_update_torus (L : SideLength) (f : J → Torus L → ℝ)
    (u : J → Torus L) (a : J) (s : ℝ) :
    let exteriorWeight : ℝ := if ∀ i j, i ≠ a → j ≠ a → i ≠ j → s < torusDistance L (u i) (u j)
      then ∏ j ∈ Finset.univ.erase a, f j (u j) else 0
    ∀ x, deletionCompleteGibbsWeight (fun y z ↦ torusDistance L y z ≤ s) f (Function.update u a x) =
      exteriorWeight * (deletionRetainedFixedAllowed L (Finset.univ.erase a) u s).indicator (f a) x := by
  classical
  intro W x
  let Allowed := deletionRetainedFixedAllowed L (Finset.univ.erase a) u s
  let v := Function.update u a x
  let Separated := ∀ i j, i ≠ a → j ≠ a → i ≠ j → s < torusDistance L (u i) (u j)
  have hAllowed : x ∈ Allowed ↔ ∀ j ≠ a, s < torusDistance L (u j) x := by
    simp [Allowed, deletionRetainedFixedAllowed, deletionTorusExclusionBall]
  have hSplit : (∀ i j, i ≠ j → ¬ torusDistance L (v i) (v j) ≤ s) ↔ Separated ∧ x ∈ Allowed := by
    simp only [not_le, hAllowed]
    constructor
    · intro h
      exact ⟨fun i j hi hj hij ↦ by simpa only [v, Function.update_of_ne hi, Function.update_of_ne hj] using h i j hij,
        fun j hj ↦ by simpa only [v, Function.update_of_ne hj, Function.update_self] using h j a hj⟩
    · rintro ⟨h, hx⟩ i j hij
      by_cases hi : i = a
      · subst i
        simpa only [v, Function.update_self, Function.update_of_ne hij.symm, torusDistance_comm L x (u j)]
          using hx j hij.symm
      · by_cases hj : j = a
        · subst j
          simpa only [v, Function.update_self, Function.update_of_ne hi] using hx i hi
        · simpa only [v, Function.update_of_ne hi, Function.update_of_ne hj] using h i j hi hj hij
  have hProd : (∏ i, f i (v i)) = (∏ j ∈ Finset.univ.erase a, f j (u j)) * f a x := by
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ a),
      show v a = x from Function.update_self a x u]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ congrArg (f j) (Function.update_of_ne (Finset.mem_erase.mp hj).1 x u)
  rw [deletionCompleteGibbsWeight_eq_indicator]
  change (if ∀ i j, i ≠ j → ¬ torusDistance L (v i) (v j) ≤ s then ∏ i, f i (v i) else 0) =
    W * Allowed.indicator (f a) x
  simp only [hSplit, hProd]
  have hW : W = if Separated then ∏ j ∈ Finset.univ.erase a, f j (u j) else 0 := rfl
  rw [hW]
  by_cases h : Separated <;> by_cases hx : x ∈ Allowed <;> simp [h, hx]

/-- On a positive-mass section the exterior scalar cancels, so the actual
conditional Gibbs density uses the masked unary normalizer. -/
theorem deletionRetainedSiteDensity_eq_of_pos (L : SideLength) (f : J → Torus L → ℝ)
    (u : J → Torus L) (a : J) (s : ℝ)
    (hSection : 0 < ∫ x, deletionCompleteGibbsWeight (fun y z ↦ torusDistance L y z ≤ s)
      f (Function.update u a x)) :
    deletionNormalizedDensity volume (fun x ↦ deletionCompleteGibbsWeight
      (fun y z ↦ torusDistance L y z ≤ s) f (Function.update u a x)) =
      deletionNormalizedDensity volume ((deletionRetainedFixedAllowed L (Finset.univ.erase a) u s).indicator (f a)) := by
  classical
  let W : ℝ := if ∀ i j, i ≠ a → j ≠ a → i ≠ j → s < torusDistance L (u i) (u j)
    then ∏ j ∈ Finset.univ.erase a, f j (u j) else 0
  let g := (deletionRetainedFixedAllowed L (Finset.univ.erase a) u s).indicator (f a)
  have hFactor : (fun x ↦ deletionCompleteGibbsWeight (fun y z ↦ torusDistance L y z ≤ s)
      f (Function.update u a x)) = fun x ↦ W * g x :=
    funext (deletionCompleteGibbsWeight_update_torus L f u a s)
  rw [hFactor, integral_const_mul] at hSection
  rw [hFactor]
  exact funext (deletionNormalizedDensity_const_mul volume g (mul_ne_zero_iff.mp hSection.ne').1)

/-- Two retained positions supported within `6r` of their anchors can
interact only if the anchors are within `12r + s`. The complete single-site
mask and this local mask thus have the same effect on the unary density. -/
theorem deletionRetainedSiteUnary_eq_neighbors (L : SideLength) (anchor : J → Torus L)
    (f : Torus L → ℝ) (u : J → Torus L) (a : J) {r s : ℝ}
    (hSupport : ∀ x, f x ≠ 0 → torusDistance L (anchor a) x ≤ 6 * r)
    (hOutside : ∀ j ≠ a, torusDistance L (anchor j) (u j) ≤ 6 * r) :
    (deletionRetainedFixedAllowed L (Finset.univ.erase a) u s).indicator f =
      (deletionRetainedFixedAllowed L
        ((deletionTorusAnchorNeighbors L anchor (12 * r + s) a).erase a) u s).indicator f := by
  classical
  let N := (deletionTorusAnchorNeighbors L anchor (12 * r + s) a).erase a
  funext x
  by_cases hx : f x = 0
  · simp [indicator_apply, hx]
  have hMask :
      x ∈ ⋃ j ∈ Finset.univ.erase a, deletionTorusExclusionBall L (u j) s ↔
        x ∈ ⋃ j ∈ N, deletionTorusExclusionBall L (u j) s := by
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj, hxj⟩
      have hja := (Finset.mem_erase.mp hj).1
      have hBad : torusDistance L x (u j) ≤ s := by
        rw [torusDistance_comm L x (u j)]
        exact hxj
      have hOutside' : torusDistance L (u j) (anchor j) ≤ 6 * r := by
        rw [torusDistance_comm L (u j) (anchor j)]
        exact hOutside j hja
      refine ⟨j, Finset.mem_erase.mpr ⟨hja, (mem_deletionTorusAnchorNeighbors ..).mpr ?_⟩, hxj⟩
      linarith only [torusDistance_triangle L (anchor a) x (u j),
        torusDistance_triangle L (anchor a) (u j) (anchor j), hSupport x hx, hBad, hOutside']
    · rintro ⟨j, hj, hxj⟩
      exact ⟨j, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩, hxj⟩
  change (deletionRetainedFixedAllowed L (Finset.univ.erase a) u s).indicator f x =
    (deletionRetainedFixedAllowed L N u s).indicator f x
  simp only [deletionRetainedFixedAllowed, indicator_apply, Set.mem_compl_iff, hMask]

/-- The normalizer after fixing every other retained position is within a
cubic clearance error of one. Each neighboring label contributes at most
one ball, even though the complete Gibbs weight uses both edge orientations. -/
theorem deletionRetainedSiteMass_bounds (L : SideLength) (anchor : J → Torus L)
    (f : Torus L → ℝ) (u : J → Torus L) (a : J) {r s G : ℝ} {cap : ℕ}
    (hr : 0 < r) (hs : 0 ≤ s) (hG : 0 ≤ G)
    (hf : Integrable f volume) (hf₀ : ∀ x, 0 ≤ f x) (hNorm : (∫ x, f x) = 1)
    (hUpper : ∀ᵐ x ∂(volume : Measure (Torus L)), f x ≤ G / r ^ 3)
    (hSupport : ∀ x, f x ≠ 0 → torusDistance L (anchor a) x ≤ 6 * r)
    (hOutside : ∀ j ≠ a, torusDistance L (anchor j) (u j) ≤ 6 * r)
    (hCap : (deletionTorusAnchorNeighbors L anchor (12 * r + s) a).card ≤ cap) :
    let Z := ∫ x, (deletionRetainedFixedAllowed L (Finset.univ.erase a) u s).indicator f x
    1 - (4 * Real.pi * G * (cap : ℝ) / r ^ 3) * s ^ 3 ≤ Z ∧ Z ≤ 1 := by
  let N := deletionTorusAnchorNeighbors L anchor (12 * r + s) a
  rw [deletionRetainedSiteUnary_eq_neighbors L anchor f u a hSupport hOutside]
  have hCount : (N.erase a).card ≤ cap := (Finset.card_erase_le).trans hCap
  have hMass := deletionExteriorMass_bounds (μ := (volume : Measure (Torus L)))
    (N.erase a) (fun j ↦ deletionTorusExclusionBall L (u j) s) hCount hf hf₀ hNorm
    (fun j _ ↦ measurableSet_deletionTorusExclusionBall L (u j) s)
    (by positivity : 0 ≤ 4 * Real.pi * s ^ 3) (fun j _ ↦ volume_deletionTorusExclusionBall_le L (u j) hs)
    (div_nonneg hG (by positivity)) hUpper
  have hCost : (G / r ^ 3) * ((cap : ℝ) * (4 * Real.pi * s ^ 3)) =
      (4 * Real.pi * G * (cap : ℝ) / r ^ 3) * s ^ 3 := by ring
  simpa only [hCost, deletionRetainedFixedAllowed, N] using hMass

namespace DeletionTransportSurvivorGeometry

variable {I A X P V : Type*} [DecidableEq I] [DecidableEq P] [DecidableEq V]
  {C : OpenArmFreezeContext I A X P V} {S : Finset I} {d : I → OpenArmFreezeRecord A X}
  {L : SideLength} {r : ℝ} (geometry : DeletionTransportSurvivorGeometry C S d L r)

/-- The terminal Rule 2 cap yields the conditional normalization cost.
At the paper's clearance `δ^(1/16)`, the resulting loss is of order `δ^(3/16)`
with an explicit coefficient independent of the torus side. -/
theorem retainedSiteMass_bounds (labels : J ↪ I)
    (hLabels : ∀ j, labels j ∈ C.terminalSurvivors S d)
    (f : Torus L → ℝ) (u : J → Torus L) (a : J) {δ G : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hs : δ ^ (1 / 16 : ℝ) ≤ r) (hG : 0 ≤ G)
    (hf : Integrable f volume) (hf₀ : ∀ x, 0 ≤ f x) (hNorm : (∫ x, f x) = 1)
    (hUpper : ∀ᵐ x ∂(volume : Measure (Torus L)), f x ≤ G / r ^ 3)
    (hSupport : ∀ x, f x ≠ 0 → torusDistance L (geometry.anchor (labels a)) x ≤ 6 * r)
    (hOutside : ∀ j ≠ a, torusDistance L (geometry.anchor (labels j)) (u j) ≤ 6 * r) :
    let Z := ∫ x, (deletionRetainedFixedAllowed L (Finset.univ.erase a) u (δ ^ (1 / 16 : ℝ))).indicator f x
    1 - (4 * Real.pi * G * (C.anchorCap : ℝ) / r ^ 3) * δ ^ (3 / 16 : ℝ) ≤ Z ∧ Z ≤ 1 := by
  have hCap : (deletionTorusAnchorNeighbors L (geometry.anchor ∘ labels)
      (12 * r + δ ^ (1 / 16 : ℝ)) a).card ≤ C.anchorCap := by
    classical
    exact geometry.card_anchorFilter_le_of_survivors labels hLabels (hLabels a)
      (by linarith only [hr, hs] : 12 * r + δ ^ (1 / 16 : ℝ) ≤ 50 * r)
  have hMass := deletionRetainedSiteMass_bounds L (geometry.anchor ∘ labels) f u a
    hr (Real.rpow_nonneg hδ _) hG hf hf₀ hNorm hUpper hSupport hOutside hCap
  have hPow : (δ ^ (1 / 16 : ℝ)) ^ (3 : ℕ) = δ ^ (3 / 16 : ℝ) := by
    rw [← Real.rpow_mul_natCast hδ]
    norm_num
  simpa only [hPow] using hMass

end DeletionTransportSurvivorGeometry

/-- In the canonical subperiod law a positive Gibbs section supplies a
completion with nonzero arm weights. The arm tests on this completion
give both the `6r` support for the fixed positions and the local anchor
count for the chosen label. -/
theorem canonicalSubperiodRetainedSiteMass_bounds (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (r regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : CanonicalSubperiodLift b) (e : SubperiodFrozenMarkExterior b F)
    (labels : J ↪ {i : Fin b.particles // i ∉ F}) (f : J → Torus b.side → ℝ)
    (u : J → Torus b.side) (a : J) {G : ℝ}
    (hr : 0 < r) (hs : 0 ≤ clearance) (hsr : clearance ≤ r) (hG : 0 ≤ G)
    (hf : Integrable (f a) volume) (hf₀ : ∀ x, 0 ≤ f a x) (hNorm : (∫ x, f a x) = 1)
    (hUpper : ∀ᵐ x ∂(volume : Measure (Torus b.side)), f a x ≤ G / r ^ 3)
    (hRawSupport : ∀ j x, f j x ≠ 0 →
      canonicalSubperiodPairedArmFactor b v ht τ σ F r regularity clearance anchorCap visitorCap baseline fill
        e (labels j) x ≠ 0)
    (hSection : 0 < ∫ x, deletionCompleteGibbsWeight (fun y z ↦ torusDistance b.side y z ≤ clearance)
      f (Function.update u a x)) :
    let Z := ∫ x, (deletionRetainedFixedAllowed b.side (Finset.univ.erase a) u clearance).indicator (f a) x
    1 - (4 * Real.pi * G * (anchorCap : ℝ) / r ^ 3) * clearance ^ 3 ≤ Z ∧ Z ≤ 1 := by
  classical
  let anchor := canonicalSubperiodRouteAnchor b τ σ F e ∘ labels
  let W x := deletionCompleteGibbsWeight (fun y z ↦ torusDistance b.side y z ≤ clearance)
    f (Function.update u a x)
  have hExists : ∃ x, W x ≠ 0 := by
    by_contra! h
    exact hSection.ne' (by change (∫ x, W x) = 0; simp [h])
  obtain ⟨x, hx⟩ := hExists
  have hUnary (j : J) : f j (Function.update u a x j) ≠ 0 := by
    apply fun hj ↦ hx ?_
    unfold W deletionCompleteGibbsWeight deletionPositionGibbsWeight
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, zero_mul]
  have hSupport (j : J) (y : Torus b.side) (hy : f j y ≠ 0) :
      torusDistance b.side (anchor j) y ≤ 6 * r :=
    (canonicalSubperiodRouteAnchor_support b v ht τ σ F r regularity clearance anchorCap visitorCap
      baseline fill e y (labels j) (hRawSupport j y hy)).1
  have hOutside (j : J) (hj : j ≠ a) : torusDistance b.side (anchor j) (u j) ≤ 6 * r :=
    hSupport j (u j) (by simpa only [Function.update_of_ne hj] using hUnary j)
  have hCap : (deletionTorusAnchorNeighbors b.side anchor (12 * r + clearance) a).card ≤ anchorCap :=
    canonicalSubperiodRouteAnchor_count_le b v ht τ σ F r regularity clearance anchorCap visitorCap
      baseline fill labels e x (labels a) (hRawSupport a x (by simpa only [Function.update_self] using hUnary a))
      (by linarith only [hr, hsr] : 12 * r + clearance ≤ 50 * r)
  exact deletionRetainedSiteMass_bounds b.side anchor (f a) u a hr hs hG hf hf₀ hNorm hUpper
    (hSupport a) hOutside hCap

end
end BoseEinstein
