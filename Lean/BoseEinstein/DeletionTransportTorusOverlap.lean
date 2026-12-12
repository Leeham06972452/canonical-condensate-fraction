import BoseEinstein.DeletionTransportGibbsOverlapExterior
import BoseEinstein.DeletionTransportTorusGraph

/-! # The finite overlap for hard exclusions on the torus -/

namespace BoseEinstein

open Filter MeasureTheory

noncomputable section

variable {J K : Type*} {V : J → Type*} [Fintype J] [DecidableEq J]
  [∀ j, Fintype (V j)] [DecidableEq (Σ j, V j)]

/-- The finite overlap bound on the torus uses only caps on the number of
neighboring anchors and fixed exterior exclusions. Both use the same
cubic bound for the volume of an exclusion ball. -/
theorem integral_deletionTorusGibbsOverlapIntegrand_le
    (L : SideLength) (u₀ : (j : J) → V j → Torus L) (A B C : Finset J)
    (anchor : (Σ j, V j) → Torus L) (r s : ℝ) (hs₀ : 0 ≤ s) (hs : s ≤ r)
    (f g₁ g₂ : (j : J) → V j → Torus L → ℝ)
    (ext : (j : J) → V j → Finset K) (center : (j : J) → V j → K → Torus L)
    {M ε G : ℝ} {d dExt I : ℕ}
    (hf : DeletionGibbsUnaryBounds volume M f) (hg₁ : DeletionGibbsUnaryBounds volume M g₁)
    (hg₂ : DeletionGibbsUnaryBounds volume M g₂) (hM₀ : 0 ≤ M)
    (hExtCount : ∀ j a, (ext j a).card ≤ dExt)
    (hCap : ∀ a, (deletionTorusAnchorNeighbors L anchor (50 * r) a).card ≤ d)
    (hε₁ : ε ≤ 1 / 2) (hG : 1 ≤ G)
    (hEdgeCount : (deletionCrossBlockEdges (deletionTorusAnchorEdges L anchor r s)).card ≤ 2 * I)
    (hCommonCount : C.card ≤ I) (hCommon : ∀ j ∈ C, Subsingleton (V j))
    (h₁ : ∀ j ∉ A, g₁ j = f j) (h₂ : ∀ j ∉ B, g₂ j = f j)
    (hC : ∀ j ∈ A ∩ B, j ∉ C → g₁ j = f j ∨ g₂ j = f j)
    (hDom₁ : ∀ j a x, g₁ j a x ≤ G * f j a x) (hDom₂ : ∀ j a x, g₂ j a x ≤ G * f j a x) :
    let v := 4 * Real.pi * s ^ 3
    let m := 1 - M * ((dExt : ℝ) * v)
    let M' := M / m
    let E := deletionTorusAnchorEdges L anchor r s
    let H : Torus L → Torus L → ℝ := fun x y ↦ if torusDistance L x y ≤ s then 0 else 1
    let μB := fun j ↦ Measure.pi (fun _ : V j ↦ (volume : Measure (Torus L)))
    let masked (w : (j : J) → V j → Torus L → ℝ) (j : J) (a : V j) :=
      (⋃ k ∈ ext j a, deletionTorusExclusionBall L (center j a k) s)ᶜ.indicator (w j a)
    0 < m → 0 < 1 - M' * (((2 * d : ℕ) : ℝ) * v) →
    M' * v / (1 - M' * (((2 * d : ℕ) : ℝ) * v)) ≤ ε →
    (∫ u, deletionGibbsOverlapIntegrand μB A B
      (deletionGibbsWeight E (masked f) H) (deletionGibbsWeight E (masked g₁) H)
      (deletionGibbsWeight E (masked g₂) H) u ∂Measure.pi μB) ≤
      Real.exp (14 * ε * (I : ℝ)) * (G / m) ^ C.card := by
  intro v m M' E H μB masked hm hSmall hε
  let bad (x y : Torus L) : Prop := torusDistance L x y ≤ s
  have hBad : MeasurableSet {p : Torus L × Torus L | bad p.1 p.2} :=
    measurableSet_le (continuous_torusDistance L).measurable measurable_const
  have hVol (y : Torus L) : (volume : Measure (Torus L)).real {x | bad x y} ≤ v := by
    simpa only [bad, deletionTorusExclusionBall, torusDistance_comm L] using
      volume_deletionTorusExclusionBall_le L y hs₀
  exact integral_deletionGibbsOverlapIntegrand_le_of_exterior volume u₀ A B C E f g₁ g₂
    ext (fun j a k ↦ deletionTorusExclusionBall L (center j a k) s) bad
    (fun e he ↦ ((mem_deletionTorusAnchorEdges L anchor r s e).1 he).1) hBad
    (fun x y ↦ by dsimp [bad]; rw [torusDistance_comm L x y])
    hf hg₁ hg₂ hM₀ (by dsimp [v]; positivity) hVol hExtCount
    (fun j a k _ ↦ measurableSet_deletionTorusExclusionBall L (center j a k) s)
    (fun j a k _ ↦ volume_deletionTorusExclusionBall_le L (center j a k) hs₀) hm
    (fun a ↦ card_deletionIncidentEdges_torusAnchorEdges_le_of_anchorCap L anchor (hs₀.trans hs) hs a (hCap a))
    hSmall hε hε₁ hG hEdgeCount hCommonCount hCommon h₁ h₂ hC hDom₁ hDom₂

end
end BoseEinstein
