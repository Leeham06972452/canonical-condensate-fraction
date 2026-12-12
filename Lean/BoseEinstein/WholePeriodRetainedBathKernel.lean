import BoseEinstein.WholePeriodBathPhysicalClocks

/-! # Gaussian retention with the physical whole-period bath -/

namespace BoseEinstein.MarkedSegment.WholePeriodBath

open Set MeasureTheory
open OAI.HardSphere.GaussianPacking OAI.HardSphere.Bridge
open OAI.HardSphere.Wiener (Time)
open scoped ENNReal

noncomputable section

/-- The buffer expressed as a fraction of an elementary half-period. -/
def diluteBuffer (β u : ℝ) : ℝ := u ^ (1 / 4 : ℝ) / (β / 2)

theorem diluteBuffer_nonneg {β u : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) :
    0 ≤ diluteBuffer β u := div_nonneg (Real.rpow_nonneg hu _) (by positivity)

theorem diluteBuffer_lt_half {β u : ℝ} (hβ : 0 < β)
    (hWidth : 2 * u ^ (1 / 4 : ℝ) < β / 2) : diluteBuffer β u < 1 / 2 := by
  unfold diluteBuffer
  exact (div_lt_iff₀ (by positivity : 0 < β / 2)).mpr (by linarith only [hWidth])

theorem diluteBuffer_scale {β u : ℝ} (hβ : 0 < β) :
    (β / 2) * diluteBuffer β u = u ^ (1 / 4 : ℝ) := by
  unfold diluteBuffer
  rw [mul_comm, div_mul_cancel₀ _ (by positivity : β / 2 ≠ 0)]

variable {F ι : Type*} {k : ℕ} (L : Layout F ι k)

/-- The geometry whose full-pin buffers have the actual dilute width
in physical time. -/
def Layout.diluteGeometry {β u : ℝ} (hβ : 0 < β) (hu : 0 ≤ u)
    (hWidth : 2 * u ^ (1 / 4 : ℝ) < β / 2) :
    DeletionArmBathGeometry F (L.Interval (diluteBuffer β u)) :=
  L.geometry β (diluteBuffer β u) (diluteBuffer_nonneg hβ hu) (diluteBuffer_lt_half hβ hWidth)

/-- When the supplied lifts project to the original labelled path, the
physical pin gap is exactly the separation test on the recorded cut
positions. -/
theorem Layout.diluteGeometry_covers_of_original_cut_separation
    (side : SideLength) (γ : ι → ℝ → Torus side) {β u gap : ℝ}
    (hβ : 0 < β) (hu : 0 ≤ u) (hWidth : 2 * u ^ (1 / 4 : ℝ) < β / 2)
    (hJoin : ∀ i, γ i β = γ (L.permutation i) 0) (anchor mark : Point) :
    let G := L.diluteGeometry hβ hu hWidth
    let project (p : Point) : Torus side := fun j ↦ (p j : AddCircle side.val)
    (∀ c, project (if c then mark else anchor) = wholeCutPosition γ β (L.outerCut c)) →
    (∀ f c, project (G.lift f (pinTime c)) = γ (L.label f) (L.frozenPhase β f (pinTime c))) →
    (∀ f c, L.outerCut c ≠ L.frozenCut f (L.bathPin f c) →
      gap ≤ torusDistance side (wholeCutPosition γ β (L.outerCut c))
        (wholeCutPosition γ β (L.frozenCut f (L.bathPin f c)))) →
    G.Covers ((halfPieces k : ℝ) * (β / 2)) u (gap / 2) anchor mark := by
  intro G project hOuter hFrozen hGap
  apply L.geometry_covers_of_torus_separation side hβ (diluteBuffer_nonneg hβ hu)
    (diluteBuffer_lt_half hβ hWidth) (diluteBuffer_scale hβ) anchor mark
  intro f c hDistinct
  change gap ≤ torusDistance side (project (if c then mark else anchor))
    (project (G.lift f (pinTime (L.bathPin f c))))
  rw [hOuter c, hFrozen f, L.frozenPhase_pin_path_eq_cutPosition γ β hJoin]
  exact hGap f c hDistinct

/-- On the actual whole-period clock, the bath interaction leaves the
stated retained fraction of the direct Gaussian. The interval cap counts
all frozen pieces and all moving elementary half-periods. -/
theorem Layout.retainedLiftedKernel_bounds_of_physical [Fintype F]
    (side : SideLength) (interaction : Interaction) {β T u r gap frozenBound : ℝ}
    (hβ : 0 < β) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hWidth : 2 * u ^ (1 / 4 : ℝ) < β / 2)
    (anchor mark : Point) (hr : 0 ≤ r) (hChord : openArmLiftedNorm (mark - anchor) ≤ 6 * r)
    (qualityLoss η : ℝ≥0∞) :
    let t := (halfPieces k : ℝ) * (β / 2)
    let G := L.diluteGeometry hβ hu.le hWidth
    let C := 3 * (Fintype.card F : ℝ) * (halfPieces k : ℝ)
    let project (p : Point) : Torus side := fun j ↦ (p j : AddCircle side.val)
    t ≤ T →
    6 * r * u ^ (1 / 4 : ℝ) ≤ t * (u ^ (1 / 16 : ℝ) / 20) →
    6 * r * u ^ (7 / 4 : ℝ) ≤ t * (u ^ (4 / 5 : ℝ) / 2) →
    (∀ f, RegularPiece u (L.frozen f) (Icc 0 (β / 2))) →
    (∀ f c, L.outerCut c ≠ L.frozenCut f (L.bathPin f c) →
      gap ≤ torusDistance side (project (if c then mark else anchor)) (project (G.lift f (G.pin f c)))) →
    confinementRange interaction + 2 * (u ^ (1 / 16 : ℝ) / 10) < gap / 2 →
    confinementRange interaction ≤ u ^ (4 / 5 : ℝ) →
    (∀ f s v, G.overlap f s v → openArmLiftedNorm (G.lift f v - anchor) ≤ frozenBound) →
    10 * r + frozenBound ≤ side.val / 2 →
    law (deletionArmGood t β anchor mark r u (confinementRange interaction))ᶜ ≤ qualityLoss →
    η ≤ 1 - (qualityLoss + DeletionArmBathGeometry.bathLoss T C u) →
    let kernel := (G.mesh T u).retainedLiftedKernel side interaction (L.phaseLaw β) t anchor mark G.lift
      (deletionArmGood t β anchor mark r u (confinementRange interaction))
    η * deletionArmDirectGaussian t (fun j ↦ mark j - anchor j) ≤ kernel ∧
      kernel ≤ freeTorusHeatKernel side t (project anchor) (project mark) := by
  intro t G C project hT hCoarseDrift hFineDrift hFrozen hGap hSep hRange hLift hRoom hQuality hFrac
  let b := diluteBuffer β u
  have hb := diluteBuffer_nonneg hβ hu.le
  have hHalf := diluteBuffer_lt_half hβ hWidth
  have hScale := diluteBuffer_scale (u := u) hβ
  let _ : Fintype (L.Interval b) := Fintype.ofFinite _
  have hN : (1 : ℝ) ≤ halfPieces k := by exact_mod_cast halfPieces_pos k
  have hPeriod : 0 < β / 2 := by positivity
  have ht₀ : β / 2 ≤ t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hN hPeriod.le
  have ht := hPeriod.trans_le ht₀
  have hCoarse : u ^ (1 / 4 : ℝ) ≤ t := by
    have h₀ : 0 ≤ u ^ (1 / 4 : ℝ) := Real.rpow_nonneg hu.le _
    linarith only [hWidth, h₀, ht₀]
  have hDur : ∀ f, 0 ≤ G.duration f ∧ G.duration f ≤ T := fun _ ↦ ⟨hPeriod.le, ht₀.trans hT⟩
  have hClocks := L.geometry_clock_bounds β b hb hHalf
  have hInterior : ∀ j q, u ^ (1 / 4 : ℝ) / t ≤ (G.armClock j q : ℝ) ∧
      u ^ (1 / 4 : ℝ) / t ≤ 1 - (G.armClock j q : ℝ) := by
    intro j q
    have h := hClocks.2.2 j q
    rwa [normalized_buffer (k := k) hβ hScale] at h
  have hCard : (Fintype.card (L.Interval b) : ℝ) ≤ C := by
    dsimp only [C]
    exact_mod_cast L.interval_card_le (b := b)
  have hCovers := L.geometry_covers_of_torus_separation side hβ hb hHalf hScale anchor mark hGap
  exact G.retainedLiftedKernel_bounds side interaction (L.phaseLaw β) (L.geometry_phase_support β b hb hHalf)
    anchor mark ht hT hu hu₁ hr hChord hCoarse hCoarseDrift hFineDrift hDur hFrozen hCovers hSep hRange
    hClocks.1 hClocks.2.1 hInterior hLift hRoom hCard qualityLoss η hQuality hFrac

end
end BoseEinstein.MarkedSegment.WholePeriodBath
