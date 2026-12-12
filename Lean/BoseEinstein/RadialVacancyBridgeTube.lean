import BoseEinstein.TorusLocalPosition
import BoseEinstein.PinnedLiftedTargets

/-!
# Bridge vacancy within a regular set of particle paths
-/

namespace BoseEinstein

open Set MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Local path conditions used to construct a vacant bridge tube. -/
structure RegularVacancyGroup {n : ℕ} {L : SideLength} (a r R gap : ℝ) (m : ℕ)
    (δ : ℝ → ℝ) (z : Torus L) (X : ConfigurationPath n L) : Prop where
  radius : ∀ s i, r ≤ torusDistance L z (X s i) ∧ torusDistance L z (X s i) ≤ R
  clearance : ∀ s (i j : Fin n), i < j → a + gap ≤ torusDistance L (X s i) (X s j)
  cut : (∀ i, 3 * a ≤ torusDistance L z (X 0 i)) ∧ (∀ i, 3 * a ≤ torusDistance L z (X 1 i))
  noChain : ∀ s (p : Fin (m + 1) → Fin n), Function.Injective p →
    torusDistance L z (X s (p 0)) ≤ 3 * a →
    clearancePathCost (hardSphereRadialCost L a (X s)) p ≤ 3 * a → False
  motion : ∀ ε > 0, ∀ s u, dist s u < δ ε → ∀ i, torusDistance L (X s i) (X u i) ≤ ε

theorem norm_torusVacancyRadialLift_le {ι : Type*} (L : SideLength) {a R : ℝ} (ha : 0 ≤ a)
    (z : Torus L) (X : ι → Torus L) (i : ι) (hX : 0 < torusDistance L z (X i))
    (hR : torusDistance L z (X i) ≤ R) : ‖torusVacancyRadialLift L a z X i‖ ≤ R + 3 * a := by
  have h₀ : torusLocalPosition L z (X i) ≠ 0 := norm_pos_iff.mp (by rwa [norm_torusLocalPosition])
  have hd := (hardSphereRadialIncrease_nonneg_and_clear L ha z X i).1
  rw [torusVacancyRadialLift, norm_radialPush _ h₀ hd, norm_torusLocalPosition]
  exact add_le_add hR (hardSphereRadialIncrease_le L ha z X i)

set_option maxHeartbeats 950000 in
/-- The deformed coordinate paths share a single bounded family and
modulus across all boxes and all groups satisfying the local tests. -/
theorem exists_radialVacancyLiftedPathFamily {a r R gap : ℝ} (ha : 0 < a) (hr : 0 < r)
    (m : ℕ) (δ : ℝ → ℝ) (hδ : ∀ ε > 0, 0 < δ ε) :
    ∃ A : Set C(Time, ℝ), (∀ f ∈ A, ∀ s, |f s| ≤ R + 3 * a) ∧
      (∀ ε > 0, ∃ η > 0, ∀ f ∈ A, ∀ s u, dist s u < η → dist (f s) (f u) < ε) ∧
      ∀ (b : Box), 2 * R ≤ b.side.val / 2 →
      ∀ (z : Torus b.side) (X : ConfigurationPath b.particles b.side),
      RegularVacancyGroup a r R gap m δ z X →
      ∃ f : CoordinatePaths b.particles, (∀ j, f j ∈ A) ∧
        ∀ j s, f j s = torusVacancyRadialLift b.side a z (X s) j.1 j.2 := by
  let C := 1 + (m : ℝ) + 6 * a / r
  have hC : 0 < C := by dsimp only [C]; positivity
  let A : Set C(Time, ℝ) := {f |
    (∀ s, |f s| ≤ R + 3 * a) ∧
      ∀ ε > 0, ∀ s u, dist s u < δ (ε / (2 * C)) → dist (f s) (f u) < ε}
  refine ⟨A, fun f hf ↦ hf.1, fun ε hε ↦ ⟨δ (ε / (2 * C)), hδ _ (by positivity), ?_⟩, ?_⟩
  · exact fun f hf ↦ hf.2 ε hε
  · intro b hb z X hX
    let v (j : Direction b) (s : Time) : ℝ := torusVacancyRadialLift b.side a z (X s) j.1 j.2
    have hV (j : Direction b) (ε : ℝ) (hε : 0 < ε) (s u : Time)
        (hsu : dist s u < δ (ε / (2 * C))) : dist (v j s) (v j u) < ε := by
      let η := ε / (2 * C)
      have hη : 0 < η := by dsimp only [η]; positivity
      have hMove := hX.motion η hη s u hsu
      have hLoc := torusDistance_eq_norm_torusLocalPosition_sub b.side z
        (X s j.1) (X u j.1) hb (hX.radius s j.1).2 (hX.radius u j.1).2
      have hPos := norm_radialPush_sub_le_of_no_closeChain b.side ha.le hr hη.le z
        (X s) (X u) m (hX.noChain s) (hX.noChain u) hMove j.1
        (torusLocalPosition b.side z (X s j.1)) (torusLocalPosition b.side z (X u j.1))
        (by rw [norm_torusLocalPosition]; exact (hX.radius s j.1).1)
        (by rw [norm_torusLocalPosition]; exact (hX.radius u j.1).1)
        (hLoc ▸ hMove j.1)
      have hCoord := abs_position_apply_le_norm
        (torusVacancyRadialLift b.side a z (X s) j.1 - torusVacancyRadialLift b.side a z (X u) j.1) j.2
      change |v j s - v j u| ≤ _ at hCoord
      rw [Real.dist_eq]
      refine (hCoord.trans hPos).trans_lt ?_
      change C * η < ε
      have hEq : C * η = ε / 2 := by
        dsimp only [η]
        field_simp
      linarith
    let f (j : Direction b) : C(Time, ℝ) := ⟨v j, Metric.continuous_iff.mpr
      (fun u ε hε ↦ ⟨δ (ε / (2 * C)), hδ _ (by positivity), fun s hsu ↦ hV j ε hε s u hsu⟩)⟩
    refine ⟨f, fun j ↦ ⟨fun s ↦ ?_, hV j⟩, fun _ _ ↦ rfl⟩
    exact (abs_position_apply_le_norm _ j.2).trans (norm_torusVacancyRadialLift_le b.side ha.le z (X s) j.1
      (hr.trans_le (hX.radius s j.1).1) (hX.radius s j.1).2)

set_option maxHeartbeats 1100000 in
/-- For the endpoints of a regular local group, a positive uniform
fraction of the free bridge density gives a vacant, confined group.
Any weight equal to one on these paths has at least this mass. -/
theorem exists_radialVacancy_bridgeEndpointKernel_lower {a r R gap t : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hR : 0 ≤ R) (hgap : 0 < gap) (ht : 0 < t)
    (m : ℕ) (δ : ℝ → ℝ) (hδ : ∀ ε > 0, 0 < δ ε) :
    ∃ p : ℝ≥0∞, 0 < p ∧ p ≤ 1 ∧ ∀ (b : Box), 1 ≤ b.side.val → 2 * (R + 3 * a) ≤ b.side.val / 2 →
      ∀ (z : Torus b.side) (X : ConfigurationPath b.particles b.side),
      RegularVacancyGroup a r R gap m δ z X →
      ∀ (w : ConfigurationPath b.particles b.side → ℝ≥0∞),
      (∀ ω, ω ∈ staysAllowed b.particles b.side a →
        (∀ s i, torusDistance b.side (ω s i) (torusVacancyRadialPush b.side a z (X s) i) < min a gap / 10) →
        (∀ s i, 2 * a < torusDistance b.side (ω s i) z ∧ torusDistance b.side (ω s i) z < R + 4 * a) →
        1 ≤ w ω) →
      p ^ b.particles * bridgeEndpointKernel b t (fun _ ↦ 1) (pathEndpoints b X) ≤
        bridgeEndpointKernel b t w (pathEndpoints b X) := by
  let ε := min a gap / 10
  have hε : 0 < ε := div_pos (lt_min ha hgap) (by norm_num)
  have hεa : ε < a := (div_le_div_of_nonneg_right (min_le_left a gap) (by norm_num)).trans_lt (by linarith)
  have hεgap : 2 * ε < gap / 2 := by
    have h := div_le_div_of_nonneg_right (min_le_right a gap) (show 0 ≤ (10 : ℝ) by norm_num)
    change ε ≤ gap / 10 at h
    linarith
  obtain ⟨A, hA, hMod, hTarget⟩ := exists_radialVacancyLiftedPathFamily (R := R) (gap := gap) ha hr m δ hδ
  obtain ⟨p, hp, hp₁, hTube⟩ := exists_lifted_bridgeEndpointKernel_tube_fraction_lower ht hε
    (by linarith : 0 ≤ R + 3 * a) A hA hMod
  refine ⟨p, hp, hp₁, fun b hb hSide z X hX w hw ↦ ?_⟩
  obtain ⟨f, hf, hF⟩ := hTarget b (by linarith) z X hX
  let γ := translatedLiftedTrajectory b (fun _ ↦ z) f
  have hγ (s : Time) (i : Fin b.particles) :
      γ s i = torusVacancyRadialPush b.side a z (X s) i := by
    funext j
    change z j + (f (i, j) s : AddCircle b.side.val) =
      (torusVacancyRadialLift b.side a z (X s) i j : AddCircle b.side.val) + z j
    rw [hF, add_comm]
  have hEnds : pathEndpoints b γ = pathEndpoints b X := by
    apply Prod.ext
    · funext i
      exact (hγ 0 i).trans (torusVacancyRadialPush_eq_self_of_cut b.side ha.le z (X 0) hX.cut.1 i)
    · funext i
      exact (hγ 1 i).trans (torusVacancyRadialPush_eq_self_of_cut b.side ha.le z (X 1) hX.cut.2 i)
  have hClear (s : Time) := torusVacancyRadialPush_clearance b.side ha.le hSide z (X s)
    (fun i ↦ ⟨hr.trans_le (hX.radius s i).1, (hX.radius s i).2⟩)
  have hφ : ∀ ω : ConfigurationPath b.particles b.side,
      (∀ s i, torusDistance b.side (ω s i) (γ s i) < ε) → 1 ≤ w ω := by
    intro ω hω
    apply hw ω
    · rintro _ ⟨s, rfl⟩ i j hij
      have hin := hX.clearance s i j hij
      have hPair := (hClear s).2 i j (by linarith)
      rw [← hγ s i, ← hγ s j] at hPair
      have hA := torusDistance_triangle b.side (γ s i) (ω s i) (γ s j)
      have hB := torusDistance_triangle b.side (ω s i) (ω s j) (γ s j)
      rw [torusDistance_comm b.side (γ s i) (ω s i)] at hA
      change a < torusDistance b.side (ω s i) (ω s j)
      linarith [hω s i, hω s j]
    · intro s i
      rw [← hγ s i]
      exact hω s i
    · intro s i
      have hLo := (hClear s).1 i
      have hNorm := norm_torusVacancyRadialLift_le b.side ha.le z (X s) i
        (hr.trans_le (hX.radius s i).1) (hX.radius s i).2
      have hHi : torusDistance b.side (γ s i) z ≤ R + 3 * a := by
        rw [hγ, torusVacancyRadialPush, torusDistance_projectLocalPosition_center_eq _ _ _ (by linarith)]
        exact hNorm
      rw [← hγ s i] at hLo
      have hA := torusDistance_triangle b.side (γ s i) (ω s i) z
      have hB := torusDistance_triangle b.side (ω s i) (γ s i) z
      rw [torusDistance_comm b.side (γ s i) (ω s i)] at hA
      exact ⟨by linarith [hω s i], by linarith [hω s i]⟩
  have h := hTube b hb (fun _ ↦ z) f hf w hφ
  change p ^ b.particles * bridgeEndpointKernel b t (fun _ ↦ 1) (pathEndpoints b γ) ≤
    bridgeEndpointKernel b t w (pathEndpoints b γ) at h
  rwa [hEnds] at h

end
end BoseEinstein
