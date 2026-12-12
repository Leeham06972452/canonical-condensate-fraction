import BoseEinstein.PinnedTorusTube

/-!
# From a lifted target path to its centered bridge noise
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The lifted target with its endpoint interpolation removed, in
standard bridge units. -/
def liftTargetBridgeNoise (t : ℝ) (f : C(Time, ℝ)) : C(Time, ℝ) :=
  ⟨fun s ↦ (f s - f 0 - (s : ℝ) * (f 1 - f 0)) / Real.sqrt (2 * t), by fun_prop⟩

private theorem liftTargetBridgeNoise_pin (t : ℝ) (f : C(Time, ℝ)) :
    liftTargetBridgeNoise t f 0 = 0 ∧ liftTargetBridgeNoise t f 1 = 0 := by
  constructor
  · change (f 0 - f 0 - (0 : ℝ) * (f 1 - f 0)) / _ = 0
    simp
  · change (f 1 - f 0 - (1 : ℝ) * (f 1 - f 0)) / _ = 0
    simp

private theorem liftTargetBridgeNoise_abs_le {t R : ℝ} (ht : 0 < t) (f : C(Time, ℝ))
    (hf : ∀ s, |f s| ≤ R) (s : Time) :
    |liftTargetBridgeNoise t f s| ≤ 4 * R / Real.sqrt (2 * t) := by
  let σ := Real.sqrt (2 * t)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hF : |f 1 - f 0| ≤ 2 * R := (abs_sub _ _).trans (by linarith [hf 1, hf 0])
  have hS : |(s : ℝ) * (f 1 - f 0)| ≤ 2 * R := by
    rw [abs_mul, abs_of_nonneg s.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) s.property.2).trans hF
  change |(f s - f 0 - (s : ℝ) * (f 1 - f 0)) / σ| ≤ _
  rw [abs_div, abs_of_pos hσ]
  apply div_le_div_of_nonneg_right _ hσ.le
  exact (abs_sub _ _).trans (by linarith [abs_sub (f s) (f 0), hf s, hf 0])

private theorem liftTargetBridgeNoise_dist_le {t : ℝ} (ht : 0 < t) (f : C(Time, ℝ)) (s u : Time) :
    dist (liftTargetBridgeNoise t f s) (liftTargetBridgeNoise t f u) ≤
      (dist (f s) (f u) + dist s u * |f 1 - f 0|) / Real.sqrt (2 * t) := by
  let σ := Real.sqrt (2 * t)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  change dist ((f s - f 0 - (s : ℝ) * (f 1 - f 0)) / σ)
      ((f u - f 0 - (u : ℝ) * (f 1 - f 0)) / σ) ≤ _
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hσ]
  apply div_le_div_of_nonneg_right _ hσ.le
  rw [show f s - f 0 - (s : ℝ) * (f 1 - f 0) - (f u - f 0 - (u : ℝ) * (f 1 - f 0)) =
    (f s - f u) - ((s : ℝ) - (u : ℝ)) * (f 1 - f 0) by ring]
  rw [show dist s u = dist (s : ℝ) (u : ℝ) from rfl]
  simpa only [abs_mul, ← Real.dist_eq] using
    abs_sub (f s - f u) (((s : ℝ) - (u : ℝ)) * (f 1 - f 0))

/-- Taking the centered noise preserves a common bound and modulus,
including when the endpoints of the target paths vary. -/
theorem exists_compact_liftTargetBridgeNoiseFamily {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R)
    (A : Set C(Time, ℝ)) (hBound : ∀ f ∈ A, ∀ s, |f s| ≤ R)
    (hMod : ∀ ε > 0, ∃ δ > 0, ∀ f ∈ A, ∀ s u, dist s u < δ → dist (f s) (f u) < ε) :
    ∃ K : Set C(Time, ℝ), IsCompact K ∧ (∀ g ∈ K, g 0 = 0 ∧ g 1 = 0) ∧
      ∀ f ∈ A, liftTargetBridgeNoise t f ∈ K := by
  let σ := Real.sqrt (2 * t)
  let S := liftTargetBridgeNoise t '' A
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hB : ∀ g ∈ S, ∀ s, |g s| ≤ 4 * R / σ := by
    rintro _ ⟨f, hf, rfl⟩ s
    exact liftTargetBridgeNoise_abs_le ht f (hBound f hf) s
  have hP : ∀ g ∈ S, g 0 = 0 ∧ g 1 = 0 := by
    rintro _ ⟨f, _, rfl⟩
    exact liftTargetBridgeNoise_pin t f
  have hM : ∀ ε > 0, ∃ δ > 0, ∀ g ∈ S, ∀ s u, dist s u < δ → dist (g s) (g u) < ε := by
    intro ε hε
    let τ := ε * σ / 2
    have hτ : 0 < τ := by dsimp only [τ]; positivity
    obtain ⟨d, hd, hd'⟩ := hMod τ hτ
    let δ := min d (τ / (2 * R + 1))
    have hD : 0 < 2 * R + 1 := by linarith
    refine ⟨δ, lt_min hd (div_pos hτ hD), ?_⟩
    rintro _ ⟨f, hf, rfl⟩ s u hsu
    have hf' := hd' f hf s u (hsu.trans_le (min_le_left _ _))
    have hF : |f 1 - f 0| ≤ 2 * R + 1 := (abs_sub _ _).trans (by linarith [hBound f hf 1, hBound f hf 0])
    have hU : dist s u * |f 1 - f 0| < τ :=
      (mul_le_mul_of_nonneg_left hF dist_nonneg).trans_lt
        ((lt_div_iff₀ hD).mp (hsu.trans_le (min_le_right _ _)))
    refine (liftTargetBridgeNoise_dist_le ht f s u).trans_lt ((div_lt_iff₀ hσ).mpr ?_)
    dsimp only [τ] at hf' hU
    linarith
  obtain ⟨K, hK, hSK, hPin⟩ := exists_compact_pinnedPathFamily S hB hP hM
  exact ⟨K, hK, hPin, fun f hf ↦ hSK ⟨f, hf, rfl⟩⟩

/-- Project a family of lifted scalar paths translated by a configuration. -/
def translatedLiftedTrajectory (b : Box) (X : Configuration b) (f : CoordinatePaths b.particles) :
    ConfigurationPath b.particles b.side :=
  ⟨fun s i j ↦ X i j + (f (i, j) s : AddCircle b.side.val), by fun_prop⟩

set_option maxHeartbeats 1050000 in
/-- Bounded lifted paths with a common modulus have uniformly positive
pinned tube mass relative to the free endpoint kernel. -/
theorem exists_lifted_bridgeEndpointKernel_tube_fraction_lower {t ε R : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (hR : 0 ≤ R) (A : Set C(Time, ℝ))
    (hBound : ∀ f ∈ A, ∀ s, |f s| ≤ R)
    (hMod : ∀ δ > 0, ∃ η > 0, ∀ f ∈ A, ∀ s u, dist s u < η → dist (f s) (f u) < δ) :
    ∃ p : ℝ≥0∞, 0 < p ∧ p ≤ 1 ∧ ∀ (b : Box), 1 ≤ b.side.val →
      ∀ (X : Configuration b) (f : CoordinatePaths b.particles), (∀ j, f j ∈ A) →
      ∀ (w : ConfigurationPath b.particles b.side → ℝ≥0∞),
      let γ := translatedLiftedTrajectory b X f
      (∀ ω, (∀ s i, torusDistance b.side (ω s i) (γ s i) < ε) → 1 ≤ w ω) →
      p ^ b.particles * bridgeEndpointKernel b t (fun _ ↦ 1) (pathEndpoints b γ) ≤
        bridgeEndpointKernel b t w (pathEndpoints b γ) := by
  obtain ⟨K, hK, hPin, hNoise⟩ := exists_compact_liftTargetBridgeNoiseFamily ht hR A hBound hMod
  obtain ⟨p, hp, hp₁, hTube⟩ := exists_bridgeEndpointKernel_tube_fraction_lower (R := 2 * R) ht hε K hK hPin
  refine ⟨p, hp, hp₁, ?_⟩
  intro b hb X f hf w γ hw
  let z : ConfigurationDisplacement b := fun j ↦ f j 1 - f j 0
  let g : CoordinatePaths b.particles := fun j ↦ liftTargetBridgeNoise t (f j)
  let e := pathEndpoints b γ
  have hz : displaceConfiguration b e.1 z = e.2 := by
    funext i j
    change X i j + (f (i, j) 0 : AddCircle b.side.val) +
      ((f (i, j) 1 - f (i, j) 0 : ℝ) : AddCircle b.side.val) =
      X i j + (f (i, j) 1 : AddCircle b.side.val)
    rw [add_assoc, ← AddCircle.coe_add]
    congr 2
    ring
  have hZ (j : Direction b) : |z j| ≤ 2 * R :=
    (abs_sub _ _).trans (by linarith [hBound (f j) (hf j) 1, hBound (f j) (hf j) 0])
  have hγ : bridgeTrajectory b t ((z, g), e.1) = γ := by
    apply ContinuousMap.ext
    intro s
    funext i j
    let u : Direction b := (i, j)
    let σ := Real.sqrt (2 * t)
    have hσ : σ ≠ 0 := (Real.sqrt_pos.mpr (by positivity : 0 < 2 * t)).ne'
    change X i j + (f u 0 : AddCircle b.side.val) +
      (((s : ℝ) * (f u 1 - f u 0) + σ * ((f u s - f u 0 - (s : ℝ) * (f u 1 - f u 0)) / σ) : ℝ) :
        AddCircle b.side.val) = X i j + (f u s : AddCircle b.side.val)
    rw [add_assoc, ← AddCircle.coe_add]
    congr 2
    field_simp
    ring
  exact hTube b hb e z g hz hZ (fun j ↦ hNoise _ (hf j)) w (by rwa [hγ])

end
end BoseEinstein
