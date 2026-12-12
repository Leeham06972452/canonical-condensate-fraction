import BoseEinstein.DeletionTransportCanonicalArmEndpoint
import BoseEinstein.DeletionTransportMutualArmBridge

/-! # The physical confinement and Euclidean modulus of a retained lift -/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OAI.HardSphere.PathCutoff (meshTime)
open OAI.HardSphere.Wiener (Time)
open scoped ENNReal

noncomputable section

private theorem meshBin_index_le_of_lt_two {n : ℕ} (hn : 0 < n) (i j : Fin n) (s q : Time)
    (hTime : |(meshTime i s : ℝ) - (meshTime j q : ℝ)| < 2 / (n : ℝ)) : j.val ≤ i.val + 2 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h := (abs_lt.mp hTime).1
  change -(2 / (n : ℝ)) < ((i.val : ℝ) + (s : ℝ)) / n - ((j.val : ℝ) + (q : ℝ)) / n at h
  rw [← neg_div, ← sub_div, div_lt_div_iff_of_pos_right hn'] at h
  have h' : (j.val : ℝ) < (i.val : ℝ) + 3 := by linarith only [h, s.property.2, q.property.1]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast h')

private theorem meshTime_one_eq_zero_of_next {n : ℕ} {i j : Fin n} (h : j.val = i.val + 1) :
    meshTime i 1 = meshTime j 0 := by
  apply Subtype.ext
  change ((i.val : ℝ) + 1) / n = ((j.val : ℝ) + 0) / n
  simp [h]

/-- A time separation smaller than two mesh widths still meets at most
three bins, so four bin increments suffice. -/
private theorem dist_le_four_mul_of_meshBin_lt_two {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (hn : 0 < n) (path : Time → X) {δ : ℝ}
    (hBin : ∀ (i : Fin n) (s : Time), dist (path (meshTime i s)) (path (meshTime i 0)) ≤ δ)
    {s q : Time} (hTime : |(s : ℝ) - (q : ℝ)| < 2 / (n : ℝ)) : dist (path s) (path q) ≤ 4 * δ := by
  obtain ⟨i, s, rfl⟩ := mesh_covers hn s
  obtain ⟨j, q, rfl⟩ := mesh_covers hn q
  have hδ : 0 ≤ δ := dist_nonneg.trans (hBin i 0)
  have hNext {i j : Fin n} (hij : j.val = i.val + 1) :
      dist (path (meshTime i 0)) (path (meshTime j 0)) ≤ δ := by
    rw [← meshTime_one_eq_zero_of_next hij, dist_comm]
    exact hBin i 1
  have hStarts (a b : Fin n) (h₀ : a.val ≤ b.val) (h₂ : b.val ≤ a.val + 2) :
      dist (path (meshTime a 0)) (path (meshTime b 0)) ≤ 2 * δ := by
    have hCase : b.val = a.val ∨ b.val = a.val + 1 ∨ b.val = a.val + 2 := by omega
    rcases hCase with hEq | hOne | hTwo
    · rw [Fin.ext hEq, dist_self]
      positivity
    · exact (hNext hOne).trans (by linarith only [hδ])
    · let c : Fin n := ⟨a.val + 1, by omega⟩
      exact (dist_triangle (path (meshTime a 0)) (path (meshTime c 0)) (path (meshTime b 0))).trans
        ((add_le_add (hNext (i := a) (j := c) rfl) (hNext (i := c) (j := b) hTwo)).trans_eq
          (two_mul δ).symm)
  have hCenter : dist (path (meshTime i 0)) (path (meshTime j 0)) ≤ 2 * δ := by
    rcases le_total i.val j.val with hij | hji
    · exact hStarts i j hij (meshBin_index_le_of_lt_two hn i j s q hTime)
    · rw [dist_comm]
      exact hStarts j i hji (meshBin_index_le_of_lt_two hn j i q s (by rwa [abs_sub_comm]))
  calc
    _ ≤ dist (path (meshTime i s)) (path (meshTime i 0)) +
        dist (path (meshTime i 0)) (path (meshTime j 0)) +
        dist (path (meshTime j 0)) (path (meshTime j q)) := dist_triangle4 _ _ _ _
    _ ≤ δ + 2 * δ + δ := add_le_add (add_le_add (hBin i s) hCenter)
      (by rw [dist_comm]; exact hBin j q)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
private theorem openArmLiftedNorm_sub_le_of_notMem_mesh {t u α δ D d : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hScale : u ^ α ≤ t) (a b : Point) (β : Bridge.Noise)
    (hδ : 0 ≤ δ) (hChord : openArmLiftedNorm (b - a) ≤ D) (hDrift : D * u ^ α ≤ t * d)
    (hGood : β ∉ deletionArmBadMesh t (deletionArmBinCount t u α) δ) {s q : Time}
    (hTime : t * |(s : ℝ) - (q : ℝ)| ≤ u ^ α) :
    openArmLiftedNorm (leg t a b β s - leg t a b β q) ≤ 8 * δ + d := by
  let n := deletionArmBinCount t u α
  let W (s : Time) : Position := WithLp.toLp 2 (fun j ↦ Real.sqrt (2 * t) * β j s)
  have hα : 0 < u ^ α := Real.rpow_pos_of_pos hu _
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos ht hα)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hD : 0 ≤ D := (norm_nonneg _).trans hChord
  have hUpper := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ht.le hα.le)) hα
  rw [add_mul, div_mul_cancel₀ _ hα.ne', one_mul] at hUpper
  change (n : ℝ) * u ^ α < t + u ^ α at hUpper
  have hWindow : u ^ α * (n : ℝ) < 2 * t := by linarith only [hUpper, hScale]
  have hTime' : |(s : ℝ) - (q : ℝ)| < 2 / (n : ℝ) := by
    apply (lt_div_iff₀ hn').mpr
    apply (mul_lt_mul_iff_of_pos_left ht).mp
    nlinarith only [(mul_le_mul_of_nonneg_right hTime hn'.le).trans_lt hWindow]
  have hBin (i : Fin n) (v : Time) : dist (W (meshTime i v)) (W (meshTime i 0)) ≤ 2 * δ := by
    have hCoord (j : Fin 3) : dist (W (meshTime i v) j) (W (meshTime i 0) j) ≤ δ := by
      rw [Real.dist_eq]
      change |Real.sqrt (2 * t) * β j (meshTime i v) - Real.sqrt (2 * t) * β j (meshTime i 0)| ≤ δ
      rw [← mul_sub]
      exact (pinnedBridgeBin_eval t i β v j).trans (le_of_not_ge fun h ↦ hGood (mem_iUnion.mpr ⟨i, h⟩))
    rw [PiLp.dist_eq_of_L2, Real.sqrt_le_left (by positivity : 0 ≤ 2 * δ)]
    calc
      _ ≤ ∑ _j : Fin 3, δ ^ 2 := Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ dist_nonneg (hCoord j) 2
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        nlinarith only [sq_nonneg δ]
  have hNoise := dist_le_four_mul_of_meshBin_lt_two hn W hBin hTime'
  rw [dist_eq_norm] at hNoise
  have hSplit : (WithLp.toLp 2 (leg t a b β s - leg t a b β q) : Position) =
      (W s - W q) + ((s : ℝ) - (q : ℝ)) • (WithLp.toLp 2 (b - a) : Position) := by
    ext j
    change (mean a b s j + Real.sqrt (2 * t) * β j s) - (mean a b q j + Real.sqrt (2 * t) * β j q) =
      (Real.sqrt (2 * t) * β j s - Real.sqrt (2 * t) * β j q) + ((s : ℝ) - (q : ℝ)) * (b j - a j)
    unfold mean
    ring
  have hMove : |(s : ℝ) - (q : ℝ)| * D ≤ d := by
    apply (mul_le_mul_iff_of_pos_left ht).mp
    calc
      _ = D * (t * |(s : ℝ) - (q : ℝ)|) := by ring
      _ ≤ D * u ^ α := mul_le_mul_of_nonneg_left hTime hD
      _ ≤ _ := hDrift
  change ‖(WithLp.toLp 2 (leg t a b β s - leg t a b β q) : Position)‖ ≤ _
  rw [hSplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have hScaled := (mul_le_mul_of_nonneg_left hChord (abs_nonneg ((s : ℝ) - (q : ℝ)))).trans hMove
  change |(s : ℝ) - (q : ℝ)| * ‖(WithLp.toLp 2 (b - a) : Position)‖ ≤ d at hScaled
  linarith only [hNoise, hScaled]

private theorem torusDistance_deletionTerminalArmAnchor_le (L : SideLength) (x y : Point) :
    torusDistance L (deletionTerminalArmAnchor L x) (deletionTerminalArmAnchor L y) ≤
      openArmLiftedNorm (x - y) := by
  rw [torusDistance, openArmLiftedNorm, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  apply pow_le_pow_left₀ dist_nonneg
  rw [Real.norm_eq_abs]
  exact circleDist_project_le L (x j) (y j)

/-- The actual torus test for full-arm confinement and both physical-time
Euclidean moduli. These bounds are preserved when the arm clock is reversed. -/
def deletionArmPhysicalGood (L : SideLength) (z : Torus L) (t r u : ℝ) :
    Set (LabelledEndpoints ⟨1, L⟩ × ConfigurationPath 1 L) :=
  {p | p.2 ∈ deletionArmConfined L z (10 * r) ∧
    (∀ s q : Time, t * |(s : ℝ) - (q : ℝ)| ≤ u ^ (1 / 4 : ℝ) →
      torusDistance L (p.2 s 0) (p.2 q 0) ≤ u ^ (1 / 16 : ℝ) / 10) ∧
    (∀ s q : Time, t * |(s : ℝ) - (q : ℝ)| ≤ u ^ (7 / 4 : ℝ) →
      torusDistance L (p.2 s 0) (p.2 q 0) ≤ u ^ (4 / 5 : ℝ))}

set_option maxHeartbeats 1000000 in
private theorem measurableSet_normalizedArmOscillation (L : SideLength) (t δ d : ℝ) :
    MeasurableSet {γ : ConfigurationPath 1 L | ∀ s q : Time, t * |(s : ℝ) - (q : ℝ)| ≤ δ →
      torusDistance L (γ s 0) (γ q 0) ≤ d} := by
  let Q := {a : Time × Time // t * |(a.1 : ℝ) - (a.2 : ℝ)| ≤ δ}
  let S (q : Q) : Set (ConfigurationPath 1 L) :=
    {γ | torusDistance L (γ q.val.1 0) (γ q.val.2 0) ≤ d}
  have hS (q : Q) : IsClosed (S q) := by
    have hEval (s : Time) : Continuous (fun γ : ConfigurationPath 1 L ↦ γ s 0) :=
      (continuous_apply (0 : Fin 1) : Continuous (fun X : Fin 1 → Torus L ↦ X 0)).comp (continuous_eval_const s)
    have hCoord (s : Time) (j : Fin 3) : Continuous (fun γ : ConfigurationPath 1 L ↦ γ s 0 j) :=
      (continuous_apply j : Continuous (fun X : Torus L ↦ X j)).comp (hEval s)
    have hD : Continuous (fun γ : ConfigurationPath 1 L ↦ torusDistance L (γ q.val.1 0) (γ q.val.2 0)) := by
      unfold torusDistance
      exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ ↦
        ((hCoord q.val.1 j).dist (hCoord q.val.2 j)).pow 2)
    exact isClosed_le hD continuous_const
  have hEq : {γ : ConfigurationPath 1 L | ∀ s q : Time, t * |(s : ℝ) - (q : ℝ)| ≤ δ →
      torusDistance L (γ s 0) (γ q 0) ≤ d} = ⋂ q : Q, S q := by
    ext γ
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h q ↦ h q.val.1 q.val.2 q.property, fun h s q hsq ↦ h ⟨(s, q), hsq⟩⟩
  rw [hEq]
  exact (isClosed_iInter hS).measurableSet

theorem measurableSet_deletionArmPhysicalGood (L : SideLength) (z : Torus L) (t r u : ℝ) :
    MeasurableSet (deletionArmPhysicalGood L z t r u) :=
  ((measurableSet_deletionArmConfined L z (10 * r)).inter
    ((measurableSet_normalizedArmOscillation L t (u ^ (1 / 4 : ℝ)) (u ^ (1 / 16 : ℝ) / 10)).inter
      (measurableSet_normalizedArmOscillation L t (u ^ (7 / 4 : ℝ)) (u ^ (4 / 5 : ℝ))))).preimage measurable_snd

set_option maxHeartbeats 1000000 in
/-- Each tested Euclidean lift satisfies the exact canonical torus
regularity thresholds, including for the reversed outgoing arm. -/
theorem deletionArmProjectedLift_mem_physicalGood (L : SideLength) {t period r u R : ℝ}
    (a b : Point) (incoming : Bool) (ht : 0 < t) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hChord : openArmLiftedNorm (b - a) ≤ 6 * r) (hCoarse : u ^ (1 / 4 : ℝ) ≤ t)
    (hDrift₁ : 6 * r * u ^ (1 / 4 : ℝ) ≤ t * (u ^ (1 / 16 : ℝ) / 20))
    (hDrift₂ : 6 * r * u ^ (7 / 4 : ℝ) ≤ t * (u ^ (4 / 5 : ℝ) / 2))
    {β : Bridge.Noise} (hβ : β ∈ deletionArmGood t period a b r u R) (p : LabelledEndpoints ⟨1, L⟩) :
    (p, deletionArmProjectedLift L t a b incoming β) ∈ deletionArmPhysicalGood L (deletionTerminalArmAnchor L a) t r u := by
  let φ := deletionArmProjectedLift L t a b incoming β
  have hφ (s : Time) : φ s 0 = deletionTerminalArmAnchor L (leg t a b β (deletionArmAnchorTime incoming s)) :=
    funext (deletionArmProjectedLift_apply L t a b incoming β s 0)
  have hTime (s q : Time) :
      |(deletionArmAnchorTime incoming s : ℝ) - (deletionArmAnchorTime incoming q : ℝ)| = |(s : ℝ) - (q : ℝ)| := by
    cases incoming
    · change |1 - (s : ℝ) - (1 - (q : ℝ))| = _
      rw [show 1 - (s : ℝ) - (1 - (q : ℝ)) = (q : ℝ) - (s : ℝ) by ring, abs_sub_comm]
    · rfl
  refine ⟨fun s ↦ ?_, fun s q hsq ↦ ?_, fun s q hsq ↦ ?_⟩
  · change torusDistance L (deletionTerminalArmAnchor L a) (φ s 0) ≤ _
    rw [torusDistance_comm L, hφ]
    exact (torusDistance_deletionTerminalArmAnchor_le L _ _).trans (hβ.1.1.1 _)
  · change torusDistance L (φ s 0) (φ q 0) ≤ _
    rw [hφ, hφ]
    have h := openArmLiftedNorm_sub_le_of_notMem_mesh ht hu hCoarse a b β
      (by positivity : 0 ≤ (1 / 160 : ℝ) * u ^ (1 / 16 : ℝ)) hChord hDrift₁ hβ.1.1.2
      (q := deletionArmAnchorTime incoming q) (s := deletionArmAnchorTime incoming s) (by rwa [hTime])
    exact (torusDistance_deletionTerminalArmAnchor_le L _ _).trans
      (h.trans_eq (by ring))
  · change torusDistance L (φ s 0) (φ q 0) ≤ _
    rw [hφ, hφ]
    have hFine : u ^ (7 / 4 : ℝ) ≤ t :=
      (Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num : (1 / 4 : ℝ) ≤ 7 / 4)).trans hCoarse
    have h := openArmLiftedNorm_sub_le_of_notMem_mesh ht hu hFine a b β
      (by positivity : 0 ≤ (1 / 16 : ℝ) * u ^ (4 / 5 : ℝ)) hChord hDrift₂ hβ.1.2
      (q := deletionArmAnchorTime incoming q) (s := deletionArmAnchorTime incoming s) (by rwa [hTime])
    exact (torusDistance_deletionTerminalArmAnchor_le L _ _).trans
      (h.trans_eq (by ring))

/-- The terminal frozen-bath control supplies the upper bounds on drift
needed to pass the canonical physical regularity test. -/
theorem DeletionTerminalArmBathControl.projectedLift_mem_physicalGood
    {F J : Type*} [Fintype J] {G : DeletionArmBathGeometry F J} {L : SideLength} {interaction : Interaction}
    {phaseLaw : F → Measure (Time × Time)} {t T period r u C gap frozenBound : ℝ}
    {a : Point} {allowed : Set (Torus L)} {qualityLoss : ℝ≥0∞}
    (h : DeletionTerminalArmBathControl G L interaction phaseLaw t T period r u C gap frozenBound a
      allowed qualityLoss) {x : Torus L} (hDistance : torusDistance L (deletionTerminalArmAnchor L a) x ≤ 4 * r)
    (incoming : Bool) (p : LabelledEndpoints ⟨1, L⟩) {β : Bridge.Noise}
    (hβ : β ∈ deletionArmGood t period a (deletionTerminalArmEnd L a x) r u (confinementRange interaction)) :
    (p, deletionArmProjectedLift L t a (deletionTerminalArmEnd L a x) incoming β) ∈
      deletionArmPhysicalGood L (deletionTerminalArmAnchor L a) t r u := by
  have hChord : openArmLiftedNorm (deletionTerminalArmEnd L a x - a) ≤ 6 * r := by
    change ‖(WithLp.toLp 2 (fun j ↦ deletionTerminalArmEnd L a x j - a j) : Position)‖ ≤ 6 * r
    rw [deletionTerminalArmEnd_sub]
    change ‖torusLocalPosition L (deletionTerminalArmAnchor L a) x‖ ≤ 6 * r
    rw [norm_torusLocalPosition]
    exact hDistance.trans (by linarith [h.width_nonneg])
  exact deletionArmProjectedLift_mem_physicalGood L a _ incoming h.time_pos h.dilute_pos h.dilute_le
    hChord h.coarse h.coarse_drift h.fine_drift hβ p

namespace OpenArmCanonicalInteractionData

variable {L : SideLength} {V E F J : Type*} [DecidableEq V] [Fintype F] [Fintype J]
variable (m : OpenArmCanonicalInteractionData L V E F) (interaction : Interaction)

/-- The physical torus test, actual comparison clocks and frozen lifts
give both terminal comparisons for the canonical endpoint factor. A
small total loss and winding correction also give the half-free bound. -/
theorem armEndpointFactor_terminalComparisons_of_physicalGood
    (anchor : V → Torus L) (incoming : V → Bool) (duration : V → ℝ) (v : V) (x : Torus L)
    (a : Point) (ha : anchor v = deletionTerminalArmAnchor L a)
    (G : DeletionArmBathGeometry F J) (phaseLaw : F → Measure (Time × Time))
    {T period r u C gap frozenBound : ℝ} {allowed : Set (Torus L)} {qualityLoss : ℝ≥0∞}
    (h : DeletionTerminalArmBathControl G L interaction phaseLaw (duration v) T period r u C gap frozenBound
      a allowed qualityLoss) (hx : x ∈ allowed)
    (hDistance : torusDistance L (anchor v) x ≤ 4 * r) (hRoom : 20 * r ≤ L.val / 2)
    (hTest : m.good v = deletionArmPhysicalGood L (anchor v) (duration v) r u)
    (hBath : DeletionCanonicalArmBathMatch m v G (incoming v) phaseLaw)
    (clock : OpenArmPhysicalClock) (hTime : clock.duration = duration v) (hPeriod : 0 < period)
    (hSelf : (m.selfTimes v).overlap = clock.overlap clock period true)
    (hSelfPhase : ∀ᵐ τ ∂(m.selfTimes v).phase, ∃ n, τ ∈ (m.selfTimes v).overlap n) :
    let K := m.armEndpointFactor interaction anchor incoming duration v x
    deletionTerminalArmLiftKernel G L interaction phaseLaw (duration v) T period r u a x ≤ K ∧
    K ≤ freeTorusHeatKernel L (duration v) (anchor v) x ∧
    (∀ fraction : ℝ≥0∞,
      fraction ≤ 1 - (qualityLoss + DeletionArmBathGeometry.bathLoss T C u) →
      ENNReal.ofReal ((1 + deletionTerminalWindingRemainder L (duration v)) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤ fraction →
      bridgeEndpointKernel ⟨1, L⟩ (duration v) (fun _ ↦ 1)
          (canonicalArmEndpoints L (anchor v) (incoming v) x) * (2 : ℝ≥0∞)⁻¹ ≤ K) := by
  intro K
  let b := deletionTerminalArmEnd L a x
  let p := canonicalArmEndpoints L (anchor v) (incoming v) x
  have hGood (β : Bridge.Noise)
      (hβ : β ∈ deletionArmGood (duration v) period a b r u (confinementRange interaction)) :
      (p, deletionArmProjectedLift L (duration v) a b (incoming v) β) ∈ m.good v := by
    rw [hTest, ha]
    exact h.projectedLift_mem_physicalGood (ha ▸ hDistance) (incoming v) p hβ
  have hEqualPhase (n : ℤ) (τ : Time × Time) (hτ : τ ∈ (m.selfTimes v).overlap n) :
      ∃ k : ℕ, 0 < k ∧ duration v * |(τ.1 : ℝ) - (τ.2 : ℝ)| = k * period := by
    rw [hSelf] at hτ
    simpa only [hTime] using clock.selfOverlap_positive_integer hPeriod n hτ
  refine ⟨m.deletionTerminalArmLiftKernel_le_armEndpointFactor interaction anchor incoming duration v x a ha
    h.time_pos G phaseLaw hRoom hBath hEqualPhase hSelfPhase hGood,
    m.armEndpointFactor_le_freeTorusHeatKernel interaction anchor incoming duration v x, ?_⟩
  intro fraction hBudget hWinding
  exact m.armEndpointFactor_halfFree_le_of_terminalBath interaction anchor incoming duration v x a ha G phaseLaw
    h hx hDistance hRoom hBath hEqualPhase hSelfPhase hBudget hWinding hGood

end OpenArmCanonicalInteractionData
end
end BoseEinstein
