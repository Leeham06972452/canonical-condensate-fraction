import BoseEinstein.DeletionTransportArmWindingComparison
import BoseEinstein.DeletionTransportTerminalArmBath
import BoseEinstein.OpenArmCanonicalClosedEndpoint
import BoseEinstein.OpenArmPhysicalClocks
import BoseEinstein.DeletionTransportMutualArmDeficit

/-! # Physical bath and self factors on an anchor-oriented arm lift -/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

variable {L : SideLength} {V E F J : Type*} [DecidableEq V]

/-- Read the arm coordinate of a comparison in the anchor-oriented clock. -/
def deletionArmBathClock (incoming : Bool) (τ : Time × Time) : Time × Time :=
  (deletionArmAnchorTime incoming τ.1, τ.2)

theorem measurable_deletionArmBathClock (incoming : Bool) : Measurable (deletionArmBathClock incoming) :=
  (((continuous_deletionArmAnchorTime incoming).measurable).comp measurable_fst).prodMk measurable_snd

/-- The lifted bath is the same bath used by the canonical factor. Its
frozen positions project to the canonical paths, and its hard slices
and soft comparison measure use the corresponding arm clock. -/
structure DeletionCanonicalArmBathMatch (m : OpenArmCanonicalInteractionData L V E F)
    (v : V) (G : DeletionArmBathGeometry F J) (incoming : Bool)
    (phaseLaw : F → Measure (Time × Time)) : Prop where
  frozen : ∀ i s, m.frozen i s 0 = deletionTerminalArmAnchor L (G.lift i s)
  overlap : ∀ i s q, G.overlap i s q ↔ ∃ n, deletionArmBathClock incoming (s, q) ∈ (m.bathTimes v i).overlap n
  phase : ∀ i, phaseLaw i = ((m.bathTimes v i).phase).map (deletionArmBathClock incoming)

namespace DeletionCanonicalArmBathMatch

variable {m : OpenArmCanonicalInteractionData L V E F} {v : V} {G : DeletionArmBathGeometry F J}
  {incoming : Bool} {phaseLaw : F → Measure (Time × Time)}
  (h : DeletionCanonicalArmBathMatch m v G incoming phaseLaw)

include h

private theorem contact_iff (t : ℝ) (a b : Point) (β : Bridge.Noise) (i : F) (radius : ℝ) :
    (deletionArmProjectedLift L t a b incoming β, m.frozen i) ∈
        openArmCanonicalContact L (m.bathTimes v i).overlap radius ↔
      ∃ s q, G.overlap i s q ∧ torusDistance L (deletionTerminalArmAnchor L (leg t a b β s))
        (deletionTerminalArmAnchor L (G.lift i q)) ≤ radius := by
  have hEval (s : Time) : deletionArmProjectedLift L t a b incoming β s 0 =
      deletionTerminalArmAnchor L (leg t a b β (deletionArmAnchorTime incoming s)) :=
    funext (deletionArmProjectedLift_apply L t a b incoming β s 0)
  constructor
  · rintro ⟨n, ⟨s, q⟩, hτ, hd⟩
    refine ⟨deletionArmAnchorTime incoming s, q, (h.overlap i _ _).mpr ⟨n, ?_⟩, ?_⟩
    · simpa only [deletionArmBathClock, deletionArmAnchorTime_apply_apply] using hτ
    · change torusDistance L (deletionArmProjectedLift L t a b incoming β s 0) (m.frozen i q 0) ≤ radius at hd
      rwa [hEval s, h.frozen i q] at hd
  · rintro ⟨s, q, hs, hd⟩
    obtain ⟨n, hτ⟩ := (h.overlap i s q).mp hs
    refine ⟨n, (deletionArmAnchorTime incoming s, q), hτ, ?_⟩
    change torusDistance L (deletionArmProjectedLift L t a b incoming β (deletionArmAnchorTime incoming s) 0)
      (m.frozen i q 0) ≤ radius
    simpa only [hEval, h.frozen, deletionArmAnchorTime_apply_apply] using hd

set_option maxHeartbeats 1000000 in
private theorem softAction_eq (w : BoundedRepulsion) (t : ℝ) (a b : Point) (β : Bridge.Noise) (i : F) :
    openArmCanonicalSoftAction L w (m.bathTimes v i).phase
        (deletionArmProjectedLift L t a b incoming β, m.frozen i) =
      ∫ τ, w.periodize L (deletionTerminalArmAnchor L (leg t a b β τ.1) -
        deletionTerminalArmAnchor L (G.lift i τ.2)) ∂phaseLaw i := by
  let φ := deletionArmProjectedLift L t a b incoming β
  let E (τ : Time × Time) := w.periodize L (φ τ.1 0 - m.frozen i τ.2 0)
  have hf : Measurable (fun τ : Time × Time ↦ φ τ.1 0) :=
    (measurable_pi_apply (0 : Fin 1)).comp (φ.continuous.measurable.comp measurable_fst)
  have hg : Measurable (fun τ : Time × Time ↦ m.frozen i τ.2 0) :=
    (measurable_pi_apply (0 : Fin 1)).comp ((m.frozen i).continuous.measurable.comp measurable_snd)
  have hE : Measurable E := (w.measurable_periodize L).comp (hf.sub hg)
  have hRev : (deletionArmBathClock incoming) ∘ (deletionArmBathClock incoming) = id := by
    funext τ
    simp [deletionArmBathClock]
  have hMeasure : (phaseLaw i).map (deletionArmBathClock incoming) = (m.bathTimes v i).phase := by
    rw [h.phase i, Measure.map_map (measurable_deletionArmBathClock incoming)
      (measurable_deletionArmBathClock incoming), hRev, Measure.map_id]
  change (∫ τ, E τ ∂(m.bathTimes v i).phase) = _
  rw [← hMeasure, integral_map (measurable_deletionArmBathClock incoming).aemeasurable hE.aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun τ ↦ ?_
  change w.periodize L (φ (deletionArmAnchorTime incoming τ.1) 0 - m.frozen i τ.2 0) = _
  have hφ : φ (deletionArmAnchorTime incoming τ.1) 0 = deletionTerminalArmAnchor L (leg t a b β τ.1) := by
    funext j
    simp only [φ, deletionArmProjectedLift_apply, deletionArmAnchorTime_apply_apply, deletionTerminalArmAnchor]
  rw [hφ, h.frozen]

set_option maxHeartbeats 1200000 in
/-- On the good lift, the physical frozen-bath factors agree exactly. -/
theorem torusWeight_eq_canonicalBath [Fintype F] (interaction : Interaction) (T u t : ℝ) (a b : Point)
    (good : Set Bridge.Noise) (β : Bridge.Noise) (hβ : β ∈ good)
    (p : LabelledEndpoints ⟨1, L⟩) (hGood : (p, deletionArmProjectedLift L t a b incoming β) ∈ m.good v) :
    (G.mesh T u).torusWeight L interaction phaseLaw (fun ω s ↦ leg t a b ω s) G.lift good β =
      openArmCanonicalBathWeight L interaction (fun i ↦ (m.bathTimes v i).overlap)
        (fun i ↦ (m.bathTimes v i).phase) m.frozen (m.good v) (p, deletionArmProjectedLift L t a b incoming β) := by
  rw [openArmCanonicalBathWeight, indicator_of_mem hGood]
  cases interaction with
  | bounded w =>
    simp only [OpenArmBathMesh.torusWeight, openArmBathSoftWeight, indicator_of_mem hβ,
      openArmCanonicalPairWeight, h.softAction_eq w t a b β]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum,
      Finset.sum_neg_distrib]
    rfl
  | hardSphere radius =>
    let C := (G.mesh T u).torusContacts L (fun ω s ↦ leg t a b ω s) G.lift radius.val
    let P (i : F) := openArmCanonicalContact L (m.bathTimes v i).overlap radius.val
    let φ := deletionArmProjectedLift L t a b incoming β
    have hC : β ∈ C ↔ ∃ i, (φ, m.frozen i) ∈ P i := by
      constructor
      · rintro ⟨i, s, q, hτ, hd⟩
        exact ⟨i, (h.contact_iff t a b β i radius.val).mpr ⟨s, q, hτ, hd⟩⟩
      · rintro ⟨i, hi⟩
        obtain ⟨s, q, hs, hd⟩ := (h.contact_iff t a b β i radius.val).mp hi
        exact ⟨i, s, q, hs, hd⟩
    change (good \ C).indicator (fun _ ↦ (1 : ℝ≥0∞)) β =
      ∏ i : F, ENNReal.ofReal ((P i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (φ, m.frozen i))
    by_cases hc : β ∈ C
    · obtain ⟨i, hi⟩ := hC.mp hc
      have hi' : (φ, m.frozen i) ∉ (P i)ᶜ := fun h' ↦ h' hi
      rw [indicator_of_notMem (show β ∉ good \ C from fun hh ↦ hh.2 hc),
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [indicator_of_notMem hi', ENNReal.ofReal_zero])]
    · rw [indicator_of_mem (show β ∈ good \ C from ⟨hβ, hc⟩)]
      symm
      apply Finset.prod_eq_one
      intro i _
      rw [indicator_of_mem (show (φ, m.frozen i) ∈ (P i)ᶜ from fun hi ↦ hc (hC.mpr ⟨i, hi⟩)),
        ENNReal.ofReal_one]

end DeletionCanonicalArmBathMatch

private theorem abs_deletionArmAnchorTime_sub (incoming : Bool) (s q : Time) :
    |(deletionArmAnchorTime incoming s : ℝ) - (deletionArmAnchorTime incoming q : ℝ)| = |(s : ℝ) - (q : ℝ)| := by
  cases incoming
  · change |1 - (s : ℝ) - (1 - (q : ℝ))| = |(s : ℝ) - (q : ℝ)|
    rw [show 1 - (s : ℝ) - (1 - (q : ℝ)) = (q : ℝ) - (s : ℝ) by ring, abs_sub_comm]
  · rfl

private theorem dist_lift_le_torusDistance (L : SideLength) (x y : Point)
    (hRoom : ∀ j, |x j - y j| ≤ L.val / 2) :
    dist x y ≤ torusDistance L (deletionTerminalArmAnchor L x) (deletionTerminalArmAnchor L y) := by
  apply (dist_pi_le_iff (by unfold torusDistance; positivity)).mpr
  intro j
  have h := coordinateDist_le_torusDistance L (deletionTerminalArmAnchor L x) (deletionTerminalArmAnchor L y) j
  change dist (x j : AddCircle L.val) (y j : AddCircle L.val) ≤ _ at h
  rw [dist_eq_norm, ← AddCircle.coe_sub, (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr
    (by simpa only [abs_of_pos L.property] using hRoom j)] at h
  rwa [Real.dist_eq]

/-- The actual self factor is one on an admissible retained lift in a
local chart. Distinct physical equal-phase times differ by a positive
integer number of periods after choosing their order. -/
theorem deletionArmProjectedLift_selfWeight_eq_one (L : SideLength) (interaction : Interaction)
    (times : OpenArmComparisonTimes) (incoming : Bool) {t period r u : ℝ} (a b : Point)
    (hRoom : 20 * r ≤ L.val / 2)
    (hEqualPhase : ∀ n τ, τ ∈ times.overlap n →
      ∃ k : ℕ, 0 < k ∧ t * |(τ.1 : ℝ) - (τ.2 : ℝ)| = k * period)
    (hPhase : ∀ᵐ τ ∂times.phase, ∃ n, τ ∈ times.overlap n)
    {β : Bridge.Noise} (hβ : β ∈ deletionArmGood t period a b r u (confinementRange interaction)) :
    let φ := deletionArmProjectedLift L t a b incoming β
    openArmCanonicalPairWeight L interaction times.overlap times.phase (φ, φ) = 1 := by
  intro φ
  have hAvoid : (φ, φ) ∉ openArmCanonicalContact L times.overlap (confinementRange interaction) := by
    rintro ⟨n, ⟨s, q⟩, hτ, hd⟩
    let s' := deletionArmAnchorTime incoming s
    let q' := deletionArmAnchorTime incoming q
    obtain ⟨k, hk, hTime⟩ := hEqualPhase n (s, q) hτ
    have hTime' : t * |(s' : ℝ) - (q' : ℝ)| = k * period := by
      rw [abs_deletionArmAnchorTime_sub, hTime]
    have hCoord (v : Time) (j : Fin 3) : |leg t a b β v j - a j| ≤ 10 * r :=
      (abs_position_apply_le_norm (WithLp.toLp 2 (leg t a b β v - a)) j).trans (hβ.1.1.1 v)
    have hHalf (j : Fin 3) : |leg t a b β s' j - leg t a b β q' j| ≤ L.val / 2 := by
      rw [show leg t a b β s' j - leg t a b β q' j =
        (leg t a b β s' j - a j) - (leg t a b β q' j - a j) by ring]
      have hSum := (add_le_add (hCoord s' j) (hCoord q' j)).trans (show 10 * r + 10 * r ≤ L.val / 2 by linarith)
      exact (abs_sub _ _).trans hSum
    have hs : φ s 0 = deletionTerminalArmAnchor L (leg t a b β s') :=
      funext (deletionArmProjectedLift_apply L t a b incoming β s 0)
    have hq : φ q 0 = deletionTerminalArmAnchor L (leg t a b β q') :=
      funext (deletionArmProjectedLift_apply L t a b incoming β q 0)
    change torusDistance L (φ s 0) (φ q 0) ≤ _ at hd
    rw [hs, hq] at hd
    have hLift := (dist_lift_le_torusDistance L _ _ hHalf).trans hd
    apply hβ.2
    rcases le_total (s' : ℝ) (q' : ℝ) with hsq | hqs
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsq)] at hTime'
      rw [dist_comm] at hLift
      exact ⟨s', q', ⟨k, hk, hTime'⟩, hLift⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hqs)] at hTime'
      exact ⟨q', s', ⟨k, hk, hTime'⟩, hLift⟩
  have h := openArmCanonicalPairDeficit_eq_zero_of_notMem_contact L interaction times hPhase (φ, φ) hAvoid
  exact (sub_eq_zero.mp h).symm

/-- The actual self-clock construction supplies the positive-integer
separation used in the lifted self-contact test. -/
theorem OpenArmPhysicalClock.selfOverlap_positive_integer (c : OpenArmPhysicalClock)
    {period : ℝ} (hPeriod : 0 < period) (n : ℤ) {τ : Time × Time}
    (hτ : τ ∈ c.overlap c period true n) :
    ∃ k : ℕ, 0 < k ∧ c.duration * |(τ.1 : ℝ) - (τ.2 : ℝ)| = k * period := by
  obtain ⟨hTime, hne⟩ := (c.mem_overlap_self hPeriod n τ).mp hτ
  have hn : n ≠ 0 := by
    intro hzero
    have hz : c.duration * ((τ.1 : ℝ) - (τ.2 : ℝ)) = 0 := by simpa [hzero] using hTime
    exact hne (Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left c.duration_pos.ne')))
  refine ⟨n.natAbs, Int.natAbs_pos.mpr hn, ?_⟩
  have hCast : (n.natAbs : ℝ) = |(n : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using congrArg (fun j : ℤ ↦ (j : ℝ)) (Int.natCast_natAbs n)
  have h := congrArg abs hTime
  rw [abs_mul, abs_mul, abs_of_pos c.duration_pos, abs_of_pos hPeriod, ← hCast] at h
  exact h

end
end BoseEinstein
