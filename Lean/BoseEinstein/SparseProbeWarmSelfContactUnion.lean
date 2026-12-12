import BoseEinstein.SparseProbePhysicalBinPairFloor
import BoseEinstein.SparseProbeWholePeriodSurvival

/-! Physical self-contact is the finite union of the actual direct-arm bin tests. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Set MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking

open private sparseRootArmIndex sparseRootArmCoordinate from BoseEinstein.SparseProbeWholePeriodDirect

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

private def sparseWarmDirectNoise (β : Bridge.Noise × Bridge.Noise) (d : Fin 2) : Bridge.Noise :=
  if d = 0 then β.1 else β.2

private theorem sparseWholePeriodDirectArms_apply [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (y : Fin 2 → Point) (β : Bridge.Noise × Bridge.Noise)
    (d : Fin 2) :
    s.sparseWholePeriodDirectArms root z (y 0) (y 1) β (sparseRootArmIndex s root d) =
      s.sparseWholePeriodDirectArm root z d (y d) (sparseWarmDirectNoise β d) := by
  have h := (sparseRootArmCoordinate s root).apply_symm_apply
    (s.sparseWholePeriodDirectArm root z 0 (y 0) β.1, s.sparseWholePeriodDirectArm root z 1 (y 1) β.2)
  fin_cases d
  · change s.sparseWholePeriodDirectArms root z (y 0) (y 1) β (sparseRootArmIndex s root 0) =
      s.sparseWholePeriodDirectArm root z 0 (y 0) β.1
    exact congrArg Prod.fst h
  · change s.sparseWholePeriodDirectArms root z (y 0) (y 1) β (sparseRootArmIndex s root 1) =
      s.sparseWholePeriodDirectArm root z 1 (y 1) β.2
    exact congrArg Prod.snd h

private abbrev SparseWarmPiece := Fin 2 × Fin (s.lengths.length + 1)

private def sparseWarmPieceSlot [Subsingleton s.Active] (root : s.Active) (p : s.SparseWarmPiece) :
    Bool × Fin b.particles :=
  s.edgeIndex (.inl (sparseRootArmIndex s root p.1, p.2))

private theorem sparseWarmPieceSlot_injective [Subsingleton s.Active] (root : s.Active) :
    Function.Injective (s.sparseWarmPieceSlot root) := by
  intro p q h
  have h' := Sum.inl.inj (s.edgeIndex.injective h)
  have h₁ := congrArg Prod.fst h'
  have h₂ := congrArg Prod.snd h'
  exact Prod.ext ((sparseRootArmIndex s root).injective h₁) h₂

private theorem mem_range_sparseWarmPieceSlot [Subsingleton s.Active] (root : s.Active)
    (q : Bool × Fin b.particles) :
    q ∈ Set.range (s.sparseWarmPieceSlot root) ↔ q ∉ s.Exterior := by
  constructor
  · rintro ⟨p, rfl⟩ h
    let e : s.Exterior := ⟨s.sparseWarmPieceSlot root p, h⟩
    have he : s.edgeIndex (.inr e) = s.edgeIndex (.inl (sparseRootArmIndex s root p.1, p.2)) :=
      s.edgeIndex_exterior e
    cases s.edgeIndex.injective he
  · intro h
    cases ha : s.edgeIndex.symm q with
    | inl p =>
      refine ⟨((sparseRootArmIndex s root).symm p.1, p.2), ?_⟩
      unfold sparseWarmPieceSlot
      rw [Equiv.apply_symm_apply, ← ha, Equiv.apply_symm_apply]
    | inr e =>
      have he : s.edgeIndex (.inr e) = q := by rw [← ha, Equiv.apply_symm_apply]
      rw [s.edgeIndex_exterior] at he
      exact (h (he ▸ e.property)).elim

/-- Hard-sphere failure caused by two modified slots, independently of
the bath. Both slots refer to the actual reconstructed physical paths. -/
def sparseWholePeriodSelfBad (r : ℝ) : Set s.PriorSample :=
  {p | ∃ q w : Bool × Fin b.particles, q.1 = w.1 ∧ q ≠ w ∧
    q ∉ s.Exterior ∧ w ∉ s.Exterior ∧ ∃ t : Time,
      torusDistance b.side ((s.reconstruct p).2 q t 0) ((s.reconstruct p).2 w t 0) ≤ r}

private def sparseWarmDirectBinPosition [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (y : Fin 2 → Point)
    (β : Bridge.Noise × Bridge.Noise) (p : s.SparseWarmPiece) {m : ℕ} (j : Fin m) (q : Time) : Torus b.side :=
  let a := sparseRootArmIndex s root p.1
  let t := sparseProbeBridgeBinTime (s.sparseWholePeriodAnchorBinStart a p.2 j)
    (s.sparseWholePeriodAnchorBinEnd a p.2 j) (s.sparseWholePeriodAnchorBin_le a p.2 j)
    (if a.2 then q else reverseTime q)
  openArmPinnedSamplePath b.side s.armDuration.val
    (localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z a.2), y p.1, sparseWarmDirectNoise β p.1) t 0

private theorem sparseWholePeriodDirectSample_bin_read [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) (x : Torus b.side)
    (y : Fin 2 → Point) (β : Bridge.Noise × Bridge.Noise)
    (p : s.SparseWarmPiece) {m : ℕ} (j : Fin m) (q : Time) :
    (s.reconstruct (s.sparseWholePeriodDirectSample root z ξ (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β))).2
      (s.sparseWarmPieceSlot root p)
      (sparseProbeBridgeBinTime (sparseProbePhaseMeshTime m j.castSucc)
        (sparseProbePhaseMeshTime m j.succ) (sparseProbePhaseMeshTime_le j) q) 0 =
      s.sparseWarmDirectBinPosition root z y β p j q := by
  unfold sparseWarmPieceSlot
  rw [s.sparseWholePeriod_reconstruct_armPiece]
  change s.sparseWholePeriodDirectArms root z (y 0) (y 1) β (sparseRootArmIndex s root p.1)
    (openArmChainPieceTime s.halfTime s.lengths p.2 _) 0 = _
  rw [s.sparseWholePeriodDirectArms_apply root z y β p.1, s.sparseWholePeriod_directArm_piece]
  unfold sparseWarmDirectBinPosition
  rw [s.sparseWholePeriodAnchorBin_read]

/-- The exact self-contact event is exhausted by bins and distinct
equal-phase pieces of the two sampled direct arms. -/
theorem sparseWholePeriodDirectSelfBad_iff_exists_bin [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) (x : Torus b.side)
    (y : Fin 2 → Point) (β : Bridge.Noise × Bridge.Noise) (r : ℝ) {m : ℕ} (hm : 0 < m) :
    s.sparseWholePeriodDirectSample root z ξ (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β) ∈
      s.sparseWholePeriodSelfBad r ↔
    ∃ p p' : s.SparseWarmPiece,
      (s.sparseWarmPieceSlot root p).1 = (s.sparseWarmPieceSlot root p').1 ∧ p ≠ p' ∧
      ∃ j : Fin m, ∃ q : Time, torusDistance b.side
        (s.sparseWarmDirectBinPosition root z y β p j q)
        (s.sparseWarmDirectBinPosition root z y β p' j q) ≤ r := by
  constructor
  · rintro ⟨a, c, hPhase, hDiff, ha, hc, t, hHit⟩
    obtain ⟨p, rfl⟩ := (s.mem_range_sparseWarmPieceSlot root a).mpr ha
    obtain ⟨p', rfl⟩ := (s.mem_range_sparseWarmPieceSlot root c).mpr hc
    obtain ⟨j, q, rfl⟩ := exists_sparseProbePhaseMeshTime_bin hm t
    refine ⟨p, p', hPhase, fun h ↦ hDiff (congrArg _ h), j, q, ?_⟩
    rw [← s.sparseWholePeriodDirectSample_bin_read root z ξ x y β p j q,
      ← s.sparseWholePeriodDirectSample_bin_read root z ξ x y β p' j q]
    exact hHit
  · rintro ⟨p, p', hPhase, hDiff, j, q, hHit⟩
    refine ⟨s.sparseWarmPieceSlot root p, s.sparseWarmPieceSlot root p', hPhase,
      fun h ↦ hDiff (s.sparseWarmPieceSlot_injective root h),
      (s.mem_range_sparseWarmPieceSlot root _).mp ⟨p, rfl⟩,
      (s.mem_range_sparseWarmPieceSlot root _).mp ⟨p', rfl⟩,
      sparseProbeBridgeBinTime (sparseProbePhaseMeshTime m j.castSucc)
        (sparseProbePhaseMeshTime m j.succ) (sparseProbePhaseMeshTime_le j) q, ?_⟩
    rw [s.sparseWholePeriodDirectSample_bin_read root z ξ x y β p j q,
      s.sparseWholePeriodDirectSample_bin_read root z ξ x y β p' j q]
    exact hHit

end
end BoseEinstein.OpenArmWholePeriodStitch
