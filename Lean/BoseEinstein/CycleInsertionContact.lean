import BoseEinstein.ZeroWindingCyclePath
import BoseEinstein.HalfPeriodOrientedEntropy

/-!
# Contact probability for inserting a zero-winding cycle into a canonical bath

For a bath sampled from the canonical loop measure and an independent
uniformly rooted zero-winding `k`-cycle, the probability of violating
pair separation splits into bath-cycle contacts on both branches (bounded
by `UniformRootContact` and the oriented half-period entropy bounds) and
self-contacts between distinct legs of the inserted cycle (bounded by
`pinnedBridgeTorusContact`).
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory InformationTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- Rescaling length by `ℓ > 0` and time by `ℓ^2` leaves `pinnedBridgeBinContact` unchanged. -/
theorem pinnedBridgeBinContact_scale {n : ℕ} {t r ℓ : ℝ} (ht : 0 ≤ t) (hℓ : 0 < ℓ)
    (i j : Fin n) :
    pinnedBridgeBinContact t r i j = pinnedBridgeBinContact (t / ℓ ^ 2) (r / ℓ) i j := by
  have hsqrt : Real.sqrt (2 * (t / ℓ ^ 2)) = Real.sqrt (2 * t) / ℓ := by
    rw [show 2 * (t / ℓ ^ 2) = (2 * t) / ℓ ^ 2 by ring, Real.sqrt_div (by positivity),
      Real.sqrt_sq hℓ.le]
  ext β
  simp only [pinnedBridgeBinContact, mem_ofPred_eq, hsqrt]
  refine exists_congr fun q ↦ forall_congr' fun a ↦ ?_
  rw [div_mul_eq_mul_div, abs_div, abs_of_pos hℓ, div_le_div_iff_of_pos_right hℓ]

/-- The `e`-independent separation event for a canonical bath sample and an
inserted `k`-cycle sample on `finRotate k`. -/
def separatedBathAndCycle (b : Box) (v : Interaction) (t : ℝ) (m k : ℕ) :
    Set (CanonicalLoopSample (b.withParticles m) × LoopPathSample (b.withParticles k)) :=
  let A := b.withParticles m
  let B := b.withParticles k
  {q | (∀ (u : Time) (r : Fin m) (s : Fin k),
      confinementRange v < torusDistance b.side
        (loopBranchPath A t q.1.2.1 q.1.2.2.1 u r)
        (loopBranchPath B t q.2.1 q.2.2.1 u s) ∧
      confinementRange v < torusDistance b.side
        (loopBranchPath A t (q.1.2.1.1, relabelConfiguration A q.1.1 q.1.2.1.2) q.1.2.2.2 u r)
        (loopBranchPath B t (q.2.1.1, relabelConfiguration B (finRotate k) q.2.1.2) q.2.2.2 u s)) ∧
    (∀ (u : Time) (s₁ s₂ : Fin k), s₁ < s₂ →
      confinementRange v < torusDistance b.side
        (loopBranchPath B t q.2.1 q.2.2.1 u s₁)
        (loopBranchPath B t q.2.1 q.2.2.1 u s₂) ∧
      confinementRange v < torusDistance b.side
        (loopBranchPath B t (q.2.1.1, relabelConfiguration B (finRotate k) q.2.1.2) q.2.2.2 u s₁)
        (loopBranchPath B t (q.2.1.1, relabelConfiguration B (finRotate k) q.2.1.2) q.2.2.2 u s₂))}

private theorem loopBranchPath_split_inl (b : Box) (t : ℝ) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (p : LabelledEndpoints b) (r : LoopBranch b)
    (u : Time) (i : Fin m) :
    loopBranchPath b t p r u (e (.inl i)) =
      loopBranchPath (b.withParticles m) t (splitLoopEndpoints b e p).1 (splitLoopBranch b e r).1 u i := by
  let a := fun j : Fin m ↦ e (.inl j)
  have hRest : restrictConfigurationPath b a (loopBranchPath b t p r) =
      loopBranchPath (b.withParticles m) t (splitLoopEndpoints b e p).1 (splitLoopBranch b e r).1 := by
    rw [loopBranchPath, restrict_bridgeTrajectory, loopBranchPath, splitLoopEndpoints_fst, splitLoopBranch_fst]
    have hW := funext (restrict_windingDisplacement b a p r.1)
    rw [hW]
    rfl
  exact congrFun (congrArg (fun ω ↦ ω u) hRest) i

private theorem loopBranchPath_split_inr (b : Box) (t : ℝ) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (p : LabelledEndpoints b) (r : LoopBranch b)
    (u : Time) (j : Fin k) :
    loopBranchPath b t p r u (e (.inr j)) =
      loopBranchPath (b.withParticles k) t (splitLoopEndpoints b e p).2 (splitLoopBranch b e r).2 u j := by
  let a := fun i : Fin k ↦ e (.inr i)
  have hRest : restrictConfigurationPath b a (loopBranchPath b t p r) =
      loopBranchPath (b.withParticles k) t (splitLoopEndpoints b e p).2 (splitLoopBranch b e r).2 := by
    rw [loopBranchPath, restrict_bridgeTrajectory, loopBranchPath, splitLoopEndpoints_snd, splitLoopBranch_snd]
    have hW := funext (restrict_windingDisplacement b a p r.1)
    rw [hW]
    rfl
  exact congrFun (congrArg (fun ω ↦ ω u) hRest) j

/-- Under any partition equivalence `e` conjugating `σ` to `(τ, finRotate k)`,
the merged separation condition matches `separatedBathAndCycle`. -/
theorem mem_separatedBathAndCycle_iff_separatedLoopInsertion (b : Box) (v : Interaction) (t : ℝ)
    {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i)))
    (hc : ∀ j, σ (e (.inr j)) = e (.inr (finRotate k j)))
    (pBath : LoopPathSample (b.withParticles m)) (pCycle : LoopPathSample (b.withParticles k)) :
    ((τ, pBath), pCycle) ∈ separatedBathAndCycle b v t m k ↔
      (splitLoopPathSample b e).symm (pBath, pCycle) ∈
        separatedLoopInsertion b v t σ (bathLabelEmbedding e) := by
  let p := (splitLoopPathSample b e).symm (pBath, pCycle)
  have hsp : splitLoopPathSample b e p = (pBath, pCycle) :=
    (splitLoopPathSample b e).apply_symm_apply (pBath, pCycle)
  have hE1 : (splitLoopEndpoints b e p.1).1 = pBath.1 := congrArg (fun q ↦ q.1.1) hsp
  have hE2 : (splitLoopEndpoints b e p.1).2 = pCycle.1 := congrArg (fun q ↦ q.2.1) hsp
  have hB11 : (splitLoopBranch b e p.2.1).1 = pBath.2.1 := congrArg (fun q ↦ q.1.2.1) hsp
  have hB12 : (splitLoopBranch b e p.2.1).2 = pCycle.2.1 := congrArg (fun q ↦ q.2.2.1) hsp
  have hB21 : (splitLoopBranch b e p.2.2).1 = pBath.2.2 := congrArg (fun q ↦ q.1.2.2) hsp
  have hB22 : (splitLoopBranch b e p.2.2).2 = pCycle.2.2 := congrArg (fun q ↦ q.2.2.2) hsp
  let P : LabelledEndpoints b := (p.1.1, relabelConfiguration b σ p.1.2)
  have hP1 : (splitLoopEndpoints b e P).1 = (pBath.1.1, relabelConfiguration (b.withParticles m) τ pBath.1.2) := by
    rw [splitLoopEndpoints_fst, restrictEndpoints, restrictConfiguration_relabel b _ σ τ hb]
    have h1 := congrArg Prod.fst hE1
    have h2 := congrArg Prod.snd hE1
    rw [splitLoopEndpoints_fst] at h1 h2
    exact Prod.ext h1 (congrArg (relabelConfiguration (b.withParticles m) τ) h2)
  have hP2 : (splitLoopEndpoints b e P).2 =
      (pCycle.1.1, relabelConfiguration (b.withParticles k) (finRotate k) pCycle.1.2) := by
    rw [splitLoopEndpoints_snd, restrictEndpoints, restrictConfiguration_relabel b _ σ (finRotate k) hc]
    have h1 := congrArg Prod.fst hE2
    have h2 := congrArg Prod.snd hE2
    rw [splitLoopEndpoints_snd] at h1 h2
    exact Prod.ext h1 (congrArg (relabelConfiguration (b.withParticles k) (finRotate k)) h2)
  have hL1_inl (u : Time) (r : Fin m) :
      loopBranchPath b t p.1 p.2.1 u (e (.inl r)) =
        loopBranchPath (b.withParticles m) t pBath.1 pBath.2.1 u r := by
    rw [loopBranchPath_split_inl, hE1, hB11]
  have hL1_inr (u : Time) (s : Fin k) :
      loopBranchPath b t p.1 p.2.1 u (e (.inr s)) =
        loopBranchPath (b.withParticles k) t pCycle.1 pCycle.2.1 u s := by
    rw [loopBranchPath_split_inr, hE2, hB12]
  have hL2_inl (u : Time) (r : Fin m) :
      loopBranchPath b t P p.2.2 u (e (.inl r)) =
        loopBranchPath (b.withParticles m) t (pBath.1.1, relabelConfiguration (b.withParticles m) τ pBath.1.2)
          pBath.2.2 u r := by
    rw [loopBranchPath_split_inl, hP1, hB21]
  have hL2_inr (u : Time) (s : Fin k) :
      loopBranchPath b t P p.2.2 u (e (.inr s)) =
        loopBranchPath (b.withParticles k) t
          (pCycle.1.1, relabelConfiguration (b.withParticles k) (finRotate k) pCycle.1.2)
          pCycle.2.2 u s := by
    rw [loopBranchPath_split_inr, hP2, hB22]
  have hNotRange (s : Fin k) : e (.inr s) ∉ range (bathLabelEmbedding e) := by
    rintro ⟨r, hr⟩
    exact Sum.inl_ne_inr (e.injective hr)
  constructor
  · rintro ⟨hBC, hSelf⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨u, rfl⟩
      rw [mem_avoidedContacts]
      intro i j hij hor
      obtain ⟨xi, rfl⟩ := e.surjective i
      obtain ⟨xj, rfl⟩ := e.surjective j
      rcases xi with r | s <;> rcases xj with r' | s'
      · exfalso
        rcases hor with h | h
        · exact h ⟨r, rfl⟩
        · exact h ⟨r', rfl⟩
      · rw [hL1_inl, hL1_inr]; exact (hBC u r s').1
      · rw [hL1_inr, hL1_inl, torusDistance_comm]; exact (hBC u r' s).1
      · have hne : s ≠ s' := fun h ↦ hij (by rw [h])
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · rw [hL1_inr, hL1_inr]; exact (hSelf u s s' hlt).1
        · rw [hL1_inr, hL1_inr, torusDistance_comm]; exact (hSelf u s' s hlt).1
    · rintro _ ⟨u, rfl⟩
      rw [mem_avoidedContacts]
      intro i j hij hor
      obtain ⟨xi, rfl⟩ := e.surjective i
      obtain ⟨xj, rfl⟩ := e.surjective j
      rcases xi with r | s <;> rcases xj with r' | s'
      · exfalso
        rcases hor with h | h
        · exact h ⟨r, rfl⟩
        · exact h ⟨r', rfl⟩
      · rw [hL2_inl, hL2_inr]; exact (hBC u r s').2
      · rw [hL2_inr, hL2_inl, torusDistance_comm]; exact (hBC u r' s).2
      · have hne : s ≠ s' := fun h ↦ hij (by rw [h])
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · rw [hL2_inr, hL2_inr]; exact (hSelf u s s' hlt).2
        · rw [hL2_inr, hL2_inr, torusDistance_comm]; exact (hSelf u s' s hlt).2
  · rintro ⟨h1, h2⟩
    refine ⟨fun u r s ↦ ⟨?_, ?_⟩, fun u s₁ s₂ hlt ↦ ⟨?_, ?_⟩⟩
    · rw [← hL1_inl, ← hL1_inr]
      exact (mem_avoidedContacts _ _ _ _).mp (h1 ⟨u, rfl⟩) _ _
        (fun h ↦ Sum.inl_ne_inr (e.injective h)) (Or.inr (hNotRange s))
    · rw [← hL2_inl, ← hL2_inr]
      exact (mem_avoidedContacts _ _ _ _).mp (h2 ⟨u, rfl⟩) _ _
        (fun h ↦ Sum.inl_ne_inr (e.injective h)) (Or.inr (hNotRange s))
    · rw [← hL1_inr, ← hL1_inr]
      exact (mem_avoidedContacts _ _ _ _).mp (h1 ⟨u, rfl⟩) _ _
        (fun h ↦ hlt.ne (Sum.inr.inj (e.injective h))) (Or.inl (hNotRange s₁))
    · rw [← hL2_inr, ← hL2_inr]
      exact (mem_avoidedContacts _ _ _ _).mp (h2 ⟨u, rfl⟩) _ _
        (fun h ↦ hlt.ne (Sum.inr.inj (e.injective h))) (Or.inl (hNotRange s₁))

theorem measurableSet_separatedBathAndCycle (b : Box) (v : Interaction) (t : ℝ) (m k : ℕ) :
    MeasurableSet (separatedBathAndCycle b v t m k) := by
  let b' := b.withParticles (m + k)
  let e : Fin m ⊕ Fin k ≃ Fin b'.particles := finSumFinEquiv
  let σOf (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin b'.particles) :=
    e.permCongr (Equiv.sumCongr τ (finRotate k))
  let slice (τ : Equiv.Perm (Fin m)) :
      Set (LoopPathSample (b.withParticles m) × LoopPathSample (b.withParticles k)) :=
    (splitLoopPathSample b' e).symm ⁻¹' separatedLoopInsertion b' v t (σOf τ) (bathLabelEmbedding e)
  have hSlice (τ : Equiv.Perm (Fin m)) : MeasurableSet (slice τ) :=
    (splitLoopPathSample b' e).symm.measurable (measurableSet_separatedLoopInsertion b' v t (σOf τ) _)
  let F : CanonicalLoopSample (b.withParticles m) × LoopPathSample (b.withParticles k) →
      Equiv.Perm (Fin m) × (LoopPathSample (b.withParticles m) × LoopPathSample (b.withParticles k)) :=
    fun q ↦ (q.1.1, (q.1.2, q.2))
  have hF : Measurable F := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hEq : separatedBathAndCycle b v t m k =
      F ⁻¹' (⋃ τ : Equiv.Perm (Fin m), ({τ} : Set (Equiv.Perm (Fin m))) ×ˢ slice τ) := by
    ext ⟨⟨τ, pBath⟩, pCycle⟩
    have hb : ∀ i, σOf τ (e (.inl i)) = e (.inl (τ i)) := fun i ↦ by
      simp [σOf, Equiv.permCongr_apply]
    have hc : ∀ j, σOf τ (e (.inr j)) = e (.inr (finRotate k j)) := fun j ↦ by
      simp [σOf, Equiv.permCongr_apply]
    have hiff := mem_separatedBathAndCycle_iff_separatedLoopInsertion b' v t e (σOf τ) τ hb hc pBath pCycle
    simp only [mem_preimage, F, mem_iUnion, mem_prod, mem_singleton_iff, exists_eq_left']
    exact hiff
  rw [hEq]
  exact hF (MeasurableSet.iUnion fun τ ↦ (measurableSet_singleton τ).prod (hSlice τ))

/-- Branch 1 of a bath particle viewed as a `TorusHalfPath`. -/
def bathBranch1HalfPath (b : Box) (t : ℝ) (r : Fin b.particles)
    (p : CanonicalLoopSample b) : TorusHalfPath b.side :=
  (p.2.1.1 r, liftedHalfIncrements b t (branchToBridgeSample b (firstBranch b p)) r)

/-- Branch 2 of a bath particle viewed as a `TorusHalfPath`. -/
def bathBranch2HalfPath (b : Box) (t : ℝ) (r : Fin b.particles)
    (p : CanonicalLoopSample b) : TorusHalfPath b.side :=
  (p.2.1.1 r, liftedHalfIncrements b t (branchToBridgeSample b (secondBranch b p)) r)

private theorem measurable_bathBranch1HalfPath (b : Box) (t : ℝ) (r : Fin b.particles) :
    Measurable (bathBranch1HalfPath b t r) :=
  ((measurable_pi_apply r).comp measurable_snd.fst.fst).prodMk
    ((measurable_pi_apply r).comp ((measurable_liftedHalfIncrements b t).comp
      ((measurable_branchToBridgeSample b).comp (measurable_firstBranch b))))

private theorem measurable_bathBranch2HalfPath (b : Box) (t : ℝ) (r : Fin b.particles) :
    Measurable (bathBranch2HalfPath b t r) :=
  ((measurable_pi_apply r).comp measurable_snd.fst.fst).prodMk
    ((measurable_pi_apply r).comp ((measurable_liftedHalfIncrements b t).comp
      ((measurable_branchToBridgeSample b).comp
        ((measurable_firstBranch b).comp (measurable_swapCanonicalLoopBranches b)))))

private theorem torusIncrementPath_bathBranch1 (b : Box) (t : ℝ) (r : Fin b.particles)
    (p : CanonicalLoopSample b) (u : Time) :
    torusIncrementPath b.side (bathBranch1HalfPath b t r p).1 (bathBranch1HalfPath b t r p).2 u =
      loopBranchPath b t p.2.1 p.2.2.1 u r := by
  funext a
  exact (liftedHalfIncrements_project b t (branchToBridgeSample b (firstBranch b p)) u r a).symm

private theorem torusIncrementPath_bathBranch2 (b : Box) (t : ℝ) (r : Fin b.particles)
    (p : CanonicalLoopSample b) (u : Time) :
    torusIncrementPath b.side (bathBranch2HalfPath b t r p).1 (bathBranch2HalfPath b t r p).2 u =
      loopBranchPath b t (p.2.1.1, relabelConfiguration b p.1 p.2.1.2) p.2.2.2 u r := by
  funext a
  exact (liftedHalfIncrements_project b t (branchToBridgeSample b (secondBranch b p)) u r a).symm

private theorem map_bathBranch1_snd (b : Box) (v : Interaction) (T : Temperature)
    (r : Fin b.particles) :
    (canonicalLoopMeasure b v T).map (Prod.snd ∘ bathBranch1HalfPath b (T.val⁻¹ / 2) r) =
      canonicalHalfIncrementLaw b v T r := by
  unfold canonicalHalfIncrementLaw canonicalHalfMeasure
  have hF : Measurable (fun p : BridgeSample b ↦ liftedHalfIncrements b (T.val⁻¹ / 2) p r) :=
    (measurable_pi_apply r).comp (measurable_liftedHalfIncrements b (T.val⁻¹ / 2))
  rw [Measure.map_map hF ((measurable_branchToBridgeSample b).comp (measurable_firstBranch b))]
  rfl

private theorem map_bathBranch2_snd (b : Box) (v : Interaction) (T : Temperature)
    (r : Fin b.particles) :
    (canonicalLoopMeasure b v T).map (Prod.snd ∘ bathBranch2HalfPath b (T.val⁻¹ / 2) r) =
      canonicalHalfIncrementLaw b v T r :=
  canonicalSecondHalfIncrementLaw_eq b v T r

private theorem klDiv_insertedBranch1_le (b : Box) {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 0 < k)
    (s : Fin k) :
    klDiv (OAI.HardSphere.Bridge.law.map (Prod.snd ∘ insertedBranch1HalfPath b t s))
        (freeHalfIncrementLaw t) ≤ ENNReal.ofReal (3 * Real.log (Real.sqrt 2)) := by
  let M := 2 * k - 1
  have hM : 0 < M := by omega
  have hM1 : M + 1 = 2 * k := by omega
  have hEq : (Prod.snd ∘ insertedBranch1HalfPath b t s) =
      (fun β ↦ reverseHalfIncrement (bridgeStepIncrement t (Fin.cast hM1.symm (cycleEvenIdx s)) β)) := by
    funext β a
    ext u
    have hm : meshTime (cycleEvenIdx s) u = meshTime (Fin.cast hM1.symm (cycleEvenIdx s)) u := by
      apply Subtype.ext; simp [meshTime, hM1]
    have hm0 : meshTime (cycleEvenIdx s) 0 = meshTime (Fin.cast hM1.symm (cycleEvenIdx s)) 0 := by
      apply Subtype.ext; simp [meshTime, hM1]
    have hm1 : meshTime (cycleEvenIdx s) 1 = meshTime (Fin.cast hM1.symm (cycleEvenIdx s)) 1 := by
      apply Subtype.ext; simp [meshTime, hM1]
    have hmr : meshTime (cycleEvenIdx s) (reverseTime u) =
        meshTime (Fin.cast hM1.symm (cycleEvenIdx s)) (reverseTime u) := by
      apply Subtype.ext; simp [meshTime, hM1]
    simp only [Function.comp_apply, insertedBranch1HalfPath, reverseHalfIncrement, reverseIncrements_apply,
      bridgeStepIncrement, ContinuousMap.coe_mk, hM1, hm0, hm1, hmr]
  rw [hEq]
  exact klDiv_reverse_bridgeStepIncrement_le ht hM (Fin.cast hM1.symm (cycleEvenIdx s))

private theorem klDiv_insertedBranch2_le (b : Box) {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 0 < k)
    (s : Fin k) :
    klDiv (OAI.HardSphere.Bridge.law.map (Prod.snd ∘ insertedBranch2HalfPath b t s))
        (freeHalfIncrementLaw t) ≤ ENNReal.ofReal (3 * Real.log (Real.sqrt 2)) := by
  let M := 2 * k - 1
  have hM : 0 < M := by omega
  have hM1 : M + 1 = 2 * k := by omega
  have hEq : (Prod.snd ∘ insertedBranch2HalfPath b t s) =
      bridgeStepIncrement t (Fin.cast hM1.symm (cycleOddIdx s)) := by
    funext β a
    ext u
    have hm : meshTime (cycleOddIdx s) u = meshTime (Fin.cast hM1.symm (cycleOddIdx s)) u := by
      apply Subtype.ext; simp [meshTime, hM1]
    have hm0 : meshTime (cycleOddIdx s) 0 = meshTime (Fin.cast hM1.symm (cycleOddIdx s)) 0 := by
      apply Subtype.ext; simp [meshTime, hM1]
    simp only [Function.comp_apply, insertedBranch2HalfPath, bridgeStepIncrement, ContinuousMap.coe_mk,
      hM1, hm, hm0]
  rw [hEq]
  exact klDiv_bridgeStepIncrement_le ht hM (Fin.cast hM1.symm (cycleOddIdx s))

set_option maxHeartbeats 600000 in
/-- Uniform contact-probability bound for inserting a zero-winding `k`-cycle into
an `m`-particle canonical bath. -/
theorem exists_cycleInsertion_contact_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box) (v : Interaction) (T : Temperature)
      {m k : ℕ} (hk : 0 < k)
      (_hZ : 0 < interactionPartitionFunction (b.withParticles m) v T)
      {K : ℝ} (_hK : 0 ≤ K)
      (_hEnt : ∀ r : Fin m,
        klDiv (canonicalHalfIncrementLaw (b.withParticles m) v T r)
          (freeHalfIncrementLaw (T.val⁻¹ / 2)) ≤ ENNReal.ofReal K),
      let t := T.val⁻¹ / 2
      let A := b.withParticles m
      ((canonicalLoopMeasure A v T).prod (zeroWindingCycleLaw b t hk))
          (separatedBathAndCycle b v t m k)ᶜ ≤
        ENNReal.ofReal ((2 * (m : ℝ) * (k : ℝ)) *
          (C * (confinementRange v ^ 3 * (1 + K + 3 * Real.log (Real.sqrt 2)) +
            2 * t * confinementRange v) / b.volume)) +
        ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
          OAI.HardSphere.Bridge.law (pinnedBridgeTorusContact b.side ((2 * k : ℕ) * t) (confinementRange v) i j) := by
  obtain ⟨C, hC, hContact⟩ := exists_measure_translatedHalfContact_le_of_klDiv_ne_top
  refine ⟨C, hC, ?_⟩
  intro b v T m k hk hZ K hK hEnt
  dsimp only
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  let R := confinementRange v
  have hR : 0 < R := confinementRange_pos v
  let A := b.withParticles m
  let B := b.withParticles k
  let μ := canonicalLoopMeasure A v T
  let ν := OAI.HardSphere.Bridge.law
  let ρ := uniformInsertedRoot b.side
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure A v T hZ
  let P := (μ.prod ν).prod ρ
  let rearr : (CanonicalLoopSample A × OAI.HardSphere.Bridge.Noise) × Torus b.side →
      CanonicalLoopSample A × LoopPathSample B :=
    fun w ↦ (w.1.1, zeroWindingCycleSample b t hk (w.2, w.1.2))
  have hRearrMP : MeasurePreserving rearr P (μ.prod (zeroWindingCycleLaw b t hk)) := by
    have h1 : MeasurePreserving
        (fun w : (CanonicalLoopSample A × OAI.HardSphere.Bridge.Noise) × Torus b.side ↦
          (w.1.1, (w.2, w.1.2)))
        P (μ.prod (ρ.prod ν)) :=
      ((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc μ ν ρ)
    have h2 : MeasurePreserving (Prod.map id (zeroWindingCycleSample b t hk))
        (μ.prod (ρ.prod ν)) (μ.prod (zeroWindingCycleLaw b t hk)) :=
      (MeasurePreserving.id μ).prod ⟨measurable_zeroWindingCycleSample b t hk, rfl⟩
    exact h2.comp h1
  have hMeas : MeasurableSet (separatedBathAndCycle b v t m k)ᶜ :=
    (measurableSet_separatedBathAndCycle b v t m k).compl
  rw [← hRearrMP.measure_preimage hMeas.nullMeasurableSet]
  let E1 (r : Fin m) (s : Fin k) :=
    translatedHalfContact b.side R (bathBranch1HalfPath A t r) (insertedBranch1HalfPath b t s)
  let E2 (r : Fin m) (s : Fin k) :=
    translatedHalfContact b.side R (bathBranch2HalfPath A t r) (insertedBranch2HalfPath b t s)
  let Self (i j : Fin k) : Set ((CanonicalLoopSample A × OAI.HardSphere.Bridge.Noise) × Torus b.side) :=
    (fun w ↦ w.1.2) ⁻¹' pinnedBridgeTorusContact b.side ((2 * k : ℕ) * t) R i j
  let Null : Set ((CanonicalLoopSample A × OAI.HardSphere.Bridge.Noise) × Torus b.side) :=
    {w | ¬ ∀ a : Fin 3, w.1.2 a 0 = 0 ∧ w.1.2 a 1 = 0}
  have hSub : rearr ⁻¹' (separatedBathAndCycle b v t m k)ᶜ ⊆
      Null ∪ ((⋃ r : Fin m, ⋃ s : Fin k, E1 r s) ∪
        ((⋃ r : Fin m, ⋃ s : Fin k, E2 r s) ∪
          (⋃ i : Fin k, ⋃ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), Self i j))) := by
    intro w hw
    by_cases hEnd : ∀ a : Fin 3, w.1.2 a 0 = 0 ∧ w.1.2 a 1 = 0
    · right
      change rearr w ∉ separatedBathAndCycle b v t m k at hw
      unfold separatedBathAndCycle at hw
      change ¬ (_ ∧ _) at hw
      simp only [not_and_or, not_forall, not_lt] at hw
      rcases hw with ⟨u, r, s, hpair⟩ | ⟨u, s₁, s₂, hlt, hself⟩
      · rcases hpair with h1 | h2
        · left
          refine mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨s, ?_⟩⟩
          refine ⟨u, ?_⟩
          have hb := torusIncrementPath_bathBranch1 A t r w.1.1 u
          change torusIncrementPath b.side _ _ u = _ at hb
          rw [torusIncrementPath_insertedBranch1, hb, torusDistance_comm]
          have hPath := zeroWindingCycleSample_branch1_path b ht.le hk (w.2, w.1.2) u s
          rwa [← hPath]
        · right; left
          refine mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨s, ?_⟩⟩
          refine ⟨u, ?_⟩
          have hb := torusIncrementPath_bathBranch2 A t r w.1.1 u
          change torusIncrementPath b.side _ _ u = _ at hb
          rw [torusIncrementPath_insertedBranch2, hb, torusDistance_comm]
          have hPath := zeroWindingCycleSample_branch2_path b ht.le hk (w.2, w.1.2) hEnd u s
          rwa [← hPath]
      · right; right
        refine mem_iUnion.mpr ⟨s₁, mem_iUnion₂.mpr ⟨s₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩⟩
        change w.1.2 ∈ pinnedBridgeTorusContact b.side ((2 * k : ℕ) * t) R s₁ s₂
        apply selfContact_mem_pinnedBridgeTorusContact b t R w.2 w.1.2 s₁ s₂ u
        rcases hself with h1 | h2
        · left
          rw [← zeroWindingCycleSample_branch1_path b ht.le hk (w.2, w.1.2) u s₁,
            ← zeroWindingCycleSample_branch1_path b ht.le hk (w.2, w.1.2) u s₂]
          exact h1
        · right
          rw [← zeroWindingCycleSample_branch2_path b ht.le hk (w.2, w.1.2) hEnd u s₁,
            ← zeroWindingCycleSample_branch2_path b ht.le hk (w.2, w.1.2) hEnd u s₂]
          exact h2
    · exact Or.inl hEnd
  have hNull : P Null = 0 := by
    have hAeBridge : ∀ᵐ β : OAI.HardSphere.Bridge.Noise ∂ν, ∀ a : Fin 3, β a 0 = 0 ∧ β a 1 = 0 :=
      ae_all_iff.mpr fun a ↦ (measurePreserving_eval (fun _ : Fin 3 ↦ bridgeLaw) a).quasiMeasurePreserving.ae
        bridge_endpoints
    have hAeP : ∀ᵐ w ∂P, ∀ a : Fin 3, w.1.2 a 0 = 0 ∧ w.1.2 a 1 = 0 :=
      measurePreserving_fst.quasiMeasurePreserving.ae
        (measurePreserving_snd.quasiMeasurePreserving.ae hAeBridge)
    exact ae_iff.mp hAeP
  let pairBound := C * (R ^ 3 * (1 + K + 3 * Real.log (Real.sqrt 2)) + 2 * t * R) / b.volume
  have hLog2 : 0 ≤ 3 * Real.log (Real.sqrt 2) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by
      rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num))
  have hPairNonneg : 0 ≤ pairBound := by
    dsimp only [pairBound]
    have hV := b.volume_pos
    positivity
  have hE1 (r : Fin m) (s : Fin k) : P (E1 r s) ≤ ENNReal.ofReal pairBound := by
    have hKL1 : klDiv (μ.map (Prod.snd ∘ bathBranch1HalfPath A t r)) (freeHalfIncrementLaw t) ≤
        ENNReal.ofReal K := by
      rw [map_bathBranch1_snd]; exact hEnt r
    have hKL2 := klDiv_insertedBranch1_le b ht hk s
    have h1Ne : klDiv (μ.map (Prod.snd ∘ bathBranch1HalfPath A t r)) (freeHalfIncrementLaw t) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL1
    have h2Ne : klDiv (ν.map (Prod.snd ∘ insertedBranch1HalfPath b t s)) (freeHalfIncrementLaw t) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL2
    refine (hContact ht hR b.side μ ν (measurable_bathBranch1HalfPath A t r)
      (measurable_insertedBranch1HalfPath b t s) h1Ne h2Ne).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1R : (klDiv (μ.map (Prod.snd ∘ bathBranch1HalfPath A t r)) (freeHalfIncrementLaw t)).toReal ≤ K :=
      (ENNReal.toReal_le_toReal h1Ne ENNReal.ofReal_ne_top).mpr hKL1 |>.trans_eq (ENNReal.toReal_ofReal hK)
    have h2R : (klDiv (ν.map (Prod.snd ∘ insertedBranch1HalfPath b t s)) (freeHalfIncrementLaw t)).toReal ≤
        3 * Real.log (Real.sqrt 2) :=
      (ENNReal.toReal_le_toReal h2Ne ENNReal.ofReal_ne_top).mpr hKL2 |>.trans_eq (ENNReal.toReal_ofReal hLog2)
    change C * (R ^ 3 * (1 + _ + _) + 2 * t * R) / b.volume ≤ pairBound
    dsimp only [pairBound]
    apply div_le_div_of_nonneg_right _ b.volume_pos.le
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR.le 3)
    linarith only [h1R, h2R]
  have hE2 (r : Fin m) (s : Fin k) : P (E2 r s) ≤ ENNReal.ofReal pairBound := by
    have hKL1 : klDiv (μ.map (Prod.snd ∘ bathBranch2HalfPath A t r)) (freeHalfIncrementLaw t) ≤
        ENNReal.ofReal K := by
      rw [map_bathBranch2_snd]; exact hEnt r
    have hKL2 := klDiv_insertedBranch2_le b ht hk s
    have h1Ne : klDiv (μ.map (Prod.snd ∘ bathBranch2HalfPath A t r)) (freeHalfIncrementLaw t) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL1
    have h2Ne : klDiv (ν.map (Prod.snd ∘ insertedBranch2HalfPath b t s)) (freeHalfIncrementLaw t) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL2
    refine (hContact ht hR b.side μ ν (measurable_bathBranch2HalfPath A t r)
      (measurable_insertedBranch2HalfPath b t s) h1Ne h2Ne).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1R : (klDiv (μ.map (Prod.snd ∘ bathBranch2HalfPath A t r)) (freeHalfIncrementLaw t)).toReal ≤ K :=
      (ENNReal.toReal_le_toReal h1Ne ENNReal.ofReal_ne_top).mpr hKL1 |>.trans_eq (ENNReal.toReal_ofReal hK)
    have h2R : (klDiv (ν.map (Prod.snd ∘ insertedBranch2HalfPath b t s)) (freeHalfIncrementLaw t)).toReal ≤
        3 * Real.log (Real.sqrt 2) :=
      (ENNReal.toReal_le_toReal h2Ne ENNReal.ofReal_ne_top).mpr hKL2 |>.trans_eq (ENNReal.toReal_ofReal hLog2)
    change C * (R ^ 3 * (1 + _ + _) + 2 * t * R) / b.volume ≤ pairBound
    dsimp only [pairBound]
    apply div_le_div_of_nonneg_right _ b.volume_pos.le
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR.le 3)
    linarith only [h1R, h2R]
  have hSelfM (i j : Fin k) :
      P (Self i j) ≤ ν (pinnedBridgeTorusContact b.side ((2 * k : ℕ) * t) R i j) := by
    have hMP : MeasurePreserving (fun w : (CanonicalLoopSample A × OAI.HardSphere.Bridge.Noise) × Torus b.side ↦
        w.1.2) P ν := measurePreserving_snd.comp measurePreserving_fst
    rw [← hMP.map_eq]
    exact Measure.le_map_apply hMP.measurable.aemeasurable _
  have hUnion1 : P (⋃ r : Fin m, ⋃ s : Fin k, E1 r s) ≤
      ((m : ℝ≥0∞) * (k : ℝ≥0∞)) * ENNReal.ofReal pairBound := by
    calc
      P (⋃ r : Fin m, ⋃ s : Fin k, E1 r s)
        ≤ ∑ r : Fin m, P (⋃ s : Fin k, E1 r s) := measure_iUnion_fintype_le P _
      _ ≤ ∑ r : Fin m, ∑ s : Fin k, P (E1 r s) := Finset.sum_le_sum fun r _ ↦ measure_iUnion_fintype_le P _
      _ ≤ ∑ _r : Fin m, ∑ _s : Fin k, ENNReal.ofReal pairBound :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ hE1 r s
      _ = ((m : ℝ≥0∞) * (k : ℝ≥0∞)) * ENNReal.ofReal pairBound := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hUnion2 : P (⋃ r : Fin m, ⋃ s : Fin k, E2 r s) ≤
      ((m : ℝ≥0∞) * (k : ℝ≥0∞)) * ENNReal.ofReal pairBound := by
    calc
      P (⋃ r : Fin m, ⋃ s : Fin k, E2 r s)
        ≤ ∑ r : Fin m, P (⋃ s : Fin k, E2 r s) := measure_iUnion_fintype_le P _
      _ ≤ ∑ r : Fin m, ∑ s : Fin k, P (E2 r s) := Finset.sum_le_sum fun r _ ↦ measure_iUnion_fintype_le P _
      _ ≤ ∑ _r : Fin m, ∑ _s : Fin k, ENNReal.ofReal pairBound :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ hE2 r s
      _ = ((m : ℝ≥0∞) * (k : ℝ≥0∞)) * ENNReal.ofReal pairBound := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hUnionSelf :
      P (⋃ i : Fin k, ⋃ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), Self i j) ≤
        ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
          ν (pinnedBridgeTorusContact b.side ((2 * k : ℕ) * t) R i j) := by
    calc
      _ ≤ ∑ i : Fin k, P (⋃ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), Self i j) :=
          measure_iUnion_fintype_le P _
      _ ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), P (Self i j) :=
          Finset.sum_le_sum fun i _ ↦ measure_biUnion_finset_le _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hSelfM i j
  have hSumBath : ((m : ℝ≥0∞) * (k : ℝ≥0∞)) * ENNReal.ofReal pairBound +
      ((m : ℝ≥0∞) * (k : ℝ≥0∞)) * ENNReal.ofReal pairBound =
      ENNReal.ofReal ((2 * (m : ℝ) * (k : ℝ)) * pairBound) := by
    rw [← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) from by norm_num,
      ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_natCast k,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg m), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  calc
    P (rearr ⁻¹' (separatedBathAndCycle b v t m k)ᶜ)
      ≤ P Null + (P (⋃ r : Fin m, ⋃ s : Fin k, E1 r s) +
          (P (⋃ r : Fin m, ⋃ s : Fin k, E2 r s) +
            P (⋃ i : Fin k, ⋃ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), Self i j))) :=
        (measure_mono hSub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_union_le _ _)))))
    _ ≤ 0 + (((m : ℝ≥0∞) * (k : ℝ≥0∞)) * ENNReal.ofReal pairBound +
          (((m : ℝ≥0∞) * (k : ℝ≥0∞)) * ENNReal.ofReal pairBound +
            ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
              ν (pinnedBridgeTorusContact b.side ((2 * k : ℕ) * t) R i j))) := by
        rw [hNull]
        exact add_le_add le_rfl (add_le_add hUnion1 (add_le_add hUnion2 hUnionSelf))
    _ = _ := by
        rw [zero_add, ← add_assoc, hSumBath]

end
end BoseEinstein
