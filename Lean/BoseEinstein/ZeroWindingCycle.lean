import BoseEinstein.ZeroWindingCycleUnfold
import BoseEinstein.PinnedBridgeProduct

/-!
# Domination of the zero-winding cycle law by the free loop measure

The part of the free cycle measure with closing winding offset zero is the
uniformly rooted Euclidean bridge law multiplied by its return density and
the torus volume.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal NNReal BigOperators

noncomputable section

private def pairedIndices {k M : ℕ} (h : M + 1 = 2 * k) :
    Fin k ⊕ Fin k ≃ Fin (M + 1) := by
  let e : Fin k ⊕ Fin k → Fin (M + 1) :=
    Sum.elim (fun i ↦ ⟨2 * i.val, by omega⟩) (fun i ↦ ⟨2 * i.val + 1, by omega⟩)
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · rintro (i | i) (j | j) hij
    · have hv : 2 * i.val = 2 * j.val := congrArg Fin.val hij
      exact congrArg Sum.inl (Fin.ext (by omega))
    · have hv : 2 * i.val = 2 * j.val + 1 := congrArg Fin.val hij
      omega
    · have hv : 2 * i.val + 1 = 2 * j.val := congrArg Fin.val hij
      omega
    · have hv : 2 * i.val + 1 = 2 * j.val + 1 := congrArg Fin.val hij
      exact congrArg Sum.inr (Fin.ext (by omega))
  · intro m
    by_cases hm : m.val % 2 = 0
    · exact ⟨.inl ⟨m.val / 2, by omega⟩, Fin.ext (by change 2 * (m.val / 2) = m.val; omega)⟩
    · exact ⟨.inr ⟨m.val / 2, by omega⟩, Fin.ext (by change 2 * (m.val / 2) + 1 = m.val; omega)⟩

private theorem freeLoopSampleWeight_chainToLoopSample (b : Box) (t : ℝ)
    {k : ℕ} (hk : 0 < k) (ω : ChainOmega b.side (2 * k - 1)) :
    freeLoopSampleWeight (b.withParticles k) t (finRotate k) (chainToLoopSample b hk ω) =
      threeHeatChainWeight t (2 * k - 1) ω.2.1 := by
  let M := 2 * k - 1
  have hM : M + 1 = 2 * k := by dsimp only [M]; omega
  let e := pairedIndices hM
  let F (m : Fin (M + 1)) := ∏ a : Fin 3, gaussianPDF 0 (2 * t).toNNReal (chainStepValue ω.2.1 m a)
  have hNeg (x : ℝ) : gaussianPDF 0 (2 * t).toNNReal (-x) = gaussianPDF 0 (2 * t).toNNReal x := by
    simp [gaussianPDF, gaussianPDFReal]
  calc
    _ = ∏ q : Fin k ⊕ Fin k, F (e q) := by
      unfold freeLoopSampleWeight freeLoopBranchWeight displacementPDF
      rw [Fintype.prod_prod_type, Fintype.prod_prod_type, Fintype.prod_sum_type]
      simp_rw [windingDisplacement_chainToLoopSample_first b hk ω,
        windingDisplacement_chainToLoopSample_second b hk ω, hNeg]
      rfl
    _ = ∏ m : Fin (M + 1), F m := e.prod_comp F
    _ = _ := by
      rw [Fin.prod_univ_castSucc]
      unfold F threeHeatChainWeight
      congr 1
      · apply Finset.prod_congr rfl
        intro r _
        apply Finset.prod_congr rfl
        intro a _
        have hr : r.castSucc.val < 2 * k - 1 := r.isLt
        rw [chainStepValue, dite_eq_left hr]
        have he : (⟨r.castSucc.val, hr⟩ : Fin (2 * k - 1)) = r := Fin.ext (by simp)
        rw [he]
      · apply Finset.prod_congr rfl
        intro a _
        have hlast : ¬(Fin.last M).val < 2 * k - 1 := Nat.lt_irrefl M
        rw [chainStepValue, dite_eq_right hlast]

private theorem bridgeAllStepDisp_cast (t : ℝ) (w : C(Time, ℝ)) {m n : ℕ}
    (h : m = n) (j : Fin m) : bridgeAllStepDisp t w (Fin.cast h j) = bridgeAllStepDisp t w j := by
  cases h
  rfl

private theorem bridgeStepPiece_cast (w : C(Time, ℝ)) {m n : ℕ}
    (h : m = n) (j : Fin m) : bridgeStepPiece w (Fin.cast h j) = bridgeStepPiece w j := by
  cases h
  rfl

private theorem meshTime_cast {m n : ℕ} (h : m = n) (j : Fin m) (s : Time) :
    meshTime (Fin.cast h j) s = meshTime j s := by
  cases h
  rfl

private theorem chainStepSum_bridgeSplit (t : ℝ) (M : ℕ) (β : OAI.HardSphere.Bridge.Noise)
    (h0 : ∀ a, β a 0 = 0) (m : Fin (M + 1)) (a : Fin 3) :
    chainStepSum (bridgeSplitThree t M β).1 m a =
      Real.sqrt (2 * (((M + 1 : ℕ) : ℝ) * t)) * β a (meshTime m 0) := by
  have h : ∀ (j : ℕ) (hj : j < M + 1),
      chainStepSum (bridgeSplitThree t M β).1 ⟨j, hj⟩ a =
        Real.sqrt (2 * (((M + 1 : ℕ) : ℝ) * t)) * β a (meshTime (m := M + 1) ⟨j, hj⟩ 0) := by
    intro j
    induction j with
    | zero =>
      intro hlt
      have hMesh : meshTime (m := M + 1) ⟨0, hlt⟩ 0 = 0 := by
        apply Subtype.ext
        simp [meshTime]
      rw [show (⟨0, hlt⟩ : Fin (M + 1)) = 0 from rfl, chainStepSum_zero]
      rw [show meshTime (m := M + 1) 0 0 = 0 from hMesh, h0 a, mul_zero]
    | succ j ih =>
      intro hlt
      let r : Fin M := ⟨j, by omega⟩
      have hPrev : chainStepSum (bridgeSplitThree t M β).1 r.castSucc a =
          Real.sqrt (2 * (((M + 1 : ℕ) : ℝ) * t)) * β a (meshTime r.castSucc 0) :=
        ih (by omega)
      have hDiff := chainStepSum_diff (bridgeSplitThree t M β).1 r a
      change chainStepSum (bridgeSplitThree t M β).1 r.succ a = _
      change _ = Real.sqrt (2 * (((M + 1 : ℕ) : ℝ) * t)) * β a (meshTime r.succ 0)
      rw [sub_eq_iff_eq_add.mp hDiff, hPrev]
      change bridgeAllStepDisp t (β a) r.castSucc +
        Real.sqrt (2 * (((M + 1 : ℕ) : ℝ) * t)) * β a (meshTime r.castSucc 0) = _
      rw [bridgeAllStepDisp, meshTime_castSucc_one_eq_succ_zero]
      ring
  exact h m.val m.isLt

set_option maxHeartbeats 500000 in
private theorem zeroWindingCycleSample_eq_split (b : Box) (t : ℝ) {k : ℕ} (hk : 0 < k)
    (p : Torus b.side × OAI.HardSphere.Bridge.Noise)
    (hp : ∀ a : Fin 3, p.2 a 0 = 0 ∧ p.2 a 1 = 0) :
    zeroWindingCycleSample b t hk p =
      chainToLoopSample b hk (p.1, bridgeSplitThree t (2 * k - 1) p.2) := by
  let M := 2 * k - 1
  have hM : M + 1 = 2 * k := by dsimp only [M]; omega
  let ω : ChainOmega b.side M := (p.1, bridgeSplitThree t M p.2)
  let eIdx (i : Fin k) : Fin (M + 1) := ⟨2 * i.val, by dsimp only [M]; omega⟩
  let oIdx (i : Fin k) : Fin (M + 1) := ⟨2 * i.val + 1, by dsimp only [M]; omega⟩
  have he (i : Fin k) : Fin.cast hM (eIdx i) = cycleEvenIdx i := Fin.ext rfl
  have ho (i : Fin k) : Fin.cast hM (oIdx i) = cycleOddIdx i := Fin.ext rfl
  have hVal (m : Fin (M + 1)) (a : Fin 3) :
      chainStepValue ω.2.1 m a = bridgeAllStepDisp t (p.2 a) (Fin.cast hM m) := by
    rw [bridgeAllStepDisp_cast]
    unfold chainStepValue
    by_cases hm : m.val < M
    · rw [dite_eq_left hm]
      rfl
    · have hlast : m = Fin.last M := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [dite_eq_right hm, hlast, bridgeAllStepDisp_last_of_endpoints t M (hp a)]
      rfl
  have hPiece (m : Fin (M + 1)) (a : Fin 3) :
      ω.2.2 m a = bridgeStepPiece (p.2 a) (Fin.cast hM m) := by
    rw [bridgeStepPiece_cast]
    rfl
  have hPos (m : Fin (M + 1)) :
      zeroWindingCyclePos b t k p.1 p.2 (meshTime (Fin.cast hM m) 0) =
        fun a ↦ ω.1 a + (chainStepSum ω.2.1 m a : AddCircle b.side.val) := by
    funext a
    have hs := chainStepSum_bridgeSplit t M p.2 (fun a ↦ (hp a).1) m a
    change p.1 a + ((Real.sqrt (2 * ((2 * k : ℕ) * t)) * p.2 a (meshTime (Fin.cast hM m) 0) : ℝ) :
        AddCircle b.side.val) = p.1 a + (chainStepSum (bridgeSplitThree t M p.2).1 m a : AddCircle b.side.val)
    rw [hs, meshTime_cast]
    have hc : ((M + 1 : ℕ) : ℝ) = (2 * k : ℕ) := congrArg (fun n : ℕ ↦ (n : ℝ)) hM
    rw [hc]
  let P := zeroWindingCycleSample b t hk p
  let Q := chainToLoopSample b hk ω
  have hX : P.1.1 = Q.1.1 := by
    funext (i : Fin k) a
    change zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleOddIdx i) 0) a =
      ω.1 a + (chainStepSum ω.2.1 (oIdx i) a : AddCircle b.side.val)
    have h := congrFun (hPos (oIdx i)) a
    rwa [ho i] at h
  have hY : P.1.2 = Q.1.2 := by
    funext (i : Fin k) a
    change zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleEvenIdx i) 0) a =
      ω.1 a + (chainStepSum ω.2.1 (eIdx i) a : AddCircle b.side.val)
    have h := congrFun (hPos (eIdx i)) a
    rwa [he i] at h
  have hn₁ : P.2.1.1 = Q.2.1.1 := by
    funext q
    change windingOfDisp b.side (P.1.1 q.1 q.2) (P.1.2 q.1 q.2)
        (-bridgeAllStepDisp t (p.2 q.2) (cycleEvenIdx q.1)) =
      windingOfDisp b.side (Q.1.1 q.1 q.2) (Q.1.2 q.1 q.2) (-chainStepValue ω.2.1 (eIdx q.1) q.2)
    rw [hX, hY, hVal, he]
  have hn₂ : P.2.2.1 = Q.2.2.1 := by
    funext q
    change windingOfDisp b.side (P.1.1 q.1 q.2) (P.1.2 (finRotate k q.1) q.2)
        (bridgeAllStepDisp t (p.2 q.2) (cycleOddIdx q.1)) =
      windingOfDisp b.side (Q.1.1 q.1 q.2) (Q.1.2 (finRotate k q.1) q.2) (chainStepValue ω.2.1 (oIdx q.1) q.2)
    rw [hX, hY, hVal, ho]
  have hη₁ : P.2.1.2 = Q.2.1.2 := by
    funext q
    change (bridgeStepPiece (p.2 q.2) (cycleEvenIdx q.1)).comp reverseTime =
      (ω.2.2 (eIdx q.1) q.2).comp reverseTime
    rw [hPiece, he]
  have hη₂ : P.2.2.2 = Q.2.2.2 := by
    funext q
    change bridgeStepPiece (p.2 q.2) (cycleOddIdx q.1) = ω.2.2 (oIdx q.1) q.2
    rw [hPiece, ho]
  exact Prod.ext (Prod.ext hX hY) (Prod.ext (Prod.ext hn₁ hη₁) (Prod.ext hn₂ hη₂))

set_option maxHeartbeats 600000 in
/-- The zero-winding cycle law multiplied by the spatial volume and the
three-dimensional Euclidean return density is dominated by the free cycle law. -/
theorem zeroWindingCycleLaw_le_freePermutationLoopMeasure (b : Box) {t : ℝ} (ht : 0 < t)
    {k : ℕ} (hk : 0 < k) :
    ENNReal.ofReal (b.volume * (Real.sqrt (4 * Real.pi * ((2 * k : ℕ) * t)))⁻¹ ^ 3) •
        zeroWindingCycleLaw b t hk ≤
      freePermutationLoopMeasure (b.withParticles k) t (finRotate k) := by
  let B := b.withParticles k
  let L := b.side
  let M := 2 * k - 1
  let W := threeHeatChainWeight t M
  let μChain := (chainOmegaRef L M).withDensity (fun ω ↦ W ω.2.1)
  let c := ENNReal.ofReal (b.volume * (Real.sqrt (4 * Real.pi * ((2 * k : ℕ) * t)))⁻¹ ^ 3)
  let split : Torus L × OAI.HardSphere.Bridge.Noise → ChainOmega L M := Prod.map id (bridgeSplitThree t M)
  have hSplitM : Measurable split := measurable_id.prodMap (measurable_bridgeSplitThree t M)
  have hAe : zeroWindingCycleSample b t hk =ᵐ[(uniformInsertedRoot L).prod OAI.HardSphere.Bridge.law]
      (chainToLoopSample b hk ∘ split) := by
    have hEnd : ∀ᵐ β : OAI.HardSphere.Bridge.Noise ∂OAI.HardSphere.Bridge.law,
        ∀ a : Fin 3, β a 0 = 0 ∧ β a 1 = 0 :=
      ae_all_iff.mpr fun a ↦
        (measurePreserving_eval (fun _ : Fin 3 ↦ bridgeLaw) a).quasiMeasurePreserving.ae bridge_endpoints
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hEnd] with p hp
    exact zeroWindingCycleSample_eq_split b t hk p hp
  have hMapSplit : c • (((uniformInsertedRoot L).prod OAI.HardSphere.Bridge.law).map split) = μChain := by
    have hM : M + 1 = 2 * k := by dsimp only [M]; omega
    have hRoot : ENNReal.ofReal b.volume • uniformInsertedRoot L = (volume : Measure (Torus L)) := by
      unfold uniformInsertedRoot Box.volume
      rw [smul_smul, ENNReal.mul_inv_cancel
        (ENNReal.ofReal_pos.mpr (pow_pos L.property 3)).ne' ENNReal.ofReal_ne_top, one_smul]
    have hProd :
        (((uniformInsertedRoot L).prod OAI.HardSphere.Bridge.law).map split) =
          (uniformInsertedRoot L).prod (OAI.HardSphere.Bridge.law.map (bridgeSplitThree t M)) := by
      unfold split
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_bridgeSplitThree t M), Measure.map_id]
    let w := gaussianPDF 0 (2 * (((M + 1 : ℕ) : ℝ) * t)).toNNReal 0
    have hwReturn : w ^ 3 = ENNReal.ofReal ((Real.sqrt (4 * Real.pi * ((2 * k : ℕ) * t)))⁻¹ ^ 3) := by
      have h' := gaussianPDF_return_cube (s := ((M + 1 : ℕ) : ℝ) * t) (by positivity)
      exact h'.trans (congrArg (fun s : ℝ ↦ ENNReal.ofReal ((Real.sqrt (4 * Real.pi * (s * t)))⁻¹ ^ 3))
        (congrArg (fun n : ℕ ↦ (n : ℝ)) hM))
    calc
      _ = (ENNReal.ofReal b.volume • uniformInsertedRoot L).prod
          (w ^ 3 • OAI.HardSphere.Bridge.law.map (bridgeSplitThree t M)) := by
        rw [hProd, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, hwReturn]
        dsimp only [c]
        rw [ENNReal.ofReal_mul b.volume_pos.le]
      _ = _ := by
        rw [hRoot, bridgeSplitThree_scaled_law ht M, prod_withDensity_left (measurable_threeHeatChainWeight t M)]
        have h : Measurable (fun p : (Fin M → Fin 3 → ℝ) × (Fin (M + 1) → Fin 3 → C(Time, ℝ)) ↦ W p.1) :=
          (measurable_threeHeatChainWeight t M).comp measurable_fst
        exact prod_withDensity_right h
  have hLaw : c • zeroWindingCycleLaw b t hk = μChain.map (chainToLoopSample b hk) := by
    unfold zeroWindingCycleLaw
    rw [Measure.map_congr hAe, ← Measure.map_map (measurable_chainToLoopSample b hk) hSplitM,
      ← Measure.map_smul c (measurable_chainToLoopSample b hk).aemeasurable, hMapSplit]
  rw [hLaw]
  refine Measure.le_intro (fun S hS _ ↦ ?_)
  rw [Measure.map_apply (measurable_chainToLoopSample b hk) hS, withDensity_apply _ ((measurable_chainToLoopSample b hk) hS),
    ← lintegral_indicator ((measurable_chainToLoopSample b hk) hS),
    freePermutationLoopMeasure, withDensity_apply _ hS, ← lintegral_indicator hS]
  let e := loopSampleToChain b hk
  let A := chainToLoopSample b hk ⁻¹' S
  let G := S.indicator (freeLoopSampleWeight B t (finRotate k))
  let H (q : ChainOmega L M × (Fin 3 → ℤ)) :=
    if q.2 = 0 then A.indicator (fun ω ↦ W ω.2.1) q.1 else (0 : ℝ≥0∞)
  have hHM : Measurable H := by
    have h0 : MeasurableSet {q : ChainOmega L M × (Fin 3 → ℤ) | q.2 = 0} :=
      measurableSet_eq_fun measurable_snd measurable_const
    exact Measurable.ite h0
      ((((measurable_threeHeatChainWeight t M).comp measurable_snd.fst).indicator
        ((measurable_chainToLoopSample b hk) hS)).comp measurable_fst) measurable_const
  have hPoint (p : LoopPathSample B) : H (e p) ≤ G p := by
    by_cases hδ : (e p).2 = 0
    · simp only [H, ite_eq_left hδ]
      by_cases hm : (e p).1 ∈ A
      · have hp : chainToLoopSample b hk (e p).1 = p :=
          chainToLoopSample_comp_loopSampleToChain_of_zero b hk p hδ
        have hPS : p ∈ S := by
          change chainToLoopSample b hk (e p).1 ∈ S at hm
          rwa [hp] at hm
        change A.indicator (fun ω ↦ W ω.2.1) (e p).1 ≤ S.indicator _ p
        rw [Set.indicator_of_mem (show (e p).1 ∈ A from hm), Set.indicator_of_mem hPS]
        have hW := freeLoopSampleWeight_chainToLoopSample b t hk (e p).1
        change freeLoopSampleWeight B t (finRotate k) (chainToLoopSample b hk (e p).1) = W (e p).1.2.1 at hW
        rw [hp] at hW
        exact hW.ge
      · rw [Set.indicator_of_notMem hm]
        exact zero_le
    · simp only [H, ite_eq_right hδ]
      exact zero_le
  calc
    _ = ∫⁻ ω, ∫⁻ δ : Fin 3 → ℤ, H (ω, δ) ∂Measure.count ∂chainOmegaRef L M := by
      apply lintegral_congr
      intro ω
      rw [lintegral_count, tsum_eq_single (0 : Fin 3 → ℤ) (fun δ hδ ↦ by simp [H, hδ])]
      simp [H, A]
    _ = ∫⁻ q, H q ∂(chainOmegaRef L M).prod Measure.count :=
      (lintegral_prod H hHM.aemeasurable).symm
    _ = ∫⁻ p, H (e p) ∂loopPathReference B :=
      ((loopSampleToChain_preserving b hk).lintegral_comp hHM).symm
    _ ≤ ∫⁻ p, G p ∂loopPathReference B := lintegral_mono hPoint

end
end BoseEinstein
