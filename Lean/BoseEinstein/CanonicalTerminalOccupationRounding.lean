import BoseEinstein.CanonicalTerminalTotalCountLimit
import BoseEinstein.LocalTorusPositionChart

/-! # Uniform fixed-width comparison of canonical terminal occupations -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology
open private terminalMeshCoordinate measurePreserving_terminalMeshCoordinate
  terminalBoundary terminalBoundary_zero terminalBoundary_last monotone_terminalBoundary
  torusTerminalInterval from BoseEinstein.CanonicalDeletionTerminalCube

noncomputable section

/-- Count probabilities are unchanged by a common torus translation. -/
theorem canonicalTerminalNumberLaw_image_add (b : Box) (v : Interaction)
    (T : Temperature) (z : Torus b.side) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    canonicalTerminalNumberLaw b v T ((z + ·) '' Q) = canonicalTerminalNumberLaw b v T Q := by
  let μ := canonicalLoopMeasure b v T
  let f := translateCanonicalLoopSample b z
  let e := MeasurableEquiv.addLeft z
  have hImage : MeasurableSet ((z + ·) '' Q) := e.measurableSet_image.2 hQ
  rw [canonicalTerminalNumberLaw_eq_map b v T hImage, canonicalTerminalNumberLaw_eq_map b v T hQ]
  have hf := (translateCanonicalLoopSample_preserving b v T z)
  have hc : (localNumber ((z + ·) '' Q) ∘ canonicalPhaseZeroConfiguration b) ∘ f =
      localNumber Q ∘ canonicalPhaseZeroConfiguration b := by
    funext p
    have hpos (j : Fin b.particles) :
        canonicalPhaseZeroConfiguration b (f p) j = z + canonicalPhaseZeroConfiguration b p j := by
      change canonicalPhaseZeroConfiguration b p j + z = _
      exact add_comm _ _
    change localNumber ((z + ·) '' Q) (canonicalPhaseZeroConfiguration b (f p)) =
      localNumber Q (canonicalPhaseZeroConfiguration b p)
    unfold localNumber
    apply congrArg Finset.card
    classical
    ext j
    simp only [localCellLabels, Finset.mem_filter, Finset.mem_univ, true_and, hpos,
      Set.mem_image]
    exact ⟨fun ⟨x, hx, h⟩ ↦ (add_left_cancel h : x = canonicalPhaseZeroConfiguration b p j) ▸ hx,
      fun h ↦ ⟨_, h, rfl⟩⟩
  have hM := (measurable_localNumber hImage).comp (measurable_canonicalPhaseZeroConfiguration b)
  change μ.map _ = μ.map _
  rw [← hc, ← Measure.map_map hM hf.measurable, hf.map_eq]

/-- The error in a single occupation probability is bounded by the expected
number of labels in the symmetric difference of the regions. -/
theorem abs_canonicalTerminalNumberLaw_real_singleton_sub_le (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {Q R : Set (Torus b.side)} (hQ : MeasurableSet Q) (hR : MeasurableSet R) (k : ℕ) :
    |(canonicalTerminalNumberLaw b v T Q).real {k} - (canonicalTerminalNumberLaw b v T R).real {k}| ≤
      (b.particles : ℝ) / b.side.val ^ 3 * (volume : Measure (Torus b.side)).real ((Q \ R) ∪ (R \ Q)) := by
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let f (A : Set (Torus b.side)) := localNumber A ∘ canonicalPhaseZeroConfiguration b
  let E (A : Set (Torus b.side)) := f A ⁻¹' ({k} : Set ℕ)
  let g (A : Set (Torus b.side)) := (E A).indicator (1 : CanonicalLoopSample b → ℝ)
  have hMeas (A : Set (Torus b.side)) (hA : MeasurableSet A) : MeasurableSet (E A) :=
    ((measurable_localNumber hA).comp (measurable_canonicalPhaseZeroConfiguration b))
      (measurableSet_singleton k)
  have hInt (A : Set (Torus b.side)) (hA : MeasurableSet A) : Integrable (g A) μ :=
    (integrable_const (1 : ℝ)).indicator (hMeas A hA)
  have hLaw (A : Set (Torus b.side)) (hA : MeasurableSet A) :
      (canonicalTerminalNumberLaw b v T A).real {k} = ∫ p, g A p ∂μ := by
    rw [canonicalTerminalNumberLaw_eq_map b v T hA, measureReal_def,
      Measure.map_apply ((measurable_localNumber hA).comp (measurable_canonicalPhaseZeroConfiguration b))
        (measurableSet_singleton k), integral_indicator_one (hMeas A hA)]
    rfl
  have hCount (p : CanonicalLoopSample b) : |g Q p - g R p| ≤
      |canonicalTerminalCount b Q (fun _ ↦ univ) p - canonicalTerminalCount b R (fun _ ↦ univ) p| := by
    simp only [canonicalTerminalTotalCount_eq_localNumber]
    have hInd (A : Set (Torus b.side)) : g A p = if f A p = k then 1 else 0 := by
      simp [g, E, Set.indicator]
    rw [hInd Q, hInd R]
    change |(if f Q p = k then 1 else 0 : ℝ) - (if f R p = k then 1 else 0)| ≤
      |(f Q p : ℝ) - (f R p : ℝ)|
    by_cases h : f Q p = f R p
    · simp [h]
    · have hLower : 1 ≤ |(f Q p : ℝ) - (f R p : ℝ)| := by
        rcases lt_or_gt_of_ne h with hlt | hgt
        · have hGap : (f Q p : ℝ) + 1 ≤ (f R p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast hlt))]
          linarith
        · have hGap : (f R p : ℝ) + 1 ≤ (f Q p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          exact (le_abs_self _).trans' (by linarith)
      exact (by split <;> split <;> norm_num : |(if f Q p = k then 1 else 0 : ℝ) -
        (if f R p = k then 1 else 0)| ≤ 1).trans hLower
  have hCQ := canonicalTerminalCount_integrable b Q hQ (fun _ ↦ univ) μ
  have hCR := canonicalTerminalCount_integrable b R hR (fun _ ↦ univ) μ
  rw [hLaw Q hQ, hLaw R hR, ← integral_sub (hInt Q hQ) (hInt R hR)]
  exact ((abs_integral_le_integral_abs (f := fun p ↦ g Q p - g R p) (μ := μ)).trans
    (integral_mono ((hInt Q hQ).sub (hInt R hR)).abs (hCQ.sub hCR).abs hCount)).trans
    (integral_abs_canonicalTerminalCount_sub_le b v T hZ hQ hR (fun _ ↦ univ))

/-- A cube based at zero in the terminal mesh's open-left torus chart. -/
def zeroTorusTerminalCube (L : SideLength) (a : ℝ) : Set (Torus L) :=
  univ.pi fun _ ↦ terminalMeshCoordinate L ⁻¹' Ioc 0 a

theorem measurableSet_zeroTorusTerminalCube (L : SideLength) (a : ℝ) :
    MeasurableSet (zeroTorusTerminalCube L a) :=
  MeasurableSet.pi (to_countable _) (fun _ _ ↦
    (measurePreserving_terminalMeshCoordinate L).measurable measurableSet_Ioc)

theorem volume_zeroTorusTerminalCube (L : SideLength) {a : ℝ} (ha : 0 ≤ a) (haL : a ≤ L.val) :
    (volume : Measure (Torus L)) (zeroTorusTerminalCube L a) = ENNReal.ofReal (a ^ 3) := by
  have hOne : (volume : Measure (AddCircle L.val)) (terminalMeshCoordinate L ⁻¹' Ioc 0 a) =
      ENNReal.ofReal a := by
    let h := measurePreserving_terminalMeshCoordinate L
    rw [← Measure.map_apply h.measurable measurableSet_Ioc, h.map_eq,
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_right haL), Real.volume_Ioc, sub_zero]
  rw [zeroTorusTerminalCube, show (volume : Measure (Torus L)) =
    Measure.pi (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val))) from rfl, Measure.pi_pi]
  simp only [hOne, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow ha]

private theorem terminalMeshCoordinate_project (L : SideLength) (x : AddCircle L.val) :
    (terminalMeshCoordinate L x : AddCircle L.val) = x :=
  (AddCircle.equivIoc L.val 0).symm_apply_apply x

private theorem terminalMeshCoordinate_coe (L : SideLength) {x : ℝ} (hx : x ∈ Ioc 0 L.val) :
    terminalMeshCoordinate L (x : AddCircle L.val) = x := by
  let y : Ioc 0 (0 + L.val) := ⟨x, by simpa only [zero_add] using hx⟩
  exact congrArg Subtype.val ((AddCircle.equivIoc L.val 0).apply_symm_apply y)

/-- The actual rounded terminal cube is a translate of the zero-based cube
with the same side. The assignment of the faces is preserved exactly. -/
theorem torusTerminalCube_eq_image_zero (L : SideLength) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (cell : Fin 3 → Fin n)
    {w : ℝ} (hw : 0 ≤ w) (hw₁ : w < 1 / 2) :
    ∃ z : Torus L, torusTerminalCube L site w cell =
      (z + ·) '' zeroTorusTerminalCube L (torusTerminalCubeWidth L m n w) := by
  let a := torusTerminalCubeWidth L m n w
  let lo (j : Fin 3) := terminalBoundary L (site j) n w (cell j).val
  let z (j : Fin 3) : AddCircle L.val := lo j
  have ha : 0 < a := torusTerminalCubeWidth_pos L hm hn hw₁
  have hWidth (j : Fin 3) : terminalBoundary L (site j) n w ((cell j).val + 1) = lo j + a := by
    simp only [lo, a, terminalBoundary, Nat.cast_add, Nat.cast_one]
    ring
  have hLo (j : Fin 3) : 0 ≤ lo j := by
    have h := monotone_terminalBoundary L (site j) n hw₁.le (Nat.zero_le (cell j).val)
    rw [terminalBoundary_zero] at h
    exact (mul_nonneg (div_nonneg L.property.le (Nat.cast_nonneg _))
      (add_nonneg (Nat.cast_nonneg _) hw)).trans h
  have hHi (j : Fin 3) : lo j + a ≤ L.val := by
    rw [← hWidth]
    have h := monotone_terminalBoundary L (site j) n hw₁.le (Nat.succ_le_of_lt (cell j).isLt)
    rw [terminalBoundary_last L hn] at h
    refine h.trans ?_
    have hj : ((site j).val : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (site j).isLt
    calc
      _ ≤ torusMeshWidth L m * m := mul_le_mul_of_nonneg_left
        (by linarith) (div_nonneg L.property.le (Nat.cast_nonneg _))
      _ = L.val := div_mul_cancel₀ _ (Nat.cast_pos.mpr hm).ne'
  refine ⟨z, ?_⟩
  ext x
  simp only [torusTerminalCube, torusTerminalInterval, mem_univ_pi, mem_preimage, hWidth,
    mem_image, zeroTorusTerminalCube]
  constructor
  · intro hx
    let y (j : Fin 3) : ℝ := terminalMeshCoordinate L (x j) - lo j
    have hy (j : Fin 3) : y j ∈ Ioc 0 a := by
      exact ⟨sub_pos.mpr (hx j).1, sub_le_iff_le_add'.mpr (hx j).2⟩
    have hya (j : Fin 3) : y j ∈ Ioc 0 L.val :=
      Ioc_subset_Ioc_right (by linarith [hLo j, hHi j]) (hy j)
    refine ⟨fun j ↦ (y j : AddCircle L.val), (fun j ↦ ?_), ?_⟩
    · rw [terminalMeshCoordinate_coe L (hya j)]
      exact hy j
    · funext j
      change ((lo j : ℝ) : AddCircle L.val) + (y j : AddCircle L.val) = x j
      rw [← AddCircle.coe_add, show lo j + y j = terminalMeshCoordinate L (x j) by dsimp only [y]; ring]
      exact terminalMeshCoordinate_project L (x j)
  · rintro ⟨y, hy, rfl⟩ j
    let u := terminalMeshCoordinate L (y j)
    have hU : lo j + u ∈ Ioc 0 L.val :=
      ⟨by linarith [hLo j, (hy j).1], by linarith [hHi j, (hy j).2]⟩
    change terminalMeshCoordinate L ((lo j : AddCircle L.val) + y j) ∈ Ioc (lo j) (lo j + a)
    rw [← show (u : AddCircle L.val) = y j from terminalMeshCoordinate_project L (y j),
      ← AddCircle.coe_add, terminalMeshCoordinate_coe L hU]
    exact ⟨by linarith [(hy j).1], add_le_add_right (hy j).2 _⟩

/-- At a fixed sub-box side, the zero-based torus cube is the preimage of an
actual Cartesian cube in the local Fock restriction chart. -/
theorem zeroTorusTerminalCube_eq_positionLift_preimage (L : SideLength) {a : ℝ}
    (haL : a < L.val) :
    zeroTorusTerminalCube L a =
      localTorusPositionLift L ⁻¹' ((univ : Set (Fin 3)).pi fun _ ↦ Ioc 0 a) := by
  ext x
  simp only [zeroTorusTerminalCube, mem_preimage, mem_univ_pi]
  constructor
  · intro h j
    have hJ := h j
    have hj : terminalMeshCoordinate L (x j) ∈ Ico 0 L.val :=
      ⟨hJ.1.le, hJ.2.trans_lt haL⟩
    change liftedCoordinate L (x j) ∈ Ioc 0 a
    rw [← terminalMeshCoordinate_project L (x j), liftedCoordinate_project_of_mem_Ico L hj]
    exact hJ
  · intro h j
    have hJ : liftedCoordinate L (x j) ∈ Ioc 0 a := h j
    have hj : liftedCoordinate L (x j) ∈ Ioc 0 L.val :=
      Ioc_subset_Ioc_right haL.le hJ
    rw [← project_liftedCoordinate L (x j), terminalMeshCoordinate_coe L hj]
    exact hJ

private theorem abs_canonicalTerminalNumberLaw_real_singleton_sub_le_of_nested
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hcL : c ≤ b.side.val) (k : ℕ) :
    |(canonicalTerminalNumberLaw b v T (zeroTorusTerminalCube b.side a)).real {k} -
      (canonicalTerminalNumberLaw b v T (zeroTorusTerminalCube b.side c)).real {k}| ≤
      (b.particles : ℝ) / b.side.val ^ 3 * (c ^ 3 - a ^ 3) := by
  let Q := zeroTorusTerminalCube b.side a
  let R := zeroTorusTerminalCube b.side c
  let ν : Measure (Torus b.side) := volume
  have hQR : Q ⊆ R := fun x hx ↦ mem_univ_pi.mpr fun j ↦
    Ioc_subset_Ioc_right hac (mem_univ_pi.mp hx j)
  have hQ := measurableSet_zeroTorusTerminalCube b.side a
  have hR := measurableSet_zeroTorusTerminalCube b.side c
  have hVol (s : ℝ) (hs : 0 ≤ s) (hsL : s ≤ b.side.val) :
      ν.real (zeroTorusTerminalCube b.side s) = s ^ 3 := by
    rw [measureReal_def, volume_zeroTorusTerminalCube b.side hs hsL,
      ENNReal.toReal_ofReal (pow_nonneg hs _)]
  have h := abs_canonicalTerminalNumberLaw_real_singleton_sub_le b v T hZ hQ hR k
  change _ ≤ (b.particles : ℝ) / b.side.val ^ 3 * ν.real ((Q \ R) ∪ (R \ Q)) at h
  rw [sdiff_eq_empty.mpr hQR, empty_union, measureReal_sdiff hQR hQ, hVol c (ha.trans hac) hcL,
    hVol a ha (hac.trans hcL)] at h
  exact h

/-- Width rounding changes every fixed occupation probability by at most
the exact density times the difference of the two cube volumes. -/
theorem abs_canonicalTerminalNumberLaw_cube_sub_le (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (cell : Fin 3 → Fin n)
    {w : ℝ} (hw : 0 ≤ w) (hw₁ : w < 1 / 2) {a : ℝ} (ha : 0 ≤ a) (haL : a ≤ b.side.val)
    (k : ℕ) :
    |(canonicalTerminalNumberLaw b v T (torusTerminalCube b.side site w cell)).real {k} -
      (canonicalTerminalNumberLaw b v T (zeroTorusTerminalCube b.side a)).real {k}| ≤
      (b.particles : ℝ) / b.side.val ^ 3 * |torusTerminalCubeWidth b.side m n w ^ 3 - a ^ 3| := by
  let c := torusTerminalCubeWidth b.side m n w
  have hc : 0 < c := torusTerminalCubeWidth_pos b.side hm hn hw₁
  have hcL : c ≤ b.side.val := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hMesh : torusMeshWidth b.side m ≤ b.side.val := by
      rw [torusMeshWidth, div_le_iff₀ (Nat.cast_pos.mpr hm)]
      exact le_mul_of_one_le_right b.side.property.le hm'
    have hNonneg : 0 ≤ torusMeshWidth b.side m := by
      exact div_nonneg b.side.property.le (Nat.cast_nonneg _)
    change torusMeshWidth b.side m * (1 - 2 * w) / n ≤ _
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact ((mul_le_of_le_one_right hNonneg (by linarith)).trans hMesh).trans
      (le_mul_of_one_le_right b.side.property.le hn')
  obtain ⟨z, hz⟩ := torusTerminalCube_eq_image_zero b.side hm hn site cell hw hw₁
  rw [hz, canonicalTerminalNumberLaw_image_add b v T z (measurableSet_zeroTorusTerminalCube _ _)]
  change _ ≤ _ * |c ^ 3 - a ^ 3|
  rcases le_total c a with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hc.le h _)), neg_sub]
    exact abs_canonicalTerminalNumberLaw_real_singleton_sub_le_of_nested b v T hZ hc.le h haL k
  · rw [abs_sub_comm ((canonicalTerminalNumberLaw b v T (zeroTorusTerminalCube b.side c)).real _),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha h _))]
    exact abs_canonicalTerminalNumberLaw_real_singleton_sub_le_of_nested b v T hZ ha h hcL k

/-- Any fixed Cartesian-cube occupation limit gives the same probabilities
uniformly over the prelimit choice of mesh site and terminal subcell. -/
theorem tendsto_canonicalTerminalNumberLaw_cube_of_fixed
    {ι : Type*} {l : Filter ι} (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (T i))
    (m n : ι → ℕ) (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    (site : ∀ i, Fin 3 → Fin (m i)) (cell : ∀ i, Fin 3 → Fin (n i))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∀ i, w i < 1 / 2)
    {a d : ℝ} (ha : 0 ≤ a) (haL : ∀ᶠ i in l, a < (b i).side.val)
    (hWidth : Tendsto (fun i ↦ torusTerminalCubeWidth (b i).side (m i) (n i) (w i)) l (𝓝 a))
    (hDensity : Tendsto (fun i ↦ ((b i).particles : ℝ) / (b i).side.val ^ 3) l (𝓝 d))
    (P : Measure ℕ)
    (hLaw : ∀ k : ℕ, Tendsto (fun i ↦ (canonicalTerminalNumberLaw (b i) (v i) (T i)
      (localTorusPositionLift (b i).side ⁻¹' ((univ : Set (Fin 3)).pi fun _ ↦ Ioc 0 a))).real {k})
      l (𝓝 (P.real {k}))) (k : ℕ) :
    Tendsto (fun i ↦ (canonicalTerminalNumberLaw (b i) (v i) (T i)
      (torusTerminalCube (b i).side (site i) (w i) (cell i))).real {k}) l (𝓝 (P.real {k})) := by
  let F (i : ι) := (canonicalTerminalNumberLaw (b i) (v i) (T i)
    (torusTerminalCube (b i).side (site i) (w i) (cell i))).real {k}
  let G (i : ι) := (canonicalTerminalNumberLaw (b i) (v i) (T i)
    (zeroTorusTerminalCube (b i).side a)).real {k}
  have hG : Tendsto G l (𝓝 (P.real {k})) := (hLaw k).congr'
    (haL.mono fun i hi ↦ by simp only [G, zeroTorusTerminalCube_eq_positionLift_preimage (b i).side hi])
  have hBound :
      Tendsto (fun i ↦ ((b i).particles : ℝ) / (b i).side.val ^ 3 *
        |torusTerminalCubeWidth (b i).side (m i) (n i) (w i) ^ 3 - a ^ 3|) l (𝓝 0) := by
    have hPow := (hWidth.pow 3).sub (tendsto_const_nhds (x := a ^ (3 : ℕ)))
    rw [sub_self] at hPow
    have h := hDensity.mul hPow.abs
    rwa [abs_zero, mul_zero] at h
  have hDist : Tendsto (fun i ↦ dist (F i) (G i)) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i ↦ dist_nonneg) (haL.mono fun i hi ↦ ?_) hBound
    rw [Real.dist_eq]
    exact abs_canonicalTerminalNumberLaw_cube_sub_le (b i) (v i) (T i) (hZ i) (hm i) (hn i)
      (site i) (cell i) (hw i) (hw₁ i) ha hi.le k
  exact tendsto_of_tendsto_of_dist hG
    (hDist.congr' (Eventually.of_forall fun i ↦ dist_comm (F i) (G i)))

end
end BoseEinstein
