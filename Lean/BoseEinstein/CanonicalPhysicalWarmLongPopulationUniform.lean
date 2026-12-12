import BoseEinstein.CanonicalPhysicalWarmLongPopulation
import BoseEinstein.CanonicalSubperiodTerminalMesh

/-! # Uniform warm long-cycle population on rounded terminal cubes -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- The mean absolute deviation of the long-cycle count per unit terminal volume. -/
def canonicalTerminalLongCountDeviation (b : Box) (v : Interaction) (T : Temperature)
    (Q : Set (Torus b.side)) (P : ℕ) (target : ℝ) : ℝ :=
  ∫ p, |((canonicalTerminalLongLabels b Q P p).card : ℝ) / (volume : Measure (Torus b.side)).real Q - target|
    ∂canonicalLoopMeasure b v T

theorem canonicalTerminalLongCountDeviation_le_add_targetDifference
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) (P : ℕ) (e e' : ℝ) :
    canonicalTerminalLongCountDeviation b v T Q P e' ≤
      canonicalTerminalLongCountDeviation b v T Q P e + |e - e'| := by
  let μ := canonicalLoopMeasure b v T
  have : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let c (p : CanonicalLoopSample b) :=
    ((canonicalTerminalLongLabels b Q P p).card : ℝ) / (volume : Measure (Torus b.side)).real Q
  have hCount : Integrable c μ := (canonicalTerminalLongLabels_integrable b hQ P μ).div_const _
  have hI (target : ℝ) : Integrable (fun p ↦ |c p - target|) μ := (hCount.sub (integrable_const target)).abs
  have hPoint (p : CanonicalLoopSample b) : |c p - e'| ≤ |c p - e| + |e - e'| := by
    rw [show c p - e' = (c p - e) + (e - e') by ring]
    exact abs_add_le _ _
  change (∫ p, |c p - e'| ∂μ) ≤ (∫ p, |c p - e| ∂μ) + |e - e'|
  calc
    _ ≤ ∫ p, |c p - e| + |e - e'| ∂μ := integral_mono (hI e') ((hI e).add (integrable_const _)) hPoint
    _ = _ := by rw [integral_add (hI e) (integrable_const _), integral_const, probReal_univ, one_smul]

theorem tendsto_idealFraction_densityDilationTemperature_of_subcriticalWarm
    {ι : Type*} {F : Filter ι} (ρ : ι → ℝ) (T : ι → Temperature) (hρ : ∀ i, 0 < ρ i)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) F (𝓝 θ)) :
    Tendsto (fun i ↦ idealFraction 1 (densityDilationTemperature (hρ i) (T i))) F
      (𝓝 (1 - θ ^ (3 / 2 : ℝ))) := by
  have hBelow : θ ^ (3 / 2 : ℝ) < 1 := Real.rpow_lt_one hθ hθ₁ (by norm_num)
  have h := (tendsto_idealDensities_of_reducedTemperature ρ T hρ hWarm).2
  rw [max_eq_left (sub_nonneg.mpr hBelow.le)] at h
  exact h.congr fun i ↦ (idealFraction_densityDilationTemperature (hρ i) (T i)).symm

private structure TerminalMeshChoice where
  sites : ℕ
  cells : ℕ
  sites_pos : 0 < sites
  cells_pos : 0 < cells
  site : Fin 3 → Fin sites
  cell : Fin 3 → Fin cells

private def TerminalMeshChoice.admissible (c : TerminalMeshChoice) (L : SideLength) (R base t₀ : ℝ) : Prop :=
  let r := torusMeshWidth L c.sites
  let a := torusTerminalCubeWidth L c.sites c.cells (t₀ ^ (1 / 4 : ℝ))
  R ≤ r ∧ r ≤ base * R ∧ t₀ ^ 2 * r / 4 ≤ a ∧ 2 * a ≤ t₀ ^ 2 * r

private theorem exists_admissibleTerminalMeshChoice (L : SideLength) {R base t₀ : ℝ}
    (hR : 0 < R) (hL : 2 * R ≤ L.val) (hbase : 2 ≤ base) (ht₀ : 0 < t₀)
    (hTrimFit : t₀ ^ 2 / 2 ≤ 1 - 2 * t₀ ^ (1 / 4 : ℝ)) :
    ∃ c : TerminalMeshChoice, c.admissible L R base t₀ := by
  obtain ⟨m, hm, hlo, hhi⟩ := exists_torusMeshWidth_between L (a := 8 * R) (by positivity)
    (show 8 * R / 4 ≤ L.val by linarith only [hL])
  have hLo : R ≤ torusMeshWidth L m := by linarith only [hlo]
  have hHi : torusMeshWidth L m ≤ base * R := by
    have h := mul_le_mul_of_nonneg_right hbase hR.le
    linarith only [hhi, h]
  let r := torusMeshWidth L m
  have hr : 0 < r := hR.trans_le hLo
  let z := t₀ ^ 2 * r / 2
  have hz : 0 < z := by dsimp only [z]; positivity
  have hFit : z ≤ r * (1 - 2 * t₀ ^ (1 / 4 : ℝ)) := by
    dsimp only [z]
    nlinarith only [mul_le_mul_of_nonneg_right hTrimFit hr.le]
  obtain ⟨n, hn, ha₀, ha₁⟩ := exists_torusTerminalCubeWidth_between L m hz hFit
  refine ⟨⟨m, n, hm, hn, fun _ ↦ ⟨0, hm⟩, fun _ ↦ ⟨0, hn⟩⟩, hLo, hHi, ?_, ?_⟩
  · change t₀ ^ 2 * r / 4 ≤ _
    dsimp only [z] at ha₀
    linarith only [ha₀]
  · change _ ≤ t₀ ^ 2 * r
    dsimp only [z] at ha₁
    linarith only [ha₁]

set_option maxHeartbeats 1450000 in
/-- The warm population estimate holds simultaneously at every admissible
mesh width, subdivision, site, and cell in the ordered physical limit. -/
theorem eventually_canonicalWarmLongPopulationDeviation_all_meshes
    {σ : Type*} {large : Filter σ} (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (R : σ → ℝ) (hR₀ : ∀ s, 0 < R s) (hR : Tendsto R large atTop)
    {t₀ base : ℝ} (ht₀ : 0 < t₀) (hbase : 2 ≤ base) (hTrim : t₀ ^ (1 / 4 : ℝ) < 1 / 2)
    (hTrimFit : t₀ ^ 2 / 2 ≤ 1 - 2 * t₀ ^ (1 / 4 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in large, ∀ᶠ p in volumeThenDilute atTop ρ,
      let b := scaledBox (hρ p.1) p.2
      let u := v.densityDilation (hρ p.1)
      let τ := densityDilationTemperature (hρ p.1) (T p.1)
      let w := t₀ ^ (1 / 4 : ℝ)
      ∀ {m n : ℕ}, 0 < m → 0 < n →
        let r := torusMeshWidth b.side m
        let a := torusTerminalCubeWidth b.side m n w
        R s ≤ r → r ≤ base * R s → t₀ ^ 2 * r / 4 ≤ a → 2 * a ≤ t₀ ^ 2 * r →
        ∀ (site : Fin 3 → Fin m) (cell : Fin 3 → Fin n),
          let Q := torusTerminalCube b.side site w cell
          let P := MarkedSegment.halfPieces ⌊t₀ * r ^ 2 / scaledInverseTemperature (ρ p.1) (T p.1)⌋₊
          canonicalTerminalLongCountDeviation b u τ Q P (idealFraction 1 τ) < ε := by
  classical
  let F := volumeThenDilute atTop ρ
  let b (p : ℕ × Box) := scaledBox (hρ p.1) p.2
  let u (p : ℕ × Box) := v.densityDilation (hρ p.1)
  let τ (p : ℕ × Box) := densityDilationTemperature (hρ p.1) (T p.1)
  let w := t₀ ^ (1 / 4 : ℝ)
  let e := 1 - θ ^ (3 / 2 : ℝ)
  let valid (s : σ) (p : ℕ × Box) (c : TerminalMeshChoice) := c.admissible (b p).side (R s) base t₀
  let Q (p : ℕ × Box) (c : TerminalMeshChoice) := torusTerminalCube (b p).side c.site w c.cell
  let P (p : ℕ × Box) (c : TerminalMeshChoice) := MarkedSegment.halfPieces
    ⌊t₀ * (torusMeshWidth (b p).side c.sites) ^ 2 / scaledInverseTemperature (ρ p.1) (T p.1)⌋₊
  let good (p : ℕ × Box) (c : TerminalMeshChoice) :=
    canonicalTerminalLongCountDeviation (b p) (u p) (τ p) (Q p c) (P p c) e < ε / 2
  let fallback : TerminalMeshChoice := ⟨1, 1, by decide, by decide, fun _ ↦ 0, fun _ ↦ 0⟩
  let chosen (s : σ) (p : ℕ × Box) : TerminalMeshChoice :=
    if h : ∃ c, valid s p c ∧ ¬ good p c then h.choose
    else if h : ∃ c, valid s p c then h.choose else fallback
  have hChosen (s : σ) (p : ℕ × Box) (hV : ∃ c, valid s p c) : valid s p (chosen s p) := by
    by_cases h : ∃ c, valid s p c ∧ ¬ good p c
    · simpa only [chosen, dite_eq_left h] using h.choose_spec.1
    · simpa only [chosen, dite_eq_right h, dite_eq_left hV] using hV.choose_spec
  have hAll (s : σ) (p : ℕ × Box) (h : good p (chosen s p)) : ∀ c, valid s p c → good p c := by
    intro c hc
    by_contra hBad
    have hV : ∃ c, valid s p c ∧ ¬ good p c := ⟨c, hc, hBad⟩
    exact hV.choose_spec.2 (by simpa only [chosen, dite_eq_left hV] using h)
  have hSide := tendsto_scaledBox_side_volumeThenDilute atTop ρ hρ
  have hValid (s : σ) : ∀ᶠ p in F, valid s p (chosen s p) := by
    filter_upwards [hSide.eventually_ge_atTop (2 * R s)] with p hp
    exact hChosen s p (exists_admissibleTerminalMeshChoice (b p).side (hR₀ s) hp hbase ht₀ hTrimFit)
  have hSelected : ∀ᶠ s in large, ∀ᶠ p in F, good p (chosen s p) :=
    eventually_canonicalWarmLongPopulationDeviation_rounded_from_physical v ρ hρ hρ₀ T hθ hθ₁ hWarm
      (fun s i box ↦ (chosen s (i, box)).sites) (fun s i box ↦ (chosen s (i, box)).cells)
      (fun s i box ↦ (chosen s (i, box)).sites_pos) (fun s i box ↦ (chosen s (i, box)).cells_pos)
      (fun s i box ↦ (chosen s (i, box)).site) (fun s i box ↦ (chosen s (i, box)).cell)
      R hR₀ hR ht₀ (by linarith only [hbase]) hTrim hValid (ε / 2) (half_pos hε)
  have hFrac := tendsto_idealFraction_densityDilationTemperature_of_subcriticalWarm ρ T hρ hθ.le hθ₁ hWarm
  have hClose : ∀ᶠ i in atTop, |e - idealFraction 1 (densityDilationTemperature (hρ i) (T i))| < ε / 2 := by
    have h := (Metric.tendsto_nhds.mp hFrac (ε / 2) (half_pos hε))
    exact h.mono fun i hi ↦ by simpa only [Real.dist_eq, abs_sub_comm] using hi
  have hClose' : ∀ᶠ p in F, |e - idealFraction 1 (τ p)| < ε / 2 :=
    (eventually_volumeThenDilute ρ (p := fun p ↦ |e - idealFraction 1 (τ p)| < ε / 2)).2
      (hClose.mono fun _ hi ↦ Eventually.of_forall fun _ ↦ hi)
  have hZ := eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀
  filter_upwards [hSelected] with s hs
  filter_upwards [hs, hClose', hZ] with p hp hCloseP hZp
  intro b' u' τ' w' m n hm hn r a hLo hHi ha₀ ha₁ site cell Q' P'
  let c : TerminalMeshChoice := ⟨m, n, hm, hn, site, cell⟩
  have hGood := hAll s p hp c ⟨hLo, hHi, ha₀, ha₁⟩
  have hQ : MeasurableSet (Q p c) := measurableSet_torusTerminalCube (b p).side c.site w c.cell
  have hCompare := canonicalTerminalLongCountDeviation_le_add_targetDifference (b p) (u p) (τ p) hZp hQ
    (P p c) e (idealFraction 1 (τ p))
  change canonicalTerminalLongCountDeviation (b p) (u p) (τ p) (Q p c) (P p c) (idealFraction 1 (τ p)) < ε
  have hSum := add_lt_add hGood hCloseP
  rw [show ε / 2 + ε / 2 = ε by ring] at hSum
  exact hCompare.trans_lt hSum

/-- Population estimates at every terminal cell of every admissible
rounded hierarchy, with no restriction on either route depth. -/
def RoundedWarmTerminalPopulationAt (b : Box) (v : Interaction) (τ : Temperature)
    (β : ℝ) (base : ℕ) (nominal t₀ ε : ℝ) : Prop :=
  ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
    ∀ {n : ℕ}, 0 < n →
      let r := torusMeshWidth b.side mesh.siteCount
      let w := t₀ ^ (1 / 4 : ℝ)
      let a := torusTerminalCubeWidth b.side mesh.siteCount n w
      (t₀ ^ 2 * r / 4) ^ 3 ≤ a ^ 3 → 2 * a ≤ t₀ ^ 2 * r →
      ∀ (site : Fin 3 → Fin mesh.siteCount) (cell : Fin 3 → Fin n),
        let Q := torusTerminalCube b.side site w cell
        let P := MarkedSegment.halfPieces ⌊t₀ * r ^ 2 / β⌋₊
        canonicalTerminalLongCountDeviation b v τ Q P (idealFraction 1 τ) < ε

/-- Uniform terminal population estimates on the actual rounded meshes
in the order nominal scale, dilution, and thermodynamic volume. -/
theorem eventually_canonicalWarmLongPopulationDeviation_all_roundedMeshes
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) {t₀ ε : ℝ} (ht₀ : 0 < t₀)
    (hTrim : t₀ ^ (1 / 4 : ℝ) < 1 / 8) (hε : 0 < ε) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      RoundedWarmTerminalPopulationAt (scaledBox (hρ i) b) (v.densityDilation (hρ i))
        (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i)) base nominal t₀ ε := by
  let R (a : ℝ) := max 1 a
  have hR₀ (a : ℝ) : 0 < R a := one_pos.trans_le (le_max_left _ _)
  have hR : Tendsto R atTop atTop := tendsto_atTop.mpr fun a ↦
    (eventually_ge_atTop a).mono fun _ ha ↦ ha.trans (le_max_right _ _)
  have hSmall : t₀ ≤ 1 := by
    by_contra h
    have hOne := Real.rpow_le_rpow zero_le_one (le_of_lt (lt_of_not_ge h)) (by norm_num : 0 ≤ (1 / 4 : ℝ))
    rw [Real.one_rpow] at hOne
    linarith only [hOne, hTrim]
  have hTrimFit : t₀ ^ 2 / 2 ≤ 1 - 2 * t₀ ^ (1 / 4 : ℝ) := by
    have h : t₀ ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht₀.le hSmall 2
    linarith only [h, hTrim]
  have hHalf : t₀ ^ (1 / 4 : ℝ) < 1 / 2 := hTrim.trans (by norm_num)
  have hBaseReal : (2 : ℝ) ≤ (base : ℝ) := by exact_mod_cast hbase
  have hUniform := eventually_canonicalWarmLongPopulationDeviation_all_meshes v ρ T hρ hρ₀ hθ hθ₁ hWarm
    R hR₀ hR ht₀ hBaseReal hHalf hTrimFit hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), hUniform] with nominal hNominal hEvent
  let good (p : ℕ × Box) := RoundedWarmTerminalPopulationAt (scaledBox (hρ p.1) p.2)
    (v.densityDilation (hρ p.1)) (densityDilationTemperature (hρ p.1) (T p.1))
    (scaledInverseTemperature (ρ p.1) (T p.1)) base nominal t₀ ε
  refine (eventually_volumeThenDilute ρ (p := good)).1 ?_
  filter_upwards [hEvent] with p hp
  intro L mesh n hn r w a ha₀ ha₁ site cell
  have hBasePos : 0 < base := zero_lt_one.trans hbase
  have hm : 0 < mesh.siteCount := mesh.siteCount_pos hBasePos
  have hRound : r ∈ Ico nominal ((base : ℝ) * nominal) := by
    dsimp only [r]
    rw [mesh.torusMeshWidth_siteCount hBasePos]
    exact mesh.fineSide_mem
  have hNominalPos : 0 < nominal := one_pos.trans_le hNominal
  have hRPos : 0 < r := hNominalPos.trans_le hRound.1
  have hA : 0 ≤ a := (torusTerminalCubeWidth_pos _ hm hn hHalf).le
  have hScale : 0 ≤ t₀ ^ 2 * r / 4 := by positivity
  have ha : t₀ ^ 2 * r / 4 ≤ a :=
    (pow_le_pow_iff_left₀ hScale hA (by decide : (3 : ℕ) ≠ 0)).mp ha₀
  have hNom : R nominal = nominal := max_eq_right hNominal
  have hLo : R nominal ≤ r := by rw [hNom]; exact hRound.1
  have hHi : r ≤ (base : ℝ) * R nominal := by rw [hNom]; exact hRound.2.le
  exact hp hm hn hLo hHi ha ha₁ site cell

end
end BoseEinstein
