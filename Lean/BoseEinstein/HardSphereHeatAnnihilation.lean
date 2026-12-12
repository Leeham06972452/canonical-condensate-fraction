import BoseEinstein.HardSphereBathAnnihilation
import BoseEinstein.TorusCellEnvelope
import BoseEinstein.TorusUniformMesh
import BoseEinstein.CycleHeatDecay

/-!
# Uniform hard-sphere annihilation for heat packets

The integral over a torus is the sum over its half-open mesh cells.
Hard-core exclusion removes the particle-number factor on each cell.
The exponential heat-kernel bounds make the sum independent of volume.
-/

namespace BoseEinstein

open MeasureTheory Set Filter Function
open scoped ENNReal ComplexConjugate

noncomputable section

set_option maxHeartbeats 800000 in
private theorem hardSphereBathAnnihilation_apply_eq_sum (b : Box) (m : ℕ) (root : Fin (m + 1))
    {a : ℝ} (f : Lp ℂ 2 (volume : Measure (Torus b.side))) (ψ : HardSphereL2 (b.withParticles (m + 1)) a)
    {I : Type*} [Fintype I] (Q : I → Set (Torus b.side)) (hQ : ∀ i, MeasurableSet (Q i))
    (hSep : Pairwise (Disjoint on Q)) (hCover : ⋃ i, Q i = univ) :
    hardSphereBathAnnihilation b m root a f MeasurableSet.univ ψ =
      ∑ i, hardSphereBathAnnihilation b m root a f (hQ i) ψ := by
  let μ := (volume : Measure (Torus b.side))
  let ν := (volume : Measure (Configuration (b.withParticles m)))
  let merge := mergeSingletonBath b m root
  let hMerge := measurePreserving_mergeSingletonBath b m root
  let g : Lp ℂ 2 (μ.prod ν) := Lp.compMeasurePreserving merge hMerge ψ.val.val
  let F (Y : Configuration (b.withParticles m)) (x : Torus b.side) :=
    conj (f x) * ψ.val.val (merge (x, Y))
  let c : ℂ := Real.sqrt ((m + 1 : ℕ) : ℝ)
  have hG : g =ᵐ[μ.prod ν] ψ.val.val ∘ merge := Lp.coeFn_compMeasurePreserving ψ.val.val hMerge
  have hSwap : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have hFib : ∀ᵐ Y ∂ν, ∀ᵐ x ∂μ, g (x, Y) = ψ.val.val (merge (x, Y)) :=
    Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae hG)
  have hInt : ∀ᵐ Y ∂ν, Integrable (F Y) μ := by
    filter_upwards [hFib, integrable_partialInnerProductIntegrand_slice f g] with Y hY hg
    exact hg.congr (hY.mono (fun x hx ↦ congrArg (conj (f x) * ·) hx))
  let P (i : I) := hardSphereBathAnnihilation b m root a f (hQ i) ψ
  let W := hardSphereBathAnnihilation b m root a f MeasurableSet.univ ψ
  let P₀ (i : I) : ConfigurationL2 (b.withParticles m) := (P i).val.val
  have hW : W.val.val =ᵐ[ν] fun Y ↦ c * ∫ x in univ, F Y x ∂μ :=
    hardSphereBathAnnihilation_ae b m root f MeasurableSet.univ ψ
  have hP : ∀ᵐ Y ∂ν, ∀ i, P₀ i Y = c * ∫ x in Q i, F Y x ∂μ :=
    ae_all_iff.mpr (fun i ↦ hardSphereBathAnnihilation_ae b m root f (hQ i) ψ)
  change W = ∑ i, P i
  apply Subtype.ext
  apply Subtype.ext
  have hSum : (∑ i, P i).val.val = ∑ i, P₀ i := by
    let incl := (bosonicSubmodule (b.withParticles m)).subtype.comp
      (hardSphereSubmodule (b.withParticles m) a).subtype
    exact map_sum incl P Finset.univ
  rw [hSum]
  apply Lp.ext
  filter_upwards [hW, hP, hInt, Lp.coeFn_finsetSum Finset.univ P₀] with Y hY hPY hFY hEval
  rw [Finset.sum_apply] at hEval
  rw [hY, hEval, ← hCover, integral_iUnion_fintype hQ hSep (fun _ ↦ hFY.integrableOn), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ (hPY i).symm)

set_option maxHeartbeats 900000 in
/-- A heat-like envelope bounds the operator norm independently of the
number of particles and of the box side. -/
theorem exists_uniform_norm_hardSphereBathAnnihilation_le {a c C : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 < M ∧ ∀ (b : Box), a / 4 ≤ b.side.val → ∀ (m : ℕ) (root : Fin (m + 1))
      (x : Torus b.side) (f : Lp ℂ 2 (volume : Measure (Torus b.side))),
      (∀ᵐ y ∂(volume : Measure (Torus b.side)), ‖f y‖ ≤ C * Real.exp (-c * torusDistance b.side x y)) →
      ContinuousLinearMap.opNorm (σ₁₂ := RingHom.id ℂ) (E := HardSphereL2 (b.withParticles (m + 1)) a)
        (F := HardSphereL2 (b.withParticles m) a)
        (hardSphereBathAnnihilation b m root a f MeasurableSet.univ) ≤ M := by
  let v := (a / 8) ^ 3
  have hv : 0 < v := by dsimp only [v]; positivity
  obtain ⟨M, hM, hLocal⟩ := exists_uniform_sum_norm_cellTestWave_le (a := a) hc hC hv
  refine ⟨M + 1, by linarith, ?_⟩
  intro b hb m root x f hEnv
  obtain ⟨n, hn, hLo, hHi⟩ := exists_torusMeshWidth_between b.side ha hb
  let B := b.withParticles (m + 1)
  let Q : (Fin 3 → Fin n) → Set (Torus b.side) := torusMeshCell b.side
  have hQ (i : Fin 3 → Fin n) : MeasurableSet (Q i) := measurableSet_torusMeshCell b.side i
  have hSep : Pairwise (Disjoint on Q) := pairwise_disjoint_torusMeshCell b.side hn
  have hCover : ⋃ i, Q i = univ := Set.eq_univ_of_forall fun y ↦
    Set.mem_iUnion.mpr (exists_mem_torusMeshCell b.side hn y)
  have hDiam (i : Fin 3 → Fin n) (y : Torus b.side) (hy : y ∈ Q i) (z : Torus b.side) (hz : z ∈ Q i) :
      torusDistance b.side y z ≤ a := (torusDistance_le_of_mem_torusMeshCell b.side hn i hy hz).trans
        (by linarith)
  have hVol (i : Fin 3 → Fin n) : v ≤ ((volume : Measure (Torus b.side)) (Q i)).toReal := by
    change v ≤ ((volume : Measure (Torus b.side)) (torusMeshCell b.side i)).toReal
    have hWidth : 0 ≤ torusMeshWidth b.side n := (by positivity : 0 ≤ a / 8).trans hLo
    rw [volume_torusMeshCell b.side hn, ENNReal.toReal_ofReal (pow_nonneg hWidth 3)]
    exact pow_le_pow_left₀ (by positivity : 0 ≤ a / 8) hLo 3
  have hBound := hLocal B x f Q hQ hSep hDiam hVol hEnv
  apply ContinuousLinearMap.opNorm_le_bound (σ₁₂ := RingHom.id ℂ) (E := HardSphereL2 (b.withParticles (m + 1)) a)
    (F := HardSphereL2 (b.withParticles m) a) _ (by linarith)
  intro ψ
  rw [hardSphereBathAnnihilation_apply_eq_sum b m root f ψ Q hQ hSep hCover]
  calc
    _ ≤ ∑ i, ‖hardSphereBathAnnihilation b m root a f (hQ i) ψ‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖cellTestWave B f (hQ i)‖ * ‖ψ‖ :=
      Finset.sum_le_sum (fun i _ ↦ norm_hardSphereBathAnnihilation_apply_le b m root f (hQ i) (hDiam i) ψ)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hBound.trans (by linarith)) (norm_nonneg ψ)

set_option maxHeartbeats 800000 in
private theorem exists_freeHeatPacket_envelope {t : ℝ} (ht : 0 < t) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (L : SideLength), 1 ≤ L.val → ∀ x y : Torus L,
      (freeTorusHeatKernel L t x y).toReal ≤ C * Real.exp (-c * torusDistance L x y) := by
  obtain ⟨C, c, q, hC, hc, hq, _, hEnv⟩ :=
    exists_cycleHeat_exponential_envelope ht (show 0 < (1 / 2 : ℝ) by norm_num) (by norm_num)
  refine ⟨2 * (C * q), c, by positivity, hc, ?_⟩
  intro L hL x y
  have h := hEnv L hL 1 Nat.one_pos x y
  simp only [Nat.cast_one, one_mul, pow_one] at h
  have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ C * q * Real.exp (-c * torusDistance L x y))] at hR
  linarith

set_option maxHeartbeats 800000 in
private theorem memLp_freeHeatPacket (L : SideLength) {t : ℝ} (ht : 0 < t) (hL : 1 ≤ L.val) (x : Torus L) :
    MemLp (fun y ↦ ((freeTorusHeatKernel L t x y).toReal : ℂ)) 2 (volume : Measure (Torus L)) := by
  obtain ⟨C, c, hC, hc, hEnv⟩ := exists_freeHeatPacket_envelope ht
  let K (p : Torus L × Torus L) := freeTorusHeatKernel L t p.1 p.2
  have hK : Measurable K := measurable_freeTorusHeatKernel L t
  have hPair : Measurable (fun y : Torus L ↦ (x, y)) := measurable_const.prodMk measurable_id
  have hMeas := Complex.continuous_ofReal.measurable.comp (hK.comp hPair).ennreal_toReal
  apply MemLp.of_bound hMeas.aestronglyMeasurable C
  apply Eventually.of_forall
  intro y
  change ‖((freeTorusHeatKernel L t x y).toReal : ℂ)‖ ≤ C
  rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (hEnv L hL x y).trans (mul_le_of_le_one_right hC.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _))))

/-- The one-particle heat wave appearing on a free buffer. -/
def freeHeatPacket (L : SideLength) {t : ℝ} (ht : 0 < t) (hL : 1 ≤ L.val) (x : Torus L) :
    Lp ℂ 2 (volume : Measure (Torus L)) :=
  (memLp_freeHeatPacket L ht hL x).toLp (fun y ↦ ((freeTorusHeatKernel L t x y).toReal : ℂ))

theorem freeHeatPacket_ae (L : SideLength) {t : ℝ} (ht : 0 < t) (hL : 1 ≤ L.val) (x : Torus L) :
    freeHeatPacket L ht hL x =ᵐ[volume] fun y ↦ ((freeTorusHeatKernel L t x y).toReal : ℂ) :=
  (memLp_freeHeatPacket L ht hL x).coeFn_toLp

set_option maxHeartbeats 900000 in
/-- Removal against a fixed-time heat packet has a bounded norm on every
hard-sphere sector of every sufficiently large box. -/
theorem exists_uniform_norm_hardSphereHeatAnnihilation_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∃ M : ℝ, 0 < M ∧ ∀ (b : Box), a / 4 ≤ b.side.val → ∀ (hL : 1 ≤ b.side.val)
      (m : ℕ) (root : Fin (m + 1)) (x : Torus b.side),
      ContinuousLinearMap.opNorm (σ₁₂ := RingHom.id ℂ) (E := HardSphereL2 (b.withParticles (m + 1)) a)
        (F := HardSphereL2 (b.withParticles m) a)
        (hardSphereBathAnnihilation b m root a (freeHeatPacket b.side ht hL x) MeasurableSet.univ) ≤ M := by
  obtain ⟨C, c, hC, hc, hEnv⟩ := exists_freeHeatPacket_envelope ht
  obtain ⟨M, hM, h⟩ := exists_uniform_norm_hardSphereBathAnnihilation_le ha hc hC.le
  refine ⟨M, hM, ?_⟩
  intro b hb hL m root x
  apply h b hb m root x
  filter_upwards [freeHeatPacket_ae b.side ht hL x] with y hy
  rw [hy, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact hEnv b.side hL x y

end
end BoseEinstein
