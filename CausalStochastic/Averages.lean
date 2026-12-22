import Mathlib

/-!
# Averages over the past

For a nonnegative kernel `a` the operator `pastAvg a h` maps `F` to
`h⁻¹ ∫_{t-h}^t a(t,s) F(s) ds`.  Its two-weight norm is controlled by a testing condition over
adjacent intervals of equal length, the input interval preceding the output interval.
-/

open MeasureTheory Set
open scoped ENNReal

namespace CausalStochastic

/-- The average of `a(t, ·) F` over the window `[t - h, t)`. -/
noncomputable def pastAvg (a : ℝ → ℝ → ℝ≥0∞) (h : ℝ) (F : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal h)⁻¹ * ∫⁻ s in Ico (t - h) t, a t s * F s

/-- The testing condition with constant `K` for the kernel `a`, output weight `w` and input weight
`σ`, over adjacent intervals of length at most `h`. -/
def KernelTest (r h : ℝ) (K : ℝ≥0∞) (a : ℝ → ℝ → ℝ≥0∞) (w σ : ℝ → ℝ≥0∞) : Prop :=
  ∀ c l : ℝ, 0 < l → l ≤ h →
    ∫⁻ t in Ico c (c + l),
        (∫⁻ s in Ico (c - l) c, a t s ^ r.conjExponent * σ s) ^ (r - 1) * w t ≤
      K * ENNReal.ofReal l ^ r

/-- Jensen's inequality for the power `r > 1` and a measure which need not be normalised. -/
theorem rpow_lintegral_le {α : Type*} [MeasurableSpace α] (ν : Measure α) {r : ℝ} (hr : 1 < r)
    {y : α → ℝ≥0∞} (hy : AEMeasurable y ν) :
    (∫⁻ x, y x ∂ν) ^ r ≤ ν univ ^ (r - 1) * ∫⁻ x, y x ^ r ∂ν := by
  have hpq := Real.HolderConjugate.conjExponent hr
  have hr0 : 0 < r := by linarith
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hy (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at H
  refine (ENNReal.rpow_le_rpow H hr0.le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hr0.ne', ENNReal.rpow_one, one_div_mul_eq_div, hpq.div_conj_eq_sub_one,
    mul_comm]

/-- Hölder's inequality on an interval, relative to the measure `σ ds`. -/
theorem rpow_setLIntegral_le {r : ℝ} (hr : 1 < r) (I : Set ℝ) {b f σ : ℝ → ℝ≥0∞}
    (hb : Measurable b) (hf : Measurable f) (hσ : Measurable σ) :
    (∫⁻ s in I, b s * (f s * σ s)) ^ r ≤
      (∫⁻ s in I, b s ^ r.conjExponent * σ s) ^ (r - 1) * ∫⁻ s in I, f s ^ r * σ s := by
  have hpq := Real.HolderConjugate.conjExponent hr
  have hr0 : 0 < r := by linarith
  set ν := (volume.restrict I).withDensity σ with hν
  have key : ∀ g : ℝ → ℝ≥0∞, Measurable g → ∫⁻ s, g s ∂ν = ∫⁻ s in I, g s * σ s := by
    intro g hg
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ hσ hg]
    exact lintegral_congr fun s => by simp only [Pi.mul_apply]; rw [mul_comm]
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hf.aemeasurable hb.aemeasurable
  have e1 : ∫⁻ s, (f * b) s ∂ν = ∫⁻ s in I, b s * (f s * σ s) := by
    rw [key _ (hf.mul hb)]
    exact lintegral_congr fun s => by simp only [Pi.mul_apply]; ring
  rw [e1, key _ (hf.pow_const r), key _ (hb.pow_const _)] at H
  refine (ENNReal.rpow_le_rpow H hr0.le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hr0.ne', ENNReal.rpow_one, one_div_mul_eq_div, hpq.div_conj_eq_sub_one,
    mul_comm]

/-- The cell of the grid of mesh `l` which precedes the cell containing `t`. -/
noncomputable def prevCell (l t : ℝ) : Set ℝ := Ico ((⌊t / l⌋ - 1 : ℤ) * l) (⌊t / l⌋ * l)

/-- Every `s ∈ [t - h, t)` lies, for some dyadic fraction `h / 2^j` of `h`, in the cell preceding
the cell of `t`. -/
theorem exists_mem_prevCell {h s t : ℝ} (hh : 0 < h) (hs : s ∈ Ico (t - h) t) :
    ∃ j : ℕ, s ∈ prevCell (h / 2 ^ j) t := by
  classical
  have hl : ∀ j : ℕ, 0 < h / 2 ^ j := fun j => by positivity
  have hex : ∃ j : ℕ, ⌊s / (h / 2 ^ j)⌋ < ⌊t / (h / 2 ^ j)⌋ := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (h / (t - s)) (one_lt_two)
    have hts : 0 < t - s := by linarith [hs.2]
    have hj' : h / 2 ^ j < t - s := by
      rw [div_lt_iff₀ hts] at hj
      rw [div_lt_iff₀ (by positivity)]; linarith
    refine ⟨j, Int.floor_lt.2 ?_⟩
    have h1 : t / (h / 2 ^ j) < ⌊t / (h / 2 ^ j)⌋ + 1 := Int.lt_floor_add_one _
    have h2 : s / (h / 2 ^ j) + 1 < t / (h / 2 ^ j) := by
      rw [div_add_one (hl j).ne', div_lt_div_iff_of_pos_right (hl j)]; linarith
    linarith
  have hj := Nat.find_spec hex
  set j := Nat.find hex with hjdef
  have hle : ⌊t / (h / 2 ^ j)⌋ ≤ ⌊s / (h / 2 ^ j)⌋ + 1 := by
    rcases hj0 : j with _ | i
    · rw [← Int.floor_add_one]
      refine Int.floor_le_floor ?_
      rw [div_add_one (hl 0).ne', div_le_div_iff_of_pos_right (hl 0)]
      simp only [pow_zero, div_one]; linarith [hs.1]
    · have hi : ¬ ⌊s / (h / 2 ^ i)⌋ < ⌊t / (h / 2 ^ i)⌋ :=
        Nat.find_min hex (by omega)
      push Not at hi
      have e : ∀ x : ℝ, x / (h / 2 ^ (i + 1)) = 2 * (x / (h / 2 ^ i)) := by
        intro x; field_simp; ring
      rw [e, e]
      set m := ⌊s / (h / 2 ^ i)⌋
      have h1 : (m : ℝ) ≤ s / (h / 2 ^ i) := Int.floor_le _
      have h2 : t / (h / 2 ^ i) < m + 1 :=
        (Int.lt_floor_add_one _).trans_le (by
          have : (⌊t / (h / 2 ^ i)⌋ : ℝ) ≤ m := by exact_mod_cast hi
          linarith)
      have h3 : 2 * m ≤ ⌊2 * (s / (h / 2 ^ i))⌋ := Int.le_floor.2 (by push_cast; linarith)
      have h4 : ⌊2 * (t / (h / 2 ^ i))⌋ < 2 * m + 2 := Int.floor_lt.2 (by push_cast; linarith)
      omega
  have heq : ⌊t / (h / 2 ^ j)⌋ - 1 = ⌊s / (h / 2 ^ j)⌋ := by omega
  refine ⟨j, ?_, ?_⟩
  · rw [heq, ← le_div_iff₀ (hl j)]; exact Int.floor_le _
  · rw [← div_lt_iff₀ (hl j)]
    have h1 := Int.lt_floor_add_one (s / (h / 2 ^ j))
    have h2 : (⌊t / (h / 2 ^ j)⌋ : ℝ) = ⌊s / (h / 2 ^ j)⌋ + 1 := by
      rw [← heq]; push_cast; ring
    rw [h2]; exact h1

/-- The part of the kernel operator which only sees the preceding cell of mesh `l`. -/
noncomputable def cellOp (a : ℝ → ℝ → ℝ≥0∞) (l : ℝ) (F : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in prevCell l t, a t s * F s

theorem measurable_cellOp {a : ℝ → ℝ → ℝ≥0∞} (ha : Measurable (Function.uncurry a)) (l : ℝ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) : Measurable (cellOp a l F) := by
  have hset : MeasurableSet {q : ℝ × ℝ | q.2 ∈ prevCell l q.1} := by
    have h1 : Measurable fun q : ℝ × ℝ => (⌊q.1 / l⌋ : ℤ) :=
      Int.measurable_floor.comp (measurable_fst.div_const l)
    have h2 : Measurable fun q : ℝ × ℝ => ((⌊q.1 / l⌋ : ℤ) : ℝ) * l :=
      ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp h1).mul_const l
    have h3 : Measurable fun q : ℝ × ℝ => ((⌊q.1 / l⌋ - 1 : ℤ) : ℝ) * l :=
      ((measurable_from_top (f := fun n : ℤ => ((n - 1 : ℤ) : ℝ))).comp h1).mul_const l
    exact (measurableSet_le h3 measurable_snd).inter (measurableSet_lt measurable_snd h2)
  have hG : Measurable ({q : ℝ × ℝ | q.2 ∈ prevCell l q.1}.indicator
      fun q => a q.1 q.2 * F q.2) :=
    (ha.mul (hF.comp measurable_snd)).indicator hset
  have h4 := hG.lintegral_prod_right' (ν := volume)
  have e : cellOp a l F = fun t => ∫⁻ s, {q : ℝ × ℝ | q.2 ∈ prevCell l q.1}.indicator
      (fun q => a q.1 q.2 * F q.2) (t, s) := by
    funext t
    unfold cellOp
    rw [← lintegral_indicator (show MeasurableSet (prevCell l t) from measurableSet_Ico)]
    rfl
  rw [e]
  exact h4

theorem iUnion_cells {l : ℝ} (hl : 0 < l) : ⋃ n : ℤ, Ico ((n : ℝ) * l) ((n + 1 : ℤ) * l) = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨⌊x / l⌋, ?_, ?_⟩
  · rw [← le_div_iff₀ hl]; exact Int.floor_le _
  · rw [← div_lt_iff₀ hl]; push_cast; exact Int.lt_floor_add_one _

theorem floor_eq_of_mem_cell {l t : ℝ} (hl : 0 < l) {n : ℤ}
    (ht : t ∈ Ico ((n : ℝ) * l) ((n + 1 : ℤ) * l)) : ⌊t / l⌋ = n := by
  rw [Int.floor_eq_iff]
  refine ⟨(le_div_iff₀ hl).2 ht.1, (div_lt_iff₀ hl).2 ?_⟩
  have := ht.2; push_cast at this; exact this

theorem lintegral_eq_tsum_cells {l : ℝ} (hl : 0 < l) (G : ℝ → ℝ≥0∞) :
    ∫⁻ t, G t = ∑' n : ℤ, ∫⁻ t in Ico ((n : ℝ) * l) ((n + 1 : ℤ) * l), G t := by
  rw [← lintegral_iUnion (fun _ => measurableSet_Ico) ?_, iUnion_cells hl, setLIntegral_univ]
  intro m n hmn
  refine Set.disjoint_left.2 fun x hm hn => hmn ?_
  rw [← floor_eq_of_mem_cell hl hm, ← floor_eq_of_mem_cell hl hn]

/-- The two-weight estimate on a single grid. -/
theorem cellOp_bound {r h l : ℝ} (hr : 1 < r) (hl : 0 < l) (hlh : l ≤ h) {K : ℝ≥0∞}
    {a : ℝ → ℝ → ℝ≥0∞} {w σ f : ℝ → ℝ≥0∞} (ha : Measurable (Function.uncurry a))
    (hw : Measurable w) (hσ : Measurable σ) (hf : Measurable f) (H : KernelTest r h K a w σ) :
    ∫⁻ t, cellOp a l (fun s => f s * σ s) t ^ r * w t ≤
      K * ENNReal.ofReal l ^ r * ∫⁻ s, f s ^ r * σ s := by
  rw [lintegral_eq_tsum_cells hl, lintegral_eq_tsum_cells hl (fun s => f s ^ r * σ s),
    ← (Equiv.subRight (1 : ℤ)).tsum_eq (fun n : ℤ => ∫⁻ t in Ico ((n : ℝ) * l) ((n + 1 : ℤ) * l),
      f t ^ r * σ t), ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]
  set N := ∫⁻ s in Ico (((n - 1 : ℤ) : ℝ) * l) ((n : ℝ) * l), f s ^ r * σ s with hN
  have e1 : ((n - 1 : ℤ) : ℝ) * l = (n : ℝ) * l - l := by push_cast; ring
  have e2 : ((n + 1 : ℤ) : ℝ) * l = (n : ℝ) * l + l := by push_cast; ring
  have hmeas : Measurable fun t => (∫⁻ s in Ico ((n : ℝ) * l - l) ((n : ℝ) * l),
      a t s ^ r.conjExponent * σ s) ^ (r - 1) * w t := by
    refine Measurable.mul (Measurable.pow_const ?_ _) hw
    exact Measurable.lintegral_prod_right' (ν := volume.restrict _)
      (f := fun q : ℝ × ℝ => a q.1 q.2 ^ r.conjExponent * σ q.2)
      ((ha.pow_const _).mul (hσ.comp measurable_snd))
  calc ∫⁻ t in Ico ((n : ℝ) * l) ((n + 1 : ℤ) * l),
        cellOp a l (fun s => f s * σ s) t ^ r * w t
      ≤ ∫⁻ t in Ico ((n : ℝ) * l) ((n + 1 : ℤ) * l), ((∫⁻ s in Ico ((n : ℝ) * l - l) ((n : ℝ) * l),
          a t s ^ r.conjExponent * σ s) ^ (r - 1) * w t) * N := by
        refine setLIntegral_mono' measurableSet_Ico fun t ht => ?_
        have hcell : prevCell l t = Ico (((n - 1 : ℤ) : ℝ) * l) ((n : ℝ) * l) := by
          unfold prevCell; rw [floor_eq_of_mem_cell hl ht]
        unfold cellOp
        rw [hcell]
        have := rpow_setLIntegral_le (b := a t) hr (Ico (((n - 1 : ℤ) : ℝ) * l) ((n : ℝ) * l))
          (ha.comp measurable_prodMk_left : Measurable (a t)) hf hσ
        refine (mul_le_mul_left this (w t)).trans (le_of_eq ?_)
        rw [← hN, e1]; ring
    _ = (∫⁻ t in Ico ((n : ℝ) * l) ((n : ℝ) * l + l), (∫⁻ s in Ico ((n : ℝ) * l - l) ((n : ℝ) * l),
          a t s ^ r.conjExponent * σ s) ^ (r - 1) * w t) * N := by
        rw [lintegral_mul_const _ hmeas, e2]
    _ ≤ K * ENNReal.ofReal l ^ r * N := mul_le_mul_left (H _ _ hl hlh) _

/-- The probability-type measure `∑ 2^{-j} δ_j` on `ℕ`. -/
noncomputable def geomMeasure : Measure ℕ :=
  Measure.sum fun j => ((2 : ℝ≥0∞)⁻¹) ^ j • Measure.dirac j

theorem lintegral_geomMeasure (y : ℕ → ℝ≥0∞) :
    ∫⁻ j, y j ∂geomMeasure = ∑' j, ((2 : ℝ≥0∞)⁻¹) ^ j * y j := by
  unfold geomMeasure
  rw [lintegral_sum_measure]
  exact tsum_congr fun j => by rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

theorem tsum_half_pow : ∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ j = 2 := by
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

theorem geomMeasure_univ : geomMeasure univ = 2 := by
  rw [← lintegral_one, lintegral_geomMeasure]; simp

/-- **The testing theorem for causal averages.** -/
theorem pastAvg_bound {r h : ℝ} (hr : 1 < r) (hh : 0 < h) {K : ℝ≥0∞}
    {a : ℝ → ℝ → ℝ≥0∞} {w σ f : ℝ → ℝ≥0∞} (ha : Measurable (Function.uncurry a))
    (hw : Measurable w) (hσ : Measurable σ) (hf : Measurable f) (H : KernelTest r h K a w σ) :
    ∫⁻ t, pastAvg a h (fun s => f s * σ s) t ^ r * w t ≤ 2 ^ r * K * ∫⁻ s, f s ^ r * σ s := by
  have hr0 : 0 < r := by linarith
  set F := fun s => f s * σ s with hF
  have hFm : Measurable F := hf.mul hσ
  set N := ∫⁻ s, f s ^ r * σ s
  have hH0 : ENNReal.ofReal h ≠ 0 := by simpa using hh
  have hHt : ENNReal.ofReal h ≠ ⊤ := ENNReal.ofReal_ne_top
  have two0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have twot : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hhalf : ∀ j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ j * 2 ^ j = 1 := fun j => by
    rw [← mul_pow, ENNReal.inv_mul_cancel two0 twot, one_pow]
  -- pointwise estimate
  have hpt : ∀ t, pastAvg a h F t ^ r ≤ (ENNReal.ofReal h)⁻¹ ^ r *
      (2 ^ (r - 1) * ∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ j *
        (((2 : ℝ≥0∞) ^ j) ^ r * cellOp a (h / 2 ^ j) F t ^ r)) := by
    intro t
    unfold pastAvg
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
    refine mul_le_mul_right ?_ _
    have h1 : ∫⁻ s in Ico (t - h) t, a t s * F s ≤ ∑' j : ℕ, cellOp a (h / 2 ^ j) F t :=
      (lintegral_mono_set fun s hs => mem_iUnion.2 (exists_mem_prevCell hh hs)).trans
        (lintegral_iUnion_le _ _)
    have h2 : ∑' j : ℕ, cellOp a (h / 2 ^ j) F t =
        ∫⁻ j, (2 : ℝ≥0∞) ^ j * cellOp a (h / 2 ^ j) F t ∂geomMeasure := by
      rw [lintegral_geomMeasure]
      exact tsum_congr fun j => by rw [← mul_assoc, hhalf, one_mul]
    refine (ENNReal.rpow_le_rpow (h1.trans h2.le) hr0.le).trans ?_
    refine (rpow_lintegral_le geomMeasure hr (measurable_from_top).aemeasurable).trans
      (le_of_eq ?_)
    rw [geomMeasure_univ, lintegral_geomMeasure]
    congr 1
    exact tsum_congr fun j => by rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
  have hcm : ∀ j : ℕ, Measurable fun t => cellOp a (h / 2 ^ j) F t ^ r * w t := fun j =>
    ((measurable_cellOp ha _ hFm).pow_const r).mul hw
  calc ∫⁻ t, pastAvg a h F t ^ r * w t
      ≤ ∫⁻ t, ∑' j : ℕ, ((ENNReal.ofReal h)⁻¹ ^ r * 2 ^ (r - 1) * ((2 : ℝ≥0∞)⁻¹) ^ j *
          ((2 : ℝ≥0∞) ^ j) ^ r) * (cellOp a (h / 2 ^ j) F t ^ r * w t) := by
        refine lintegral_mono fun t => (mul_le_mul_left (hpt t) (w t)).trans (le_of_eq ?_)
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun j => by ring
    _ = ∑' j : ℕ, ((ENNReal.ofReal h)⁻¹ ^ r * 2 ^ (r - 1) * ((2 : ℝ≥0∞)⁻¹) ^ j *
          ((2 : ℝ≥0∞) ^ j) ^ r) * ∫⁻ t, cellOp a (h / 2 ^ j) F t ^ r * w t := by
        rw [lintegral_tsum fun j => ((hcm j).const_mul _).aemeasurable]
        exact tsum_congr fun j => lintegral_const_mul _ (hcm j)
    _ ≤ ∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ j * (2 ^ (r - 1) * K * N) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        have hle : h / 2 ^ j ≤ h := div_le_self hh.le (one_le_pow₀ (by norm_num))
        refine (mul_le_mul_right
          (cellOp_bound hr (by positivity) hle ha hw hσ hf H) _).trans (le_of_eq ?_)
        have e : ((2 : ℝ≥0∞) ^ j) ^ r * ENNReal.ofReal (h / 2 ^ j) ^ r = ENNReal.ofReal h ^ r := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
          congr 1
          have : (2 : ℝ≥0∞) ^ j = ENNReal.ofReal (2 ^ j) := by
            rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
          rw [this, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
        have e' : (ENNReal.ofReal h)⁻¹ ^ r * ENNReal.ofReal h ^ r = 1 := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.inv_mul_cancel hH0 hHt,
            ENNReal.one_rpow]
        calc _ = ((ENNReal.ofReal h)⁻¹ ^ r * (((2 : ℝ≥0∞) ^ j) ^ r *
              ENNReal.ofReal (h / 2 ^ j) ^ r)) * (((2 : ℝ≥0∞)⁻¹) ^ j * (2 ^ (r - 1) * K * N)) := by
              ring
          _ = _ := by rw [e, e', one_mul]
    _ = 2 ^ r * K * N := by
        rw [ENNReal.tsum_mul_right, tsum_half_pow]
        have : (2 : ℝ≥0∞) ^ r = 2 * 2 ^ (r - 1) := by
          nth_rewrite 2 [← ENNReal.rpow_one 2]
          rw [← ENNReal.rpow_add _ _ two0 twot]; congr 1; ring
        rw [this]; ring

end CausalStochastic
