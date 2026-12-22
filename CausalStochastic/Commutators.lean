import CausalStochastic.Modes

/-!
# Commutators in time

For a function `b` of time the kernel `|b(t) - b(s)|^m` governs the second moment of the iterated
commutators of a stochastic convolution with multiplication by `b`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace CausalStochastic

/-- The oscillation kernel `|b(t) - b(s)|^m`. -/
noncomputable def osc (b : ℝ → ℝ) (m : ℝ) (t s : ℝ) : ℝ≥0∞ := ENNReal.ofReal |b t - b s| ^ m

theorem measurable_osc {b : ℝ → ℝ} (hb : Measurable b) (m : ℝ) :
    Measurable (Function.uncurry (osc b m)) := by
  have h : Measurable fun q : ℝ × ℝ => ENNReal.ofReal |b q.1 - b q.2| :=
    ENNReal.measurable_ofReal.comp
      ((hb.comp measurable_fst).sub (hb.comp measurable_snd)).norm
  exact h.pow_const m

/-- A kernel bounded by `A` at distances less than `2h` satisfies the testing condition. -/
theorem OneSided.kernelTest_of_le {r h : ℝ} (hr : 1 < r) {K A : ℝ≥0∞} {a : ℝ → ℝ → ℝ≥0∞}
    {w σ : ℝ → ℝ≥0∞} (hw : Measurable w) (hσ : Measurable σ) (H : OneSided r K w σ)
    (hA : ∀ t s, s < t → t - s < 2 * h → a t s ≤ A) : KernelTest r h (A ^ r * K) a w σ := by
  intro c l hl hlh
  have hpq := Real.HolderConjugate.conjExponent hr
  have hr1 : 0 < r - 1 := by linarith
  have he : r.conjExponent * (r - 1) = r := by rw [mul_comm]; exact hpq.sub_one_mul_conj
  calc ∫⁻ t in Ico c (c + l),
        (∫⁻ s in Ico (c - l) c, a t s ^ r.conjExponent * σ s) ^ (r - 1) * w t
      ≤ ∫⁻ t in Ico c (c + l), A ^ r * (∫⁻ s in Ico (c - l) c, σ s) ^ (r - 1) * w t := by
        refine setLIntegral_mono' measurableSet_Ico fun t ht => mul_le_mul_left ?_ _
        have h1 : ∫⁻ s in Ico (c - l) c, a t s ^ r.conjExponent * σ s ≤
            A ^ r.conjExponent * ∫⁻ s in Ico (c - l) c, σ s := by
          rw [← lintegral_const_mul _ hσ]
          refine setLIntegral_mono' measurableSet_Ico fun s hs => mul_le_mul_left
            (ENNReal.rpow_le_rpow (hA t s (hs.2.trans_le ht.1) ?_) hpq.symm.nonneg) _
          linarith [hs.1, ht.2]
        refine (ENNReal.rpow_le_rpow h1 hr1.le).trans (le_of_eq ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr1.le, ← ENNReal.rpow_mul, he]
    _ = A ^ r * ((∫⁻ t in Ico c (c + l), w t) * (∫⁻ s in Ico (c - l) c, σ s) ^ (r - 1)) := by
        rw [lintegral_const_mul _ hw]; ring
    _ ≤ A ^ r * K * ENNReal.ofReal l ^ r := by
        rw [mul_assoc]; exact mul_le_mul_right (H c l hl) _

/-- **Two-weight commutator estimate** under the oscillation testing condition. -/
theorem commutator_bound {r lam m : ℝ} (hr : 1 < r) (hl : 0 < lam) {K : ℝ≥0∞} {b : ℝ → ℝ}
    {w σ f : ℝ → ℝ≥0∞} (hb : Measurable b) (hw : Measurable w) (hσ : Measurable σ)
    (hf : Measurable f) (H : ∀ h : ℝ, 0 < h → KernelTest r h K (osc b m) w σ) :
    ∫⁻ t, expMode (osc b m) lam (fun s => f s * σ s) t ^ r * w t ≤
      2 ^ r * K * ∫⁻ s, f s ^ r * σ s :=
  expMode_kernel_bound hr hl (measurable_osc hb m) hw hσ hf H

/-- For a Hölder function `b` the commutator with a causal average of window `h` gains the factor
`(L (2h)^β)^m`. -/
theorem commutator_holder {r h m L β : ℝ} (hr : 1 < r) (hh : 0 < h) (hm : 0 ≤ m) (hL : 0 ≤ L)
    (hβ : 0 ≤ β) {K : ℝ≥0∞} {b : ℝ → ℝ} {w σ f : ℝ → ℝ≥0∞} (hb : Measurable b)
    (hw : Measurable w) (hσ : Measurable σ) (hf : Measurable f) (H : OneSided r K w σ)
    (hhol : ∀ t s, |b t - b s| ≤ L * |t - s| ^ β) :
    ∫⁻ t, pastAvg (osc b m) h (fun s => f s * σ s) t ^ r * w t ≤
      2 ^ r * ((ENNReal.ofReal (L * (2 * h) ^ β) ^ m) ^ r * K) * ∫⁻ s, f s ^ r * σ s := by
  refine pastAvg_bound hr hh (measurable_osc hb m) hw hσ hf
    (H.kernelTest_of_le hr hw hσ fun t s hst hts => ?_)
  refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ((hhol t s).trans ?_)) hm
  rw [abs_of_pos (sub_pos.2 hst)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hts.le hβ) hL

/-- **Necessary oscillation test.**  A uniform bound for the averages with kernel `a` controls the
first-order oscillation over adjacent intervals. -/
theorem oscillation_of_pastAvg_bound {r : ℝ} (hr : 1 < r) {C : ℝ≥0∞} {a : ℝ → ℝ → ℝ≥0∞}
    {w σ : ℝ → ℝ≥0∞}
    (H : ∀ h : ℝ, 0 < h → ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ t, pastAvg a h (fun s => f s * σ s) t ^ r * w t ≤ C * ∫⁻ s, f s ^ r * σ s)
    (c l : ℝ) (hl : 0 < l) :
    ∫⁻ t in Ico c (c + l), ((ENNReal.ofReal (2 * l))⁻¹ *
        ∫⁻ s in Ico (c - l) c, a t s * σ s) ^ r * w t ≤ C * ∫⁻ s in Ico (c - l) c, σ s := by
  have hr0 : 0 < r := by linarith
  have hT := H (2 * l) (by positivity) ((Ico (c - l) c).indicator fun _ => 1)
    (measurable_const.indicator measurableSet_Ico)
  rw [lintegral_indicator_energy hr0 _ measurableSet_Ico] at hT
  refine le_trans ?_ hT
  refine le_trans (setLIntegral_mono' measurableSet_Ico fun t ht => ?_)
    (setLIntegral_le_lintegral (Ico c (c + l)) _)
  refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ hr0.le) _
  unfold pastAvg
  refine mul_le_mul_right ?_ _
  have hsub : Ico (c - l) c ⊆ Ico (t - 2 * l) t := fun s hs =>
    ⟨by linarith [hs.1, ht.2], hs.2.trans_le ht.1⟩
  refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub)
  refine setLIntegral_congr_fun measurableSet_Ico fun s hs => ?_
  simp only [indicator_of_mem hs, one_mul]

end CausalStochastic
