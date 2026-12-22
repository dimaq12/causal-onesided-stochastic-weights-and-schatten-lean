import CausalStochastic.Weights

/-!
# Transfer to nonincreasing weights

An operator whose value at time `t` depends only on the input up to time `t` keeps its norm when
the underlying measure is multiplied by a nonincreasing weight.
-/

open MeasureTheory Set
open scoped ENNReal

namespace CausalStochastic

/-- The layer-cake formula for a single extended nonnegative number. -/
theorem lintegral_layer (v : ℝ≥0∞) :
    ∫⁻ x in Ioi (0 : ℝ), {x : ℝ | ENNReal.ofReal x < v}.indicator (fun _ => (1 : ℝ≥0∞)) x = v := by
  have hm : MeasurableSet {x : ℝ | ENNReal.ofReal x < v} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  rw [lintegral_indicator hm, setLIntegral_const, one_mul, Measure.restrict_apply hm]
  rcases eq_or_ne v ⊤ with rfl | hv
  · have : {x : ℝ | ENNReal.ofReal x < ⊤} ∩ Ioi 0 = Ioi 0 := by
      ext x; simp [ENNReal.ofReal_lt_top]
    rw [this, Real.volume_Ioi]
  · have : {x : ℝ | ENNReal.ofReal x < v} ∩ Ioi 0 = Ioo 0 v.toReal := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le hv).1 h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le hv).2 h2, h1⟩
    rw [this, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hv]

/-- Integration against a weight as an integral over its superlevel sets. -/
theorem lintegral_mul_weight (μ : Measure ℝ) [SFinite μ] {w G : ℝ → ℝ≥0∞} (hw : Measurable w)
    (hG : Measurable G) :
    ∫⁻ t, G t * w t ∂μ =
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in {t | ENNReal.ofReal x < w t}, G t ∂μ := by
  have hset : MeasurableSet {q : ℝ × ℝ | ENNReal.ofReal q.2 < w q.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hw.comp measurable_fst)
  have hm : Measurable (Function.uncurry fun t x : ℝ =>
      {q : ℝ × ℝ | ENNReal.ofReal q.2 < w q.1}.indicator (fun q => G q.1) (t, x)) :=
    (hG.comp measurable_fst).indicator hset
  calc ∫⁻ t, G t * w t ∂μ
      = ∫⁻ t, (∫⁻ x in Ioi (0 : ℝ),
          {q : ℝ × ℝ | ENNReal.ofReal q.2 < w q.1}.indicator (fun q => G q.1) (t, x)) ∂μ := by
        refine lintegral_congr fun t => ?_
        nth_rewrite 1 [← lintegral_layer (w t)]
        rw [← lintegral_const_mul _ (measurable_const.indicator
          (measurableSet_lt ENNReal.measurable_ofReal measurable_const))]
        refine lintegral_congr fun x => ?_
        by_cases hx : ENNReal.ofReal x < w t
        · simp [indicator, hx]
        · simp [indicator, hx]
    _ = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t,
          {q : ℝ × ℝ | ENNReal.ofReal q.2 < w q.1}.indicator (fun q => G q.1) (t, x) ∂μ :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun x => ?_
        rw [← lintegral_indicator (measurableSet_lt measurable_const hw)]
        rfl

/-- **Transfer to nonincreasing weights.**  Let `S` be causal on a class `𝒢` which is stable under restriction to
initial time intervals, and suppose that `∫ S g dμ ≤ C ∫ Φ(g) dμ` on `𝒢`.  Then the same estimate,
with the same constant, holds for the measure `w dμ` for every nonincreasing `w`.  Here `S g` and
`Φ` stand for `p`-th powers of norms; no linearity is assumed. -/
theorem causal_transfer {E : Type*} [Zero E] (μ : Measure ℝ) [SFinite μ]
    (S : (ℝ → E) → ℝ → ℝ≥0∞) (Φ : E → ℝ≥0∞) (hΦ0 : Φ 0 = 0) (𝒢 : Set (ℝ → E)) {C : ℝ≥0∞}
    (hstable : ∀ g ∈ 𝒢, ∀ D : Set ℝ, IsLowerSet D → MeasurableSet D → D.indicator g ∈ 𝒢)
    (hcausal : ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, ∀ t, (∀ s ≤ t, g s = g' s) → S g t = S g' t)
    (hS : ∀ g ∈ 𝒢, Measurable (S g)) (hΦ : ∀ g ∈ 𝒢, Measurable fun t => Φ (g t))
    (hbound : ∀ g ∈ 𝒢, ∫⁻ t, S g t ∂μ ≤ C * ∫⁻ t, Φ (g t) ∂μ)
    {w : ℝ → ℝ≥0∞} (hw : Antitone w) {g : ℝ → E} (hg : g ∈ 𝒢) :
    ∫⁻ t, S g t * w t ∂μ ≤ C * ∫⁻ t, Φ (g t) * w t ∂μ := by
  have hwm : Measurable w := hw.measurable
  have hmeasΦ : Measurable fun x : ℝ => ∫⁻ t in {t | ENNReal.ofReal x < w t}, Φ (g t) ∂μ := by
    have hset : MeasurableSet {q : ℝ × ℝ | ENNReal.ofReal q.1 < w q.2} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst) (hwm.comp measurable_snd)
    have h1 : Measurable ({q : ℝ × ℝ | ENNReal.ofReal q.1 < w q.2}.indicator
        fun q => Φ (g q.2)) := ((hΦ g hg).comp measurable_snd).indicator hset
    convert h1.lintegral_prod_right' (ν := μ) using 2 with x
    rw [← lintegral_indicator (measurableSet_lt measurable_const hwm)]
    rfl
  rw [lintegral_mul_weight μ hwm (hS g hg), lintegral_mul_weight μ hwm (hΦ g hg),
    ← lintegral_const_mul _ hmeasΦ]
  refine lintegral_mono fun x => ?_
  set D : Set ℝ := {t | ENNReal.ofReal x < w t} with hD
  have hDl : IsLowerSet D := fun a b hba ha => lt_of_lt_of_le ha (hw hba)
  have hDm : MeasurableSet D := measurableSet_lt measurable_const hwm
  have hgD := hstable g hg D hDl hDm
  calc ∫⁻ t in D, S g t ∂μ = ∫⁻ t in D, S (D.indicator g) t ∂μ :=
        setLIntegral_congr_fun hDm fun t ht => hcausal g hg _ hgD t fun s hs =>
          (indicator_of_mem (hDl hs ht) g).symm
    _ ≤ ∫⁻ t, S (D.indicator g) t ∂μ := setLIntegral_le_lintegral _ _
    _ ≤ C * ∫⁻ t, Φ (D.indicator g t) ∂μ := hbound _ hgD
    _ = C * ∫⁻ t in D, Φ (g t) ∂μ := by
        congr 1
        rw [← lintegral_indicator hDm]
        refine lintegral_congr fun t => ?_
        by_cases ht : t ∈ D
        · simp only [indicator_of_mem ht]
        · simp only [indicator_of_notMem ht, hΦ0]

/-- Transfer to the exponential weights, uniformly in the rate. -/
theorem causal_transfer_exp {E : Type*} [Zero E] (μ : Measure ℝ) [SFinite μ]
    (S : (ℝ → E) → ℝ → ℝ≥0∞) (Φ : E → ℝ≥0∞) (hΦ0 : Φ 0 = 0) (𝒢 : Set (ℝ → E)) {C : ℝ≥0∞}
    (hstable : ∀ g ∈ 𝒢, ∀ D : Set ℝ, IsLowerSet D → MeasurableSet D → D.indicator g ∈ 𝒢)
    (hcausal : ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, ∀ t, (∀ s ≤ t, g s = g' s) → S g t = S g' t)
    (hS : ∀ g ∈ 𝒢, Measurable (S g)) (hΦ : ∀ g ∈ 𝒢, Measurable fun t => Φ (g t))
    (hbound : ∀ g ∈ 𝒢, ∫⁻ t, S g t ∂μ ≤ C * ∫⁻ t, Φ (g t) ∂μ)
    {α : ℝ} (hα : 0 ≤ α) {g : ℝ → E} (hg : g ∈ 𝒢) :
    ∫⁻ t, S g t * expWeight α t ∂μ ≤ C * ∫⁻ t, Φ (g t) * expWeight α t ∂μ :=
  causal_transfer μ S Φ hΦ0 𝒢 hstable hcausal hS hΦ hbound (expWeight_antitone hα) hg

end CausalStochastic
