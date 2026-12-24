import NuclearCase.Partition

/-!
# Stage 5a: maximal representing measures

Existence of a maximal measure above a given one is Zorn's lemma plus weak*
compactness of the probability measures on a compact Hausdorff space, so the
Choquet / Bishop-de Leeuw input is proved here and is not a hypothesis. The
measure of a midpoint set is zero by splitting: the split functional comes
from the M. Riesz extension theorem, so no measurable selection is used.
-/

open scoped ComplexOrder ENNReal BoundedContinuousFunction CompactlySupported
open Set MeasureTheory Topology

namespace NuclearCase

universe u

section Existence

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X]

/-- `μ` is below `ν` on the test functions `𝒞`. -/
def Below (𝒞 : Set C(X, ℝ)) (μ ν : Measure X) : Prop := ∀ f ∈ 𝒞, ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν

theorem exists_maximal_measure (𝒞 : Set C(X, ℝ)) (μ₀ : Measure X) [IsProbabilityMeasure μ₀] :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧ Below 𝒞 μ₀ μ ∧
      ∀ ν : Measure X, IsProbabilityMeasure ν → Below 𝒞 μ ν → Below 𝒞 ν μ := by
  let P := {ν : ProbabilityMeasure X // Below 𝒞 μ₀ ν}
  let r : P → P → Prop := fun a b => Below 𝒞 a.1 b.1
  have hclosed (μ : Measure X) : IsClosed {ν : ProbabilityMeasure X | Below 𝒞 μ ν} := by
    have : {ν : ProbabilityMeasure X | Below 𝒞 μ ν} =
        ⋂ f ∈ 𝒞, {ν : ProbabilityMeasure X | ∫ x, f x ∂μ ≤ ∫ x, f x ∂(ν : Measure X)} := by
      ext; simp [Below]
    rw [this]
    exact isClosed_biInter fun f _ => isClosed_le continuous_const
      (ProbabilityMeasure.continuous_integral (BoundedContinuousFunction.mkOfCompact f))
  have hmax : ∃ m : P, ∀ a, r m a → r a m := by
    refine exists_maximal_of_chains_bounded (fun c hc => ?_)
      (fun {a b c} hab hbc f hf => (hab f hf).trans (hbc f hf))
    rcases c.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · exact ⟨⟨⟨μ₀, inferInstance⟩, fun _ _ => le_rfl⟩, by simp⟩
    have : Nonempty c := ⟨⟨a₀, ha₀⟩⟩
    have hdir : Directed (· ⊇ ·) fun a : c => {ν : ProbabilityMeasure X | Below 𝒞 a.1.1 ν} := by
      have hsub {a b : P} (h : r a b) : {ν : ProbabilityMeasure X | Below 𝒞 b.1 ν} ⊆
          {ν : ProbabilityMeasure X | Below 𝒞 a.1 ν} :=
        fun ν hν f hf => (h f hf).trans (hν f hf)
      intro a b
      by_cases hab : a = b
      · exact ⟨a, subset_rfl, hab ▸ subset_rfl⟩
      rcases hc a.2 b.2 (fun h => hab (Subtype.ext h)) with h | h
      · exact ⟨b, hsub h, subset_rfl⟩
      · exact ⟨a, subset_rfl, hsub h⟩
    obtain ⟨ν, hν⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ hdir
      (fun a => ⟨a.1.1, fun _ _ => le_rfl⟩) (fun a => (hclosed _).isCompact) (fun a => hclosed _)
    rw [mem_iInter] at hν
    exact ⟨⟨ν, fun f hf => (a₀.2 f hf).trans (hν ⟨a₀, ha₀⟩ f hf)⟩, fun a ha => hν ⟨a, ha⟩⟩
  obtain ⟨m, hm⟩ := hmax
  obtain ⟨μ, hreg, hfin, hint⟩ := Measure.exists_regular_eq_of_compactSpace (m.1 : Measure X)
  have hint' (f : C(X, ℝ)) : ∫ x, f x ∂(m.1 : Measure X) = ∫ x, f x ∂μ :=
    hint (BoundedContinuousFunction.mkOfCompact f)
  have hprob : IsProbabilityMeasure μ := by
    have h1 := hint' 1
    simp only [one_apply, integral_const, smul_eq_mul, mul_one, probReal_univ] at h1
    exact ⟨by rw [← ENNReal.toReal_eq_one_iff]; exact h1.symm⟩
  refine ⟨μ, hprob, hreg, fun f hf => ?_, fun ν hν h f hf => ?_⟩
  · rw [← hint']
    exact m.2 f hf
  · rw [← hint']
    have hmν : Below 𝒞 m.1 ν := fun g hg => by rw [hint']; exact h g hg
    exact hm ⟨⟨ν, hν⟩, fun g hg => (m.2 g hg).trans (hmν g hg)⟩ hmν f hf

/-- A positive normalised functional on `C(X, ℝ)` is a probability measure. -/
theorem exists_measure (L : C(X, ℝ) →ₗ[ℝ] ℝ) (hpos : ∀ f, 0 ≤ f → 0 ≤ L f) (h1 : L 1 = 1) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ∀ f : C(X, ℝ), ∫ x, f x ∂ν = L f := by
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => L f.toContinuousMap
      map_add' := fun f g => L.map_add _ _
      map_smul' := fun c f => L.map_smul _ _
      monotone' := fun f g hfg => by
        have := hpos (g.toContinuousMap - f.toContinuousMap) (sub_nonneg.mpr hfg)
        rw [map_sub] at this
        exact sub_nonneg.mp this }
  have hint (f : C(X, ℝ)) : ∫ x, f x ∂(RealRMK.rieszMeasure Λ) = L f :=
    RealRMK.integral_rieszMeasure Λ (CompactlySupportedContinuousMap.continuousMapEquiv f)
  refine ⟨RealRMK.rieszMeasure Λ, ⟨?_⟩, hint⟩
  have h := hint 1
  simp only [one_apply, integral_const, smul_eq_mul, mul_one, h1] at h
  rw [← ENNReal.toReal_eq_one_iff]
  exact h

end Existence

open StateSpace

variable {A : Type u} [CStarAlgebra A]

/-- Convex functions on the state space. -/
def ConvexFn (f : StateSpace A → ℝ) : Prop :=
  ∀ x y z : StateSpace A, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 → z.1 = s • x.1 + t • y.1 →
    f z ≤ s * f x + t * f y

/-- The continuous convex functions on the state space. -/
def convexFns (A : Type u) [CStarAlgebra A] : Set C(StateSpace A, ℝ) := {f | ConvexFn f}

/-- Maximality in the Choquet order: no probability measure is strictly
larger on the continuous convex functions. -/
def IsMaximalMeasure (μ : Measure (StateSpace A)) : Prop :=
  ∀ ν : Measure (StateSpace A), IsProbabilityMeasure ν →
    Below (convexFns A) μ ν → Below (convexFns A) ν μ

/-- **Choquet, Bishop-de Leeuw (existence part).** Every state is represented
by a maximal regular probability measure. -/
theorem exists_maximal_representing {α : A → ℂ} (hα : α ∈ states A) :
    ∃ μ : Measure (StateSpace A), IsProbabilityMeasure μ ∧ μ.Regular ∧ Represents μ α ∧
      IsMaximalMeasure μ := by
  let α' : StateSpace A := ⟨α, hα⟩
  obtain ⟨μ, hp, hreg, hbel, hmax⟩ := exists_maximal_measure (convexFns A) (Measure.dirac α')
  refine ⟨μ, hp, hreg, fun a => ?_, hmax⟩
  -- a continuous affine function has the same integral
  have haff (f : C(StateSpace A, ℝ)) (h1 : f ∈ convexFns A) (h2 : -f ∈ convexFns A) :
      ∫ w, f w ∂μ = f α' := by
    have e1 := hbel f h1
    have e2 := hbel (-f) h2
    simp only [neg_apply, integral_neg, integral_dirac] at e1 e2
    linarith
  have hre := haff ⟨fun w => (ev a w).re, Complex.continuous_re.comp (continuous_ev a)⟩
    (fun x y z s t _ _ _ hz => by
      change (z.1 a).re ≤ s * (x.1 a).re + t * (y.1 a).re
      rw [hz]; simp)
    (fun x y z s t _ _ _ hz => by
      change -(z.1 a).re ≤ s * -(x.1 a).re + t * -(y.1 a).re
      rw [hz]; simp [add_comm])
  have him := haff ⟨fun w => (ev a w).im, Complex.continuous_im.comp (continuous_ev a)⟩
    (fun x y z s t _ _ _ hz => by
      change (z.1 a).im ≤ s * (x.1 a).im + t * (y.1 a).im
      rw [hz]; simp)
    (fun x y z s t _ _ _ hz => by
      change -(z.1 a).im ≤ s * -(x.1 a).im + t * -(y.1 a).im
      rw [hz]; simp [add_comm])
  have hi := integrable_ev μ a
  apply Complex.ext
  · exact (integral_re hi).symm.trans hre
  · exact (integral_im hi).symm.trans him

/-- Midpoints of pairs of states which differ by at least `ε` at `a`. -/
def midSet (a : A) (ε : ℝ) : Set (StateSpace A) :=
  {w | ∃ x y : StateSpace A, w.1 = (1/2 : ℝ) • x.1 + (1/2 : ℝ) • y.1 ∧ ε ≤ ‖ev a x - ev a y‖}

/-- The midpoint map. -/
noncomputable def mid (p : StateSpace A × StateSpace A) : StateSpace A :=
  ⟨(1/2 : ℝ) • p.1.1 + (1/2 : ℝ) • p.2.1,
    convex_states p.1.2 p.2.2 (by norm_num) (by norm_num) (by norm_num)⟩

theorem continuous_mid : Continuous (mid (A := A)) :=
  Continuous.subtype_mk (((continuous_subtypeVal.comp continuous_fst).const_smul (1/2 : ℝ)).add
    ((continuous_subtypeVal.comp continuous_snd).const_smul (1/2 : ℝ))) _

theorem isCompact_midSet (a : A) (ε : ℝ) : IsCompact (midSet a ε) := by
  have : midSet a ε = mid '' {p | ε ≤ ‖ev a p.1 - ev a p.2‖} := by
    ext w
    constructor
    · rintro ⟨x, y, hw, h⟩
      exact ⟨(x, y), h, Subtype.ext hw.symm⟩
    · rintro ⟨p, h, rfl⟩
      exact ⟨p.1, p.2, rfl, h⟩
  rw [this]
  refine (IsClosed.isCompact ?_).image continuous_mid
  exact isClosed_le continuous_const
    (((continuous_ev a).comp continuous_fst).sub ((continuous_ev a).comp continuous_snd)).norm

/-- **Stage 5a.** Midpoint sets are null for a maximal measure. -/
theorem midSet_null {μ : Measure (StateSpace A)} [IsProbabilityMeasure μ]
    (hmax : IsMaximalMeasure μ) (a : A) {ε : ℝ} (hε : 0 < ε) : μ (midSet a ε) = 0 := by
  let S := StateSpace A
  let N : Set S := midSet a ε
  have hN : MeasurableSet N := (isCompact_midSet a ε).isClosed.measurableSet
  have hint (f : C(S, ℝ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let I (Q : Set S) : C(S, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ w in Q, f w ∂μ
      map_add' := fun f g => integral_add (hint f).integrableOn (hint g).integrableOn
      map_smul' := fun c f => integral_const_mul c _ }
  -- the cone of pairs `(g, h)` with `g(mid) + (h(x) + h(y))/2 ≥ 0`
  let s : PointedCone ℝ (C(S, ℝ) × C(S, ℝ)) :=
    { carrier := {p | ∀ x y : S, ε ≤ ‖ev a x - ev a y‖ →
        0 ≤ p.1 (mid (x, y)) + (p.2 x + p.2 y) / 2}
      add_mem' := by
        intro p q hp hq x y h
        have h1 := hp x y h
        have h2 := hq x y h
        simp only [Prod.fst_add, Prod.snd_add, add_apply]
        linarith
      zero_mem' := by intro x y _; simp
      smul_mem' := by
        intro c p hp x y h
        have h1 := mul_nonneg c.2 (hp x y h)
        change 0 ≤ (c : ℝ) * p.1 (mid (x, y)) + ((c : ℝ) * p.2 x + (c : ℝ) * p.2 y) / 2
        linarith }
  let f₀ : (C(S, ℝ) × C(S, ℝ)) →ₗ.[ℝ] ℝ :=
    { domain := LinearMap.ker (LinearMap.snd ℝ C(S, ℝ) C(S, ℝ))
      toFun := (I N) ∘ₗ (LinearMap.fst ℝ _ _) ∘ₗ (Submodule.subtype _) }
  obtain ⟨Λ, hΛf, hΛs⟩ := riesz_extension s f₀ (by
      rintro ⟨⟨g, h⟩, hh⟩ hs
      have hh0 : h = 0 := hh
      subst hh0
      change 0 ≤ ∫ w in N, g w ∂μ
      refine setIntegral_nonneg hN ?_
      rintro w ⟨x, y, hw, hxy⟩
      have := hs x y hxy
      have hm : mid (x, y) = w := Subtype.ext hw.symm
      rw [hm] at this
      simpa using this) (by
      rintro ⟨g, h⟩
      refine ⟨⟨(ContinuousMap.const S (‖g‖ + ‖h‖), 0), LinearMap.mem_ker.mpr rfl⟩, fun x y _ => ?_⟩
      have h1 := abs_le.mp (g.norm_coe_le_norm (mid (x, y)))
      have h2 := abs_le.mp (h.norm_coe_le_norm x)
      have h3 := abs_le.mp (h.norm_coe_le_norm y)
      simp only [Prod.mk_add_mk, zero_add, add_apply, ContinuousMap.const_apply]
      linarith [h1.1, h2.1, h3.1])
  have hΛ0 (g : C(S, ℝ)) : Λ (g, 0) = ∫ w in N, g w ∂μ :=
    hΛf ⟨(g, 0), LinearMap.mem_ker.mpr rfl⟩
  have hge (g h : C(S, ℝ)) (hs : ∀ x y : S, ε ≤ ‖ev a x - ev a y‖ →
      g (mid (x, y)) ≤ (h x + h y) / 2) : ∫ w in N, g w ∂μ ≤ Λ (0, h) := by
    have h1 := hΛs (-g, h) fun x y hxy => by
      have := hs x y hxy
      simp only [neg_apply]
      linarith
    have h2 : ((-g, h) : C(S, ℝ) × C(S, ℝ)) = (0, h) - (g, 0) :=
      Prod.ext (zero_sub g).symm (sub_zero h).symm
    rw [h2, map_sub, hΛ0] at h1
    linarith
  let L : C(S, ℝ) →ₗ[ℝ] ℝ := I Nᶜ + Λ ∘ₗ LinearMap.inr ℝ _ _
  have hL (f : C(S, ℝ)) : L f = ∫ w in Nᶜ, f w ∂μ + Λ (0, f) := rfl
  have hsplit (f : C(S, ℝ)) : ∫ w in N, f w ∂μ + ∫ w in Nᶜ, f w ∂μ = ∫ w, f w ∂μ :=
    integral_add_compl hN (hint f)
  have hone : Λ (0, 1) = ∫ w in N, (1 : C(S, ℝ)) w ∂μ := by
    refine le_antisymm ?_ (hge 1 1 fun x y _ => by simp)
    have h1 := hΛs (1, -1) fun x y _ => by simp
    have h2 : ((1, -1) : C(S, ℝ) × C(S, ℝ)) = (1, 0) - (0, 1) :=
      Prod.ext (sub_zero _).symm (zero_sub _).symm
    rw [h2, map_sub, hΛ0] at h1
    linarith
  obtain ⟨ν, hν, hνL⟩ := exists_measure L (fun f hf => by
      rw [hL]
      have h1 : 0 ≤ ∫ w in Nᶜ, f w ∂μ := integral_nonneg fun w => hf w
      have h2 := hΛs (0, f) fun x y _ => by
        have h3 : 0 ≤ f x := hf x
        have h4 : 0 ≤ f y := hf y
        change 0 ≤ (0 : ℝ) + (f x + f y) / 2
        linarith
      linarith) (by
      rw [hL, hone, add_comm, hsplit]
      simp)
  have hbel : Below (convexFns A) μ ν := by
    intro f hf
    rw [hνL, hL, ← hsplit]
    have := hge f f fun x y _ => by
      have := hf x y (mid (x, y)) (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) rfl
      linarith
    linarith
  -- the test function `‖w(a)‖²`
  let φ : C(S, ℝ) := ⟨fun w => ‖ev a w‖ ^ 2, (continuous_ev a).norm.pow 2⟩
  have hpar (x y : S) : ‖ev a (mid (x, y))‖ ^ 2 + ‖ev a x - ev a y‖ ^ 2 / 4 =
      (‖ev a x‖ ^ 2 + ‖ev a y‖ ^ 2) / 2 := by
    have h1 : ev a (mid (x, y)) = (1/2 : ℝ) • (ev a x + ev a y) := by
      rw [smul_add]; rfl
    have h2 := parallelogram_law_with_norm ℝ (ev a x) (ev a y)
    rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    nlinarith
  have hφ : φ ∈ convexFns A := by
    intro x y z p q hp hq hpq hz
    change ‖z.1 a‖ ^ 2 ≤ p * ‖x.1 a‖ ^ 2 + q * ‖y.1 a‖ ^ 2
    have h1 : ‖z.1 a‖ ≤ p * ‖x.1 a‖ + q * ‖y.1 a‖ := by
      rw [hz]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq]
    have h2 : (p * ‖x.1 a‖ + q * ‖y.1 a‖) ^ 2 ≤ p * ‖x.1 a‖ ^ 2 + q * ‖y.1 a‖ ^ 2 := by
      have hq' : q = 1 - p := by linarith
      subst hq'
      nlinarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (‖x.1 a‖ - ‖y.1 a‖))]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have h1 := hmax ν hν hbel φ hφ
  rw [hνL, hL, ← hsplit] at h1
  have h2 := hge (φ + ContinuousMap.const S (ε ^ 2 / 4)) φ fun x y hxy => by
    have h3 := hpar x y
    have h4 : ε ^ 2 ≤ ‖ev a x - ev a y‖ ^ 2 := pow_le_pow_left₀ hε.le hxy 2
    change ‖ev a (mid (x, y))‖ ^ 2 + ε ^ 2 / 4 ≤ (‖ev a x‖ ^ 2 + ‖ev a y‖ ^ 2) / 2
    linarith
  have h3 : ∫ w in N, (φ + ContinuousMap.const S (ε ^ 2 / 4) : C(S, ℝ)) w ∂μ =
      ∫ w in N, φ w ∂μ + μ.real N * (ε ^ 2 / 4) := by
    have := integral_add (μ := μ.restrict N) (hint φ).integrableOn
      (integrable_const (ε ^ 2 / 4))
    rw [setIntegral_const, smul_eq_mul] at this
    exact this
  rw [h3] at h2
  have h4 : μ.real N * (ε ^ 2 / 4) ≤ 0 := by linarith
  have h5 : μ.real N = 0 := by
    have hpos : 0 < ε ^ 2 / 4 := by positivity
    exact le_antisymm (nonpos_of_mul_nonpos_left h4 hpos) measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h5

end NuclearCase
