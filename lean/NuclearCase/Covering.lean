import NuclearCase.Maximal

/-!
# Stage 5b: the covering hypothesis (MC_κ) and what it gives
-/

open scoped ComplexOrder ENNReal Cardinal
open Set MeasureTheory Topology TopologicalSpace

namespace NuclearCase

universe u

/-- The weight of `X` is at most `κ`. -/
def WeightLE (X : Type u) [TopologicalSpace X] (κ : Cardinal.{u}) : Prop :=
  ∃ 𝓑 : Set (Set X), IsTopologicalBasis 𝓑 ∧ #𝓑 ≤ κ

/-- **(MC_κ)**: no compact Hausdorff space of weight at most `κ` with a Radon
probability measure is covered by `κ` closed null sets. -/
def MC (κ : Cardinal.{u}) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular],
    WeightLE X κ → ∀ (ι : Type u) (N : ι → Set X), #ι ≤ κ → (∀ i, IsClosed (N i)) →
      (∀ i, μ (N i) = 0) → ⋃ i, N i ≠ univ

/-- (MC_ℵ₀) holds: a countable union of null sets is null. -/
theorem MC_aleph0 : MC.{u} ℵ₀ := by
  intro X _ _ _ _ _ μ _ _ _ ι N hι _ hN hU
  have : Countable ι := Cardinal.mk_le_aleph0_iff.mp hι
  have h := measure_iUnion_null hN
  rw [hU, measure_univ] at h
  exact one_ne_zero h

/-- A space which embeds in `ℂ^D` with `#D ≤ κ`, `κ` infinite, has weight at
most `κ`. -/
theorem weightLE_of_inducing {X D : Type u} [TopologicalSpace X] {f : X → D → ℂ}
    (hf : IsInducing f) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hD : #D ≤ κ) : WeightLE X κ := by
  classical
  obtain ⟨b, hbc, -, hb⟩ := exists_countable_basis ℂ
  have hbne : b.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    have h1 : (0 : ℂ) ∈ ⋃₀ (∅ : Set (Set ℂ)) := by rw [hb.sUnion_eq]; trivial
    simp at h1
  obtain ⟨g, hg⟩ := hbc.exists_eq_range hbne
  let Φ : List (D × ℕ) → Set X := fun l => {x | ∀ p ∈ l, f x p.1 ∈ g p.2}
  have hbasis := hf.isTopologicalBasis (isTopologicalBasis_pi (fun _ : D => hb))
  refine ⟨_, hbasis, ?_⟩
  have hsub : preimage f '' {S | ∃ (U : D → Set ℂ) (F : Finset D),
      (∀ i ∈ F, U i ∈ b) ∧ S = (F : Set D).pi U} ⊆ range Φ := by
    rintro _ ⟨_, ⟨U, F, hU, rfl⟩, rfl⟩
    have hU' (i : D) : ∃ n, i ∈ F → g n = U i := by
      by_cases hi : i ∈ F
      · have := hU i hi
        rw [hg] at this
        obtain ⟨n, hn⟩ := this
        exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose n hn using hU'
    refine ⟨F.toList.map fun i => (i, n i), ?_⟩
    ext x
    simp only [Φ, mem_ofPred_eq, List.mem_map, Finset.mem_toList, mem_preimage, mem_pi,
      Finset.mem_coe]
    constructor
    · intro h i hi
      have := h _ ⟨i, hi, rfl⟩
      rwa [hn i hi] at this
    · rintro h _ ⟨i, hi, rfl⟩
      rw [hn i hi]
      exact h i hi
  refine (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_range_le.trans ?_)
  refine (Cardinal.mk_list_le_max _).trans (max_le hκ ?_)
  rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
  exact (mul_le_mul' hD hκ).trans (Cardinal.mul_eq_self hκ).le

/-- (MC_κ) for a compact subset of positive measure. -/
theorem MC.compact {κ : Cardinal.{u}} (h : MC κ) {X : Type u} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    {K : Set X} (hK : IsCompact K) (hK0 : μ K ≠ 0) (hw : WeightLE K κ)
    {ι : Type u} (N : ι → Set X) (hι : #ι ≤ κ) (hN : ∀ i, IsClosed (N i))
    (hN0 : ∀ i, μ (N i) = 0) : ∃ x ∈ K, ∀ i, x ∉ N i := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hemb : MeasurableEmbedding (Subtype.val : K → X) := .subtypeVal hKm
  let ν : Measure K := μ.comap Subtype.val
  have hν (s : Set K) : ν s = μ (Subtype.val '' s) := hemb.comap_apply μ s
  have hνu : ν univ = μ K := by rw [hν, image_univ, Subtype.range_coe]
  have hfin : IsFiniteMeasure ν := ⟨by rw [hνu]; exact measure_lt_top _ _⟩
  have hreg : ν.Regular := by
    have : ν.OuterRegular := Measure.OuterRegular.comap' μ continuous_subtypeVal hemb
    refine ⟨fun U hU r hr => ?_⟩
    rw [hν] at hr
    obtain ⟨C, hCU, hC, hrC⟩ := (hemb.measurableSet_image.mpr
      hU.measurableSet).exists_lt_isCompact_of_ne_top (measure_ne_top μ _) hr
    have hCK : C ⊆ range (Subtype.val : K → X) := hCU.trans (image_subset_range _ _)
    refine ⟨Subtype.val ⁻¹' C, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, hyx⟩ := hCU hx
      rwa [← Subtype.ext hyx]
    · exact IsInducing.subtypeVal.isCompact_preimage' hC hCK
    · rw [hν, image_preimage_eq_of_subset hCK]
      exact hrC
  have hc0 : (μ K)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hK0
  have hreg' : ((μ K)⁻¹ • ν).Regular := Measure.Regular.smul hc0
  have hprob : IsProbabilityMeasure ((μ K)⁻¹ • ν) := ⟨by
    rw [smul_apply, hνu, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hK0 (measure_ne_top _ _)⟩
  have hcov := h K ((μ K)⁻¹ • ν) hw ι (fun i => Subtype.val ⁻¹' N i) hι
    (fun i => (hN i).preimage continuous_subtypeVal) (fun i => by
      rw [smul_apply, hν, smul_eq_mul]
      rw [measure_mono_null (image_preimage_subset _ _) (hN0 i), mul_zero])
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).mp hcov
  exact ⟨x, x.2, fun i hi => hx (mem_iUnion.mpr ⟨i, hi⟩)⟩

variable {A : Type u} [CStarAlgebra A]

/-- `D` distinguishes the states of `A`. -/
def Distinguishes (D : Set A) : Prop :=
  ∀ x ∈ states A, ∀ y ∈ states A, (∀ a ∈ D, x a = y a) → x = y

theorem weightLE_stateSpace {D : Set A} (hD : Distinguishes D) {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hDκ : #D ≤ κ) (K : Set (StateSpace A)) : WeightLE K κ := by
  let f : StateSpace A → D → ℂ := fun w d => w.1 d
  have hf : Continuous f := continuous_pi fun d => StateSpace.continuous_ev (d : A)
  have hinj : Function.Injective f := fun x y h =>
    Subtype.ext (hD x.1 x.2 y.1 y.2 fun a ha => congrFun h ⟨a, ha⟩)
  exact weightLE_of_inducing ((hf.isClosedEmbedding hinj).isInducing.comp IsInducing.subtypeVal)
    hκ hDκ

/-- A state which is not pure is a midpoint of two different states. -/
theorem exists_midpoint {w : StateSpace A} (hw : w.1 ∉ pureStates A) :
    ∃ x y : StateSpace A, x ≠ y ∧ w.1 = (1/2 : ℝ) • x.1 + (1/2 : ℝ) • y.1 := by
  have hw' : ∃ x ∈ states A, ∃ y ∈ states A, w.1 ∈ openSegment ℝ x y ∧ x ≠ w.1 := by
    by_contra! h
    exact hw (mem_extremePoints_iff_left.mpr ⟨w.2, fun x hx y hy hs => h x hx y hy hs⟩)
  obtain ⟨x, hx, y, hy, ⟨s, t, hs, ht, hst, he⟩, hne⟩ := hw'
  have hxy : x ≠ y := by
    rintro rfl
    rw [← add_smul, hst, one_smul] at he
    exact hne he
  let r := min s t
  have hr : 0 < r := lt_min hs ht
  have hrs : r ≤ s := min_le_left _ _
  have hrt : r ≤ t := min_le_right _ _
  refine ⟨⟨(s + r) • x + (t - r) • y, convex_states hx hy (by linarith) (by linarith)
    (by linarith)⟩, ⟨(s - r) • x + (t + r) • y, convex_states hx hy (by linarith) (by linarith)
    (by linarith)⟩, fun h => hxy ?_, ?_⟩
  · have h1 : (s + r) • x + (t - r) • y = (s - r) • x + (t + r) • y := congrArg Subtype.val h
    have h2 : (2 * r) • (x - y) = 0 := by
      rw [← sub_eq_zero] at h1
      rw [← h1]
      module
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (by positivity))
  · change w.1 = (1/2 : ℝ) • ((s + r) • x + (t - r) • y) + (1/2 : ℝ) • ((s - r) • x + (t + r) • y)
    rw [← he]
    module

/-- **Stage 5b.** Under (MC_κ), if at most `κ` elements distinguish the
states of `A`, every compact set of positive measure for a maximal measure
contains a pure state. -/
theorem exists_pure_mem {κ : Cardinal.{u}} (hMC : MC κ) (hκ : ℵ₀ ≤ κ) {D : Set A}
    (hD : Distinguishes D) (hDκ : #D ≤ κ) {μ : Measure (StateSpace A)} [IsProbabilityMeasure μ]
    [μ.Regular] (hmax : IsMaximalMeasure μ) (K : Set (StateSpace A)) (hK : IsCompact K)
    (hK0 : μ K ≠ 0) : ∃ w ∈ K, w.1 ∈ pureStates A := by
  have hι : #(D × ℕ) ≤ κ := by
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact (mul_le_mul' hDκ hκ).trans (Cardinal.mul_eq_self hκ).le
  have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  obtain ⟨w, hwK, hw⟩ := hMC.compact μ hK hK0 (weightLE_stateSpace hD hκ hDκ K)
    (fun p : D × ℕ => midSet (p.1 : A) (1 / ((p.2 : ℝ) + 1))) hι
    (fun p => (isCompact_midSet _ _).isClosed) (fun p => midSet_null hmax _ (hpos _))
  refine ⟨w, hwK, ?_⟩
  by_contra hnp
  obtain ⟨x, y, hxy, he⟩ := exists_midpoint hnp
  have hex : ∃ a ∈ D, x.1 a ≠ y.1 a := by
    by_contra! h
    exact hxy (Subtype.ext (hD x.1 x.2 y.1 y.2 h))
  obtain ⟨a, ha, hne⟩ := hex
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  exact hw (⟨a, ha⟩, n) ⟨x, y, he, hn.le⟩

end NuclearCase
