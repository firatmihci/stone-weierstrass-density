import NuclearCase.Return
import NuclearCase.Purity

/-!
# Stage 4: a representing measure whose fat compact sets contain pure states
gives finite return
-/

open scoped ComplexOrder ENNReal
open Set MeasureTheory Topology

namespace NuclearCase

universe u

variable {A : Type u} {B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- The state space as a compact Hausdorff space with its Borel sets. -/
def StateSpace (A : Type u) [CStarAlgebra A] : Type u := states A

namespace StateSpace

instance : TopologicalSpace (StateSpace A) := inferInstanceAs (TopologicalSpace (states A))
instance : T2Space (StateSpace A) := inferInstanceAs (T2Space (states A))
instance : CompactSpace (StateSpace A) := isCompact_iff_compactSpace.mp isCompact_states
instance : MeasurableSpace (StateSpace A) := borel _
instance : BorelSpace (StateSpace A) := ⟨rfl⟩

/-- Evaluation at an algebra element. -/
def ev (a : A) (w : StateSpace A) : ℂ := w.1 a

theorem continuous_ev (a : A) : Continuous (ev a) :=
  (continuous_apply a).comp continuous_subtypeVal

theorem norm_ev_le (a : A) (w : StateSpace A) : ‖ev a w‖ ≤ ‖a‖ := states_norm_le w.2 a

end StateSpace

open StateSpace

/-- `μ` has barycentre `α`. -/
def Represents (μ : Measure (StateSpace A)) (α : A → ℂ) : Prop := ∀ a, ∫ w, ev a w ∂μ = α a

section

variable (μ : Measure (StateSpace A)) [IsProbabilityMeasure μ]

theorem integrable_ev (a : A) : Integrable (ev a) μ :=
  (continuous_ev a).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The unnormalised barycentre of the part of `μ` on `P`. -/
noncomputable def part (P : Set (StateSpace A)) (a : A) : ℂ := ∫ w in P, ev a w ∂μ

theorem part_isPos (P : Set (StateSpace A)) : IsPos (part μ P) := by
  refine ⟨⟨fun a b => ?_, fun z a => ?_⟩, fun a => ?_⟩
  · simp only [part, ev, fun w : StateSpace A => w.2.1.lin.map_add a b]
    exact integral_add (integrable_ev μ a).integrableOn (integrable_ev μ b).integrableOn
  · simp only [part, ev, fun w : StateSpace A => w.2.1.lin.map_smul z a]
    exact integral_const_mul _ _
  · exact integral_nonneg fun w => w.2.1.nonneg a

omit [IsProbabilityMeasure μ] in
theorem part_one (P : Set (StateSpace A)) : part μ P 1 = (μ.real P : ℂ) := by
  simp only [part, ev, fun w : StateSpace A => w.2.2]
  rw [setIntegral_const, Complex.real_smul, mul_one]

theorem part_close {P : Set (StateSpace A)} {a : A} {c : ℂ} {δ : ℝ}
    (h : ∀ w ∈ P, ‖ev a w - c‖ ≤ δ) : ‖part μ P a - μ.real P * c‖ ≤ δ * μ.real P := by
  have : part μ P a - μ.real P * c = ∫ w in P, (ev a w - c) ∂μ := by
    rw [integral_sub (integrable_ev μ a).integrableOn (integrable_const c), setIntegral_const,
      Complex.real_smul]
    rfl
  rw [this]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) h

end

theorem exists_pos_le {ι : Type*} (s : Finset ι) (δ : ι → ℝ) (h : ∀ i ∈ s, 0 < δ i) :
    ∃ r > 0, ∀ i ∈ s, r ≤ δ i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert i s _ ih =>
    obtain ⟨r, hr, hs⟩ := ih fun k hk => h k (by simp [hk])
    refine ⟨min r (δ i), lt_min hr (h i (by simp)), fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hs k hk)

/-- Compactness: near the restriction of a pure state only states close to it
restrict. The neighbourhood is a closed polydisc, hence convex. -/
theorem exists_polydisc {j : B →⋆ₐ[ℂ] A} (hsep : SeparatesPure j) {ψ : A → ℂ}
    (hψ : ψ ∈ pureStates A) (s : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Finset B) (δ : ℝ), 0 < δ ∧ ∀ w ∈ states A,
      (∀ b ∈ G, ‖w (j b) - ψ (j b)‖ ≤ δ) → ∀ d ∈ s, ‖w d - ψ d‖ ≤ ε := by
  classical
  let C : Set (A → ℂ) := states A ∩ ⋃ d ∈ s, {w | ε ≤ ‖w d - ψ d‖}
  have hC : IsCompact C := isCompact_states.inter_right (s.finite_toSet.isClosed_biUnion fun d _ =>
    isClosed_le continuous_const ((continuous_apply d).sub continuous_const).norm)
  have himg : IsClosed ((fun w : A → ℂ => w ∘ j) '' C) :=
    (hC.image (continuous_restrict j)).isClosed
  have hnot : ψ ∘ j ∉ (fun w : A → ℂ => w ∘ j) '' C := by
    rintro ⟨w, ⟨hw, hw2⟩, he⟩
    have := unique_extension hsep hψ hw he
    subst this
    obtain ⟨d, _, hd⟩ := mem_iUnion₂.mp hw2
    simp only [mem_ofPred_eq, sub_self, norm_zero] at hd
    linarith
  have hn := himg.isOpen_compl.mem_nhds hnot
  rw [nhds_pi, Filter.mem_pi] at hn
  obtain ⟨I, hI, t, ht, hsub⟩ := hn
  choose δ hδ hball using fun b => Metric.nhds_basis_closedBall.mem_iff.mp (ht b)
  obtain ⟨r, hr, hrδ⟩ := exists_pos_le hI.toFinset δ fun b _ => hδ b
  refine ⟨hI.toFinset, r, hr, fun w hw hwb d hd => ?_⟩
  by_contra! hlt
  refine hsub (a := w ∘ j) (fun b hb => hball b ?_)
    ⟨w, ⟨hw, mem_iUnion₂.mpr ⟨d, hd, hlt.le⟩⟩, rfl⟩
  have hb' : b ∈ hI.toFinset := hI.mem_toFinset.mpr hb
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (hwb b hb').trans (hrδ b hb')

/-- One piece: if `P` sits in the polydisc of `ψ`, then every positive
extension of the restriction of its barycentre is close to a multiple of `ψ`. -/
theorem piece_close (μ : Measure (StateSpace A)) [IsProbabilityMeasure μ] {j : B →⋆ₐ[ℂ] A}
    {ψ : A → ℂ} {s : Finset A} {ε : ℝ} {G : Finset B} {δ : ℝ}
    (hG : ∀ w ∈ states A, (∀ b ∈ G, ‖w (j b) - ψ (j b)‖ ≤ δ) → ∀ d ∈ s, ‖w d - ψ d‖ ≤ ε)
    {P : Set (StateSpace A)} (hP : ∀ w ∈ P, ∀ b ∈ G, ‖ev (j b) w - ψ (j b)‖ ≤ δ)
    {β : A → ℂ} (hβ : IsPos β) (he : β ∘ j = part μ P ∘ j) {d : A} (hd : d ∈ s) :
    ‖β d - part μ P d‖ ≤ 2 * ε * μ.real P := by
  have h1 : β 1 = (μ.real P : ℂ) := by
    have := congrFun he 1
    simpa [part_one] using this
  have hpart : ‖part μ P d - μ.real P * ψ d‖ ≤ ε * μ.real P :=
    part_close μ fun w hw => hG w.1 w.2 (hP w hw) d hd
  have hβd : ‖β d - μ.real P * ψ d‖ ≤ ε * μ.real P := by
    rcases (measureReal_nonneg (μ := μ) (s := P)).eq_or_lt with h0 | hpos
    · rw [← h0] at h1 ⊢
      rw [hβ.eq_zero (by rw [h1]; simp)]
      simp
    · have hne : β 1 ≠ 0 := by rw [h1]; exact_mod_cast hpos.ne'
      have hst := hβ.normalize hne
      have hre : (β 1).re = μ.real P := by rw [h1, Complex.ofReal_re]
      rw [hre] at hst
      have hm : (μ.real P : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      have hscale (z c : ℂ) : ‖(μ.real P)⁻¹ • z - c‖ = (μ.real P)⁻¹ * ‖z - μ.real P * c‖ := by
        have : (μ.real P)⁻¹ • z - c = ((μ.real P)⁻¹ : ℝ) • (z - μ.real P * c) := by
          rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_inv]
          field_simp
        rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      have hnear : ∀ b ∈ G, ‖((μ.real P)⁻¹ • β) (j b) - ψ (j b)‖ ≤ δ := fun b hb => by
        have hb' : β (j b) = part μ P (j b) := congrFun he b
        have h2 := part_close μ fun w hw => hP w hw b hb
        rw [Pi.smul_apply, hscale, hb']
        exact (inv_mul_le_iff₀ hpos).mpr (h2.trans_eq (mul_comm _ _))
      have h3 := hG _ hst hnear d hd
      rw [Pi.smul_apply, hscale] at h3
      exact ((inv_mul_le_iff₀ hpos).mp h3).trans_eq (mul_comm _ _)
  calc ‖β d - part μ P d‖ = ‖(β d - μ.real P * ψ d) - (part μ P d - μ.real P * ψ d)‖ := by
        congr 1; ring
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

/-- **Stage 4.** -/
theorem finiteReturn_of_measure {j : B →⋆ₐ[ℂ] A} (hsep : SeparatesPure j) {α : A → ℂ}
    (μ : Measure (StateSpace A)) [IsProbabilityMeasure μ] [μ.Regular] (hα : Represents μ α)
    (hpure : ∀ K : Set (StateSpace A), IsCompact K → μ K ≠ 0 → ∃ w ∈ K, w.1 ∈ pureStates A) :
    FiniteReturn j α := by
  classical
  intro s ε hε
  -- constants
  let M : ℝ := ∑ d ∈ s, ‖d‖ + 1
  have hM : 0 < M := by positivity
  have hdM (d) (hd : d ∈ s) : ‖d‖ ≤ M :=
    (Finset.single_le_sum (f := fun d => ‖d‖) (fun _ _ => norm_nonneg _) hd).trans (by simp [M])
  have hε8 : 0 < ε / 8 := by positivity
  let η : ℝ := min (ε / (8 * M)) (1 / 2)
  have hη : 0 < η := by positivity
  have hηM : η * M ≤ ε / 8 := by
    calc η * M ≤ ε / (8 * M) * M := by gcongr; exact min_le_left _ _
      _ = ε / 8 := by field_simp
  -- the open cover of the pure states
  choose G δ hδ hG using fun ψ : pureStates A => exists_polydisc hsep ψ.2 s hε8
  let V (ψ : pureStates A) : Set (StateSpace A) :=
    {w | ∀ b ∈ G ψ, ‖ev (j b) w - ψ.1 (j b)‖ < δ ψ}
  have hV (ψ) : IsOpen (V ψ) := by
    have : V ψ = ⋂ b ∈ G ψ, {w | ‖ev (j b) w - ψ.1 (j b)‖ < δ ψ} := by ext; simp [V]
    rw [this]
    exact isOpen_biInter_finset fun b _ =>
      isOpen_lt ((continuous_ev _).sub continuous_const).norm continuous_const
  have hU : IsOpen (⋃ ψ, V ψ) := isOpen_iUnion hV
  have hnull : μ (⋃ ψ, V ψ)ᶜ = 0 := by
    by_contra hne
    obtain ⟨w, hw, hwp⟩ := hpure _ hU.isClosed_compl.isCompact hne
    exact hw (mem_iUnion.mpr ⟨⟨w.1, hwp⟩, fun b _ => by simpa [ev] using hδ _⟩)
  have hfull : μ (⋃ ψ, V ψ) = 1 := (prob_compl_eq_zero_iff hU.measurableSet).mp hnull
  obtain ⟨K, hKU, hK, hKμ⟩ := hU.exists_lt_isCompact (μ := μ) (r := ENNReal.ofReal (1 - η)) (by
    rw [hfull, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith))
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hV hKU
  -- the finite Borel partition
  let e := t.equivFin
  let W (i : Fin t.card) : Set (StateSpace A) := V (e.symm i).1
  let P (i : Fin t.card) : Set (StateSpace A) := W i \ ⋃ k < i, W k
  let R : Set (StateSpace A) := (⋃ i, W i)ᶜ
  have hWm (i) : MeasurableSet (W i) := (hV _).measurableSet
  have hPm (i) : MeasurableSet (P i) :=
    (hWm i).diff (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hWm k)
  have hdisj : Pairwise (Function.onFun Disjoint P) := by
    have aux {i k : Fin t.card} (h : i < k) : Disjoint (P i) (P k) :=
      Set.disjoint_left.mpr fun w hw hw' => hw'.2 (mem_iUnion₂.mpr ⟨i, h, hw.1⟩)
    intro i k hik
    rcases lt_or_gt_of_ne hik with h | h
    · exact aux h
    · exact (aux h).symm
  have hPW : ⋃ i, P i = ⋃ i, W i := by
    apply subset_antisymm (iUnion_mono fun i => sdiff_subset)
    intro w hw
    have hex : ∃ i, w ∈ W i := mem_iUnion.mp hw
    obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | w ∈ W i} hex
    refine mem_iUnion.mpr ⟨i, hi, fun hlt => ?_⟩
    obtain ⟨k, hk, hwk⟩ := mem_iUnion₂.mp hlt
    exact hmin k hwk hk
  have hRP : R = (⋃ i, P i)ᶜ := by rw [hPW]
  have hKW : K ⊆ ⋃ i, W i := fun w hw => by
    obtain ⟨ψ, hψ, hw'⟩ := mem_iUnion₂.mp (ht hw)
    exact mem_iUnion.mpr ⟨e ⟨ψ, hψ⟩, by simpa [W] using hw'⟩
  have hRη : μ.real R ≤ η := by
    have h1 : 1 - η ≤ μ.real K := by
      rw [measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hKμ.le
    have h2 : μ.real K ≤ μ.real (⋃ i, W i) := measureReal_mono hKW
    have h3 : μ.real R = 1 - μ.real (⋃ i, W i) :=
      probReal_compl_eq_one_sub (MeasurableSet.iUnion hWm)
    linarith
  have hsplit (a : A) : part μ R a + ∑ i, part μ (P i) a = α a := by
    rw [← hα a, ← integral_add_compl (MeasurableSet.iUnion hPm) (integrable_ev μ a),
      integral_iUnion_fintype hPm hdisj fun _ => (integrable_ev μ a).integrableOn, hRP, add_comm]
    rfl
  -- the pieces, with the small one first
  let Q : Fin (t.card + 1) → Set (StateSpace A) := Fin.cons R P
  refine ⟨t.card + 1, fun i => part μ (Q i) ∘ j, fun i => (part_isPos μ _).comp j, ?_, ?_⟩
  · funext b
    rw [Finset.sum_apply, Fin.sum_univ_succ]
    exact hsplit (j b)
  intro β hβ hβe d hd
  have hsmall : ‖β 0 d - part μ R d‖ ≤ 2 * (η * M) := by
    have he0 : β 0 ∘ j = part μ R ∘ j := hβe 0
    have h1 : (β 0 1).re = μ.real R := by
      have := congrFun he0 1
      simp only [Function.comp_apply, map_one, part_one] at this
      rw [this, Complex.ofReal_re]
    have h2 := (hβ 0).norm_le d
    have h3 := (part_isPos μ R).norm_le d
    rw [part_one, Complex.ofReal_re] at h3
    rw [h1] at h2
    have h4 : μ.real R * ‖d‖ ≤ η * M := by
      have := hdM d hd
      gcongr
    exact (norm_sub_le _ _).trans (by linarith)
  have hbig (i : Fin t.card) :
      ‖β i.succ d - part μ (P i) d‖ ≤ 2 * (ε / 8) * μ.real (P i) :=
    piece_close μ (hG (e.symm i).1) (fun w hw b hb => (hw.1 b hb).le) (hβ _) (hβe i.succ) hd
  have hmass : ∑ i, μ.real (P i) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hdisj hPm]
    exact measureReal_le_one
  have hdiff : (∑ i, β i d) - α d =
      (β 0 d - part μ R d) + ∑ i : Fin t.card, (β i.succ d - part μ (P i) d) := by
    rw [← hsplit d, Fin.sum_univ_succ, Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  calc _ ≤ ‖β 0 d - part μ R d‖ + ∑ i : Fin t.card, ‖β i.succ d - part μ (P i) d‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
    _ ≤ 2 * (η * M) + ∑ i : Fin t.card, 2 * (ε / 8) * μ.real (P i) := by
        gcongr with i; exact hbig i
    _ = 2 * (η * M) + 2 * (ε / 8) * ∑ i, μ.real (P i) := by rw [Finset.mul_sum]
    _ ≤ 2 * (ε / 8) + 2 * (ε / 8) * 1 := by gcongr
    _ < ε := by linarith

end NuclearCase
