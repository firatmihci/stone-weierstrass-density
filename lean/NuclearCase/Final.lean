import NuclearCase.Defs

/-!
# Stage 1: states determined on the subalgebra force equality

The usual text argument is Hahn-Banach plus the Jordan decomposition of a
selfadjoint functional. Here one separation in `A_sa × A_sa` produces the
two positive functionals at once, so no Jordan decomposition is needed.
-/

set_option linter.style.haveILetI false

open scoped ComplexOrder ComplexStarModule Pointwise
open Set

namespace NuclearCase

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Complexify a real functional on the selfadjoint part. -/
noncomputable def complexify (p : selfAdjoint A →ₗ[ℝ] ℝ) (a : A) : ℂ := ⟨p (ℜ a), p (ℑ a)⟩

theorem complexify_coe (p : selfAdjoint A →ₗ[ℝ] ℝ) (x : selfAdjoint A) :
    complexify p (x : A) = p x := by
  apply Complex.ext
  · change p (ℜ (x : A)) = _
    rw [selfAdjoint.realPart_coe, Complex.ofReal_re]
  · change p (ℑ (x : A)) = _
    rw [selfAdjoint.imaginaryPart_coe, map_zero, Complex.ofReal_im]

theorem complexify_isPos (p : selfAdjoint A →ₗ[ℝ] ℝ)
    (hp : ∀ a : A, 0 ≤ p ⟨star a * a, .star_mul_self a⟩) : IsPos (complexify p) := by
  refine ⟨⟨fun a b => ?_, fun z a => ?_⟩, fun a => ?_⟩
  · apply Complex.ext
    · change p (ℜ (a + b)) = p (ℜ a) + p (ℜ b)
      rw [map_add, map_add]
    · change p (ℑ (a + b)) = p (ℑ a) + p (ℑ b)
      rw [map_add, map_add]
  · rw [smul_eq_mul]
    apply Complex.ext
    · rw [Complex.mul_re]
      change p (ℜ (z • a)) = z.re * p (ℜ a) - z.im * p (ℑ a)
      rw [realPart_smul, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    · rw [Complex.mul_im]
      change p (ℑ (z • a)) = z.re * p (ℑ a) + z.im * p (ℜ a)
      rw [imaginaryPart_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  · have := complexify_coe p ⟨star a * a, .star_mul_self a⟩
    change 0 ≤ complexify p ((⟨star a * a, .star_mul_self a⟩ : selfAdjoint A) : A)
    rw [this]
    exact_mod_cast hp a

/-- If restriction to `B` is injective on states, it is injective on
positive functionals. -/
theorem isPos_determined {j : B →⋆ₐ[ℂ] A}
    (hdet : ∀ f ∈ states A, ∀ g ∈ states A, f ∘ j = g ∘ j → f = g)
    {f g : A → ℂ} (hf : IsPos f) (hg : IsPos g) (h : f ∘ j = g ∘ j) : f = g := by
  have h1 : f 1 = g 1 := by simpa using congrFun h 1
  by_cases h0 : f 1 = 0
  · rw [hf.eq_zero h0, hg.eq_zero (h1 ▸ h0)]
  have hr : (f 1).re ≠ 0 := by
    have h1 := Complex.nonneg_iff.mp hf.one_nonneg
    exact fun hz => h0 (Complex.ext hz (by simp [← h1.2]))
  have he := hdet _ (hf.normalize h0) _ (hg.normalize (h1 ▸ h0)) (by
    funext b
    have := congrFun h b
    simp only [Function.comp_apply, Pi.smul_apply] at this ⊢
    rw [this, h1])
  rw [← h1] at he
  exact smul_right_injective _ (inv_ne_zero hr) he

/-- Separation of a selfadjoint element from `B` by two positive functionals
which agree on `B`. -/
theorem exists_pair (j : B →⋆ₐ[ℂ] A) (hj : Function.Injective j) (x : selfAdjoint A)
    (hx : (x : A) ∉ range j) :
    ∃ f g : A → ℂ, IsPos f ∧ IsPos g ∧ f ∘ j = g ∘ j ∧ f x ≠ g x := by
  letI := CStarAlgebra.spectralOrder A
  haveI := CStarAlgebra.spectralOrderedRing A
  let W : Submodule ℝ (selfAdjoint A) :=
    { carrier := {w | (w : A) ∈ range j}
      add_mem' := by
        rintro a b ⟨c, hc⟩ ⟨d, hd⟩
        exact ⟨c + d, by rw [map_add, hc, hd]; rfl⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro r a ⟨c, hc⟩
        refine ⟨(r : ℂ) • c, ?_⟩
        rw [map_smul, hc]
        simp }
  have hcl : IsClosed (range j) := (NonUnitalStarAlgHom.isometry j hj).isClosedEmbedding.isClosed_range
  have hW : IsClosed (W : Set (selfAdjoint A)) := hcl.preimage continuous_subtypeVal
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW.isOpen_compl x hx
  let P : Set (selfAdjoint A × selfAdjoint A) := {p | 0 ≤ (p.1 : A) ∧ 0 ≤ (p.2 : A)}
  let U := P + Metric.ball (0 : selfAdjoint A × selfAdjoint A) ε
  let F : Set (selfAdjoint A × selfAdjoint A) := (fun w => (w - x, x - w)) '' (W : Set _)
  have hP : Convex ℝ P := by
    intro p hp q hq a b ha hb _
    exact ⟨add_nonneg (smul_nonneg ha hp.1) (smul_nonneg hb hq.1),
      add_nonneg (smul_nonneg ha hp.2) (smul_nonneg hb hq.2)⟩
  have hPU : P ⊆ U := fun p hp => ⟨p, hp, 0, Metric.mem_ball_self hε, add_zero p⟩
  have hFc : Convex ℝ F := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ a b ha hb hab
    refine ⟨a • v + b • w, W.convex hv hw ha hb hab, ?_⟩
    have hxx : x = a • x + b • x := by rw [← add_smul, hab, one_smul]
    apply Prod.ext
    · change a • v + b • w - x = a • (v - x) + b • (w - x)
      nth_rw 1 [hxx]
      module
    · change x - (a • v + b • w) = a • (x - v) + b • (x - w)
      nth_rw 1 [hxx]
      module
  have hdisj : Disjoint U F := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, e, he, rfl⟩ ⟨w, hw, hwe⟩
    have h1 : w - x = p.1 + e.1 := congrArg Prod.fst hwe
    have h2 : x - w = p.2 + e.2 := congrArg Prod.snd hwe
    have he' : max ‖e.1‖ ‖e.2‖ < ε := by simpa [Prod.norm_def] using he
    have hle : ‖x - w‖ ≤ max ‖e.1‖ ‖e.2‖ := by
      have h1' : ((x - w : selfAdjoint A) : A) = -(e.1 : A) - (p.1 : A) := by
        have := congrArg (fun y : selfAdjoint A => -(y : A)) h1
        simp only [AddSubgroupClass.coe_sub, AddMemClass.coe_add] at this ⊢
        rw [← neg_sub, this]
        abel
      have h2' : ((x - w : selfAdjoint A) : A) = (p.2 : A) + (e.2 : A) :=
        congrArg Subtype.val h2
      have := IsSelfAdjoint.norm_le_max_of_le_of_le (a := (e.2 : A))
        (b := ((x - w : selfAdjoint A) : A)) (c := -(e.1 : A))
        (h2' ▸ le_add_of_nonneg_left hp.2) (h1' ▸ sub_le_self _ hp.1)
      rw [norm_neg, max_comm] at this
      exact this
    refine hball (a := w) ?_ hw
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact hle.trans_lt he'
  obtain ⟨Φ, c, hU, hF⟩ := geometric_hahn_banach_open (hP.add (convex_ball 0 ε))
    (Metric.isOpen_ball.add_left) hFc hdisj
  have h0P : (0 : selfAdjoint A × selfAdjoint A) ∈ P := ⟨le_rfl, le_rfl⟩
  have hc : 0 < c := by simpa using hU 0 (hPU h0P)
  have hΦP : ∀ p ∈ P, Φ p ≤ 0 := by
    intro p hp
    by_contra! hpos
    have := hU ((c / Φ p) • p) (hPU ⟨smul_nonneg (by positivity) hp.1,
      smul_nonneg (by positivity) hp.2⟩)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
    exact lt_irrefl _ this
  have hΦF (w) (hw : w ∈ W) : c ≤ Φ (w - x, x - w) := hF _ ⟨w, hw, rfl⟩
  have hΦx : c ≤ Φ (-x, x) := by simpa using hΦF 0 W.zero_mem
  have hΦW (w) (hw : w ∈ W) : Φ (w, -w) = 0 := by
    have key (t : ℝ) : c ≤ t * Φ (w, -w) + Φ (-x, x) := by
      have := hΦF (t • w) (W.smul_mem t hw)
      rw [← smul_eq_mul, ← map_smul, ← map_add]
      convert this using 2
      apply Prod.ext
      · simp [sub_eq_add_neg]
      · simp [sub_eq_add_neg, add_comm]
    by_contra hne
    have := key ((c - 1 - Φ (-x, x)) / Φ (w, -w))
    rw [div_mul_cancel₀ _ hne] at this
    linarith
  let p : selfAdjoint A →ₗ[ℝ] ℝ := -(Φ.toLinearMap ∘ₗ LinearMap.inl ℝ _ _)
  let q : selfAdjoint A →ₗ[ℝ] ℝ := -(Φ.toLinearMap ∘ₗ LinearMap.inr ℝ _ _)
  have hpq (y : selfAdjoint A) : p y - q y = - Φ (y, -y) := by
    change -Φ (y, 0) - -Φ (0, y) = _
    have : ((y, -y) : selfAdjoint A × selfAdjoint A) = (y, 0) - (0, y) := by simp
    rw [this, map_sub]
    ring
  have hsa (b : B) (hb : IsSelfAdjoint b) :
      p ⟨j b, hb.map j⟩ = q ⟨j b, hb.map j⟩ := by
    have := hpq ⟨j b, hb.map j⟩
    rw [hΦW _ ⟨b, rfl⟩] at this
    linarith
  refine ⟨complexify p, complexify q, complexify_isPos p fun a => ?_,
    complexify_isPos q fun a => ?_, ?_, ?_⟩
  · have := hΦP (⟨star a * a, .star_mul_self a⟩, 0) ⟨star_mul_self_nonneg a, le_rfl⟩
    exact neg_nonneg.mpr this
  · have := hΦP (0, ⟨star a * a, .star_mul_self a⟩) ⟨le_rfl, star_mul_self_nonneg a⟩
    exact neg_nonneg.mpr this
  · funext b
    have hr : ℜ (j b) = ⟨j (ℜ b : B), (ℜ b).2.map j⟩ := by
      apply Subtype.ext
      simp only [realPart_apply_coe, map_star, map_add, LinearMapClass.map_smul_of_tower j]
    have hi : ℑ (j b) = ⟨j (ℑ b : B), (ℑ b).2.map j⟩ := by
      apply Subtype.ext
      simp only [imaginaryPart_apply_coe, map_star, map_sub,
        LinearMapClass.map_smul_of_tower j]
    apply Complex.ext
    · change p (ℜ (j b)) = q (ℜ (j b))
      rw [hr]; exact hsa _ (ℜ b).2
    · change p (ℑ (j b)) = q (ℑ (j b))
      rw [hi]; exact hsa _ (ℑ b).2
  · rw [complexify_coe, complexify_coe]
    intro h
    have h' : p x = q x := by exact_mod_cast h
    have h2 := hpq x
    have h3 : Φ (x, -x) = - Φ (-x, x) := by rw [← map_neg]; simp
    linarith

/-- **Stage 1.** If states of `A` are determined by their restriction to
`B`, then `B = A`. -/
theorem surjective_of_determined (j : B →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (hdet : ∀ f ∈ states A, ∀ g ∈ states A, f ∘ j = g ∘ j → f = g) :
    Function.Surjective j := by
  have hsa (x : selfAdjoint A) : (x : A) ∈ range j := by
    by_contra hx
    obtain ⟨f, g, hf, hg, he, hne⟩ := exists_pair j hj x hx
    exact hne (congrFun (isPos_determined hdet hf hg he) x)
  intro a
  obtain ⟨b, hb⟩ := hsa (ℜ a)
  obtain ⟨c, hc⟩ := hsa (ℑ a)
  exact ⟨b + Complex.I • c, by rw [map_add, map_smul, hb, hc, realPart_add_I_smul_imaginaryPart]⟩

end NuclearCase
