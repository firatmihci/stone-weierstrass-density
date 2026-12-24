import NuclearCase.Rep

/-!
# Stage 3: consequences of separating the pure states

If `B` separates the pure states of `A`, then a pure state of `A` restricts to
a pure state of `B`, and no other state of `A` has the same restriction.
-/

set_option linter.style.haveILetI false

open scoped ComplexOrder InnerProductSpace
open Set

namespace NuclearCase

universe u

variable {A : Type u} {B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- `B` separates the pure states of `A`. -/
def SeparatesPure (j : B →⋆ₐ[ℂ] A) : Prop :=
  ∀ f ∈ pureStates A, ∀ g ∈ pureStates A, f ∘ j = g ∘ j → f = g

theorem IsPos.sub_of_le {f s : A → ℂ} (hf : IsPos f) (hs : IsPos s)
    (h : ∀ a, (s (star a * a)).re ≤ (f (star a * a)).re) : IsPos (f - s) := by
  refine ⟨((IsLinearMap.mk' f hf.lin) - (IsLinearMap.mk' s hs.lin)).isLinear, fun a => ?_⟩
  have h1 := Complex.nonneg_iff.mp (hf.nonneg a)
  have h2 := Complex.nonneg_iff.mp (hs.nonneg a)
  rw [Complex.nonneg_iff, Pi.sub_apply, Complex.sub_re, Complex.sub_im, ← h1.2, ← h2.2]
  exact ⟨sub_nonneg.mpr (h a), by simp⟩

theorem dominating_of_pure {f : A → ℂ} (hf : f ∈ pureStates A) : Dominating f := by
  intro θ hθ k hk
  obtain ⟨hfs, hext⟩ := mem_extremePoints_iff_left.mp hf
  by_cases h0 : θ 1 = 0
  · exact ⟨0, by rw [hθ.eq_zero h0, zero_smul]⟩
  have h1 := Complex.nonneg_iff.mp hθ.one_nonneg
  let K : ℝ := max k 0 + (θ 1).re + 1
  have hK : 0 < K := by have := le_max_right k 0; have := h1.1; positivity
  have hs : IsPos (K⁻¹ • θ) := hθ.smul (inv_nonneg.mpr hK.le)
  have hg : IsPos (f - K⁻¹ • θ) := hfs.1.sub_of_le hs fun a => by
    have h2 := (Complex.nonneg_iff.mp (hfs.1.nonneg a)).1
    have h3 : (θ (star a * a)).re ≤ K * (f (star a * a)).re :=
      (hk a).trans (mul_le_mul_of_nonneg_right
        ((le_max_left k 0).trans (by have := h1.1; simp only [K]; linarith)) h2)
    rw [Pi.smul_apply, Complex.smul_re, smul_eq_mul, inv_mul_le_iff₀ hK]
    exact h3
  have hs1 : (K⁻¹ • θ) 1 ≠ 0 := by
    rw [Pi.smul_apply]
    exact smul_ne_zero (inv_ne_zero hK.ne') h0
  let m : ℝ := ((K⁻¹ • θ) 1).re
  have hm : m = K⁻¹ * (θ 1).re := by simp [m]
  have hθ1 : 0 < (θ 1).re :=
    lt_of_le_of_ne h1.1 fun h => h0 (Complex.ext h.symm (by simp [← h1.2]))
  have hm0 : 0 < m := by rw [hm]; positivity
  have hm1 : m < 1 := by
    rw [hm, inv_mul_lt_iff₀ hK]
    have := le_max_right k 0
    simp only [K]; linarith
  have hg1 : ((f - K⁻¹ • θ) 1).re = 1 - m := by
    rw [Pi.sub_apply, Complex.sub_re, hfs.2, Complex.one_re]
  have hg1' : (f - K⁻¹ • θ) 1 ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hg1; linarith
  have key := hext _ (hs.normalize hs1) _ (hg.normalize hg1') (by
    refine ⟨m, 1 - m, hm0, by linarith, by ring, ?_⟩
    rw [hg1]
    change m • m⁻¹ • _ + _ = _
    rw [smul_inv_smul₀ hm0.ne', smul_inv_smul₀ (by linarith : (1 - m) ≠ 0)]
    abel)
  change m⁻¹ • K⁻¹ • θ = f at key
  refine ⟨((K * m : ℝ) : ℂ), ?_⟩
  rw [← key]
  funext a
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  field_simp

theorem pure_of_dominating {f : A → ℂ} (hf : f ∈ states A) (hd : Dominating f) :
    f ∈ pureStates A := by
  refine mem_extremePoints_iff_left.mpr ⟨hf, ?_⟩
  rintro g hg h hh ⟨a, b, ha, hb, -, he⟩
  obtain ⟨t, ht⟩ := hd g hg.1 a⁻¹ fun c => by
    rw [le_inv_mul_iff₀ ha, ← he]
    have := (Complex.nonneg_iff.mp (hh.1.nonneg c)).1
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.smul_re, smul_eq_mul]
    have := mul_nonneg hb.le this
    linarith
  have h1 := congrFun ht 1
  rw [Pi.smul_apply, hg.2, hf.2, smul_eq_mul, mul_one] at h1
  rw [ht, ← h1, one_smul]

/-- The GNS triple of a state. -/
theorem exists_gns {f : A → ℂ} (hf : IsPos f) : ∃ (H : Type u) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H),
    vec ρ ξ = f ∧ DenseRange fun a => ρ a ξ := by
  letI := CStarAlgebra.spectralOrder A
  haveI := CStarAlgebra.spectralOrderedRing A
  let t := hf.toPLM
  have hπ (a : A) : t.gnsStarAlgHom a ((t.toPreGNS 1 : t.PreGNS) : t.GNS) =
      ((t.toPreGNS a : t.PreGNS) : t.GNS) := by simp
  refine ⟨t.GNS, inferInstance, inferInstance, inferInstance, t.gnsStarAlgHom,
    ((t.toPreGNS 1 : t.PreGNS) : t.GNS), ?_, ?_⟩
  · funext a
    rw [vec, hπ, UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]
    simp only [PositiveLinearMap.ofPreGNS_toPreGNS, star_one, one_mul]
    rfl
  · simp only [hπ]
    change Dense (range ((fun x : t.PreGNS => (x : t.GNS)) ∘ t.toPreGNS))
    rw [t.toPreGNS.surjective.range_comp]
    exact UniformSpace.Completion.denseRange_coe

/-- **Stage 3a.** A pure state of `A` restricts to a pure state of `B`. -/
theorem restrict_pure {j : B →⋆ₐ[ℂ] A} (hsep : SeparatesPure j) {f : A → ℂ}
    (hf : f ∈ pureStates A) : f ∘ j ∈ pureStates B := by
  have hfs : f ∈ states A := extremePoints_subset hf
  refine pure_of_dominating (states_comp hfs j) fun θ hθ k hk => ?_
  obtain ⟨H, _, _, _, ρ, ξ, hvec, hcyc⟩ := exists_gns hfs.1
  have hirr : Irr ρ := irr_of_dominating hcyc (hvec ▸ dominating_of_pure hf)
  let σ : B →⋆ₐ[ℂ] (H →L[ℂ] H) := ρ.comp j
  have hσ : vec σ ξ = f ∘ j := by rw [← hvec]; rfl
  rw [← hσ] at hk ⊢
  obtain ⟨T, hsa, hcomm, hθT⟩ := exists_commutant σ ξ hθ k hk
  have hξ : ξ ≠ 0 := by
    rintro rfl
    have := congrFun hvec 1
    rw [hfs.2] at this
    simp [vec] at this
  have hT (x y : H) : ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
    conv_lhs => rw [← ContinuousLinearMap.isSelfAdjoint_iff'.mp hsa]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  have hTσ (b : B) (x : H) : σ b (T x) = T (σ b x) :=
    (congrArg (fun R : H →L[ℂ] H => R x) (hcomm b).eq).symm
  let u := ξ + Complex.I • T ξ
  let v := ξ - Complex.I • T ξ
  have hB : vec σ u = vec σ v := by
    funext b
    simp only [vec, u, v, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hTσ, hT,
      Complex.conj_I]
    ring
  have hB1 : ‖u‖ = ‖v‖ := by
    have := congrFun hB 1
    rw [vec_one, vec_one] at this
    have h2 : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  have huv : u + v = (2 : ℂ) • ξ := by simp only [u, v]; module
  have hu : u ≠ 0 := by
    intro hu
    have hv : v = 0 := by rw [← norm_eq_zero, ← hB1, hu, norm_zero]
    rw [hu, hv, add_zero] at huv
    exact hξ ((smul_eq_zero.mp huv.symm).resolve_left two_ne_zero)
  have hv : v ≠ 0 := by rw [← norm_ne_zero_iff, ← hB1, norm_ne_zero_iff]; exact hu
  have hpure (x : H) (hx : x ≠ 0) :
      ((vec ρ x 1).re)⁻¹ • vec ρ x ∈ pureStates A := by
    have h1 : (vec ρ x 1).re = ‖x‖ ^ 2 := by rw [vec_one, Complex.ofReal_re]
    have hn : 0 < ‖x‖ ^ 2 := by positivity
    have h0 : vec ρ x 1 ≠ 0 := fun h => by rw [h, Complex.zero_re] at h1; linarith
    refine pure_of_dominating ((vec_isPos ρ x).normalize h0) fun θ hθ k hk => ?_
    rw [h1] at hk ⊢
    obtain ⟨t, ht⟩ := hirr.dominating x θ hθ (k * (‖x‖ ^ 2)⁻¹) fun c => by
      have := hk c
      rwa [Pi.smul_apply, Complex.smul_re, smul_eq_mul, ← mul_assoc] at this
    refine ⟨t * ((‖x‖ ^ 2 : ℝ) : ℂ), ?_⟩
    rw [ht]
    funext a
    have hn' : ((‖x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
    field_simp
  have heq := hsep _ (hpure u hu) _ (hpure v hv) (by
    funext b
    have h1 : vec ρ u (j b) = vec ρ v (j b) := congrFun hB b
    have h2 := congrFun hB 1
    have h3 : vec ρ u 1 = vec ρ v 1 := by simpa [σ, vec] using h2
    change ((vec ρ u 1).re)⁻¹ • vec ρ u (j b) = ((vec ρ v 1).re)⁻¹ • vec ρ v (j b)
    rw [h1, h3])
  have h3 : vec ρ u 1 = vec ρ v 1 := by rw [vec_one, vec_one, hB1]
  rw [h3] at heq
  have hne : ((vec ρ v 1).re)⁻¹ ≠ 0 := by
    rw [vec_one, Complex.ofReal_re]
    positivity
  obtain ⟨z, hz⟩ := hirr.proportional hv (smul_right_injective _ hne heq)
  have hz1 : (1 - z) • ξ = (-(Complex.I * (1 + z))) • T ξ := by
    have : ξ + Complex.I • T ξ = z • (ξ - Complex.I • T ξ) := hz
    rw [← sub_eq_zero] at this ⊢
    rw [← this]
    module
  have hz2 : 1 + z ≠ 0 := by
    intro h
    have hz' : z = -1 := by linear_combination h
    rw [h, mul_zero, neg_zero, zero_smul, hz'] at hz1
    refine hξ ((smul_eq_zero.mp hz1).resolve_left ?_)
    norm_num
  have hTξ : T ξ = (-(Complex.I * (1 + z)))⁻¹ • (1 - z) • ξ := by
    rw [hz1, inv_smul_smul₀]
    exact neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hz2)
  refine ⟨star ((-(Complex.I * (1 + z)))⁻¹ * (1 - z)), funext fun b => ?_⟩
  rw [hθT, hTξ, smul_smul, inner_smul_left]
  rfl

/-- **Stage 3b.** A state of `A` with the same restriction as a pure state is
that pure state. -/
theorem unique_extension {j : B →⋆ₐ[ℂ] A} (hsep : SeparatesPure j) {f g : A → ℂ}
    (hf : f ∈ pureStates A) (hg : g ∈ states A) (he : g ∘ j = f ∘ j) : g = f := by
  have hp := restrict_pure hsep hf
  let F := states A ∩ {z | z ∘ j = f ∘ j}
  have face : IsExtreme ℝ (states A) F := by
    refine ⟨inter_subset_left, ?_⟩
    rintro x hx y hy z hz ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hx, (mem_extremePoints_iff_left.mp hp).2 _ (states_comp hx j) _ (states_comp hy j) ?_⟩
    exact ⟨a, b, ha, hb, hab, hz.2⟩
  have hc : IsCompact F := isCompact_states.inter_right
    (isClosed_eq (continuous_restrict j) continuous_const)
  have hcv : Convex ℝ F := by
    refine convex_states.inter ?_
    intro x hx y hy a b _ _ hab
    change x ∘ j = f ∘ j at hx
    change y ∘ j = f ∘ j at hy
    change a • (x ∘ j) + b • (y ∘ j) = f ∘ j
    rw [hx, hy, ← add_smul, hab, one_smul]
  have sub : extremePoints ℝ F ⊆ {f} := fun z hz =>
    hsep z (face.extremePoints_subset_extremePoints hz) f hf (extremePoints_subset hz).2
  have hsub : F ⊆ {f} := by
    rw [← closure_convexHull_extremePoints hc hcv]
    exact closure_minimal (convexHull_min sub (convex_singleton f)) isClosed_singleton
  exact hsub ⟨hg, he⟩

/-- **Stage 3c.** A pure state of `B` has exactly one state extension to `A`,
and it is pure. -/
theorem existsUnique_extension {j : B →⋆ₐ[ℂ] A} (hj : Function.Injective j)
    (hsep : SeparatesPure j) {g : B → ℂ} (hg : g ∈ pureStates B) :
    ∃ f ∈ pureStates A, f ∘ j = g ∧ ∀ h ∈ states A, h ∘ j = g → h = f := by
  obtain ⟨f, hf, hfg⟩ := exists_pure_extension j hj hg
  exact ⟨f, hf, hfg, fun h hh he => unique_extension hsep hf hh (he.trans hfg.symm)⟩

end NuclearCase
