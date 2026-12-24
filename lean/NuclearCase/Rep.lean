import NuclearCase.Defs

/-!
# Vector functionals, a Radon-Nikodym lemma and Schur's lemma

Everything here concerns one unital *-representation `ρ : C → B(H)`.
`Dominating f` is the usual form of purity: a positive functional dominated
by a multiple of `f` is a multiple of `f`.
-/

set_option linter.style.haveILetI false

open scoped ComplexOrder InnerProductSpace InnerProduct
open Set

namespace NuclearCase

variable {C : Type*} [CStarAlgebra C]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The vector functional `c ↦ ⟪η, ρ(c) η⟫`. -/
noncomputable def vec (ρ : C →⋆ₐ[ℂ] (H →L[ℂ] H)) (η : H) (c : C) : ℂ := ⟪η, ρ c η⟫_ℂ

variable (ρ : C →⋆ₐ[ℂ] (H →L[ℂ] H))

theorem rep_mul (a b : C) (x : H) : ρ (a * b) x = ρ a (ρ b x) := by
  rw [map_mul]; rfl

theorem rep_adj (c : C) (x y : H) : ⟪ρ (star c) x, y⟫_ℂ = ⟪x, ρ c y⟫_ℂ := by
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem rep_adj' (c : C) (x y : H) : ⟪ρ c x, y⟫_ℂ = ⟪x, ρ (star c) y⟫_ℂ := by
  rw [← rep_adj, star_star]

theorem vec_star_mul (η : H) (c : C) : vec ρ η (star c * c) = ((‖ρ c η‖ ^ 2 : ℝ) : ℂ) := by
  rw [vec, rep_mul, ← rep_adj', inner_self_eq_norm_sq_to_K]
  norm_cast

theorem vec_isPos (η : H) : IsPos (vec ρ η) := by
  refine ⟨⟨fun a b => ?_, fun z a => ?_⟩, fun a => ?_⟩
  · simp [vec, inner_add_right]
  · simp [vec, inner_smul_right]
  · rw [vec_star_mul]
    exact_mod_cast sq_nonneg ‖ρ a η‖

theorem vec_one (η : H) : vec ρ η 1 = ((‖η‖ ^ 2 : ℝ) : ℂ) := by
  simpa using vec_star_mul ρ η 1

/-- `f` is pure up to normalisation: what it dominates is a multiple of it. -/
def Dominating (f : C → ℂ) : Prop :=
  ∀ θ : C → ℂ, IsPos θ → ∀ k : ℝ, (∀ c, (θ (star c * c)).re ≤ k * (f (star c * c)).re) →
    ∃ t : ℂ, θ = t • f

/-- Radon-Nikodym: a positive functional dominated by a vector functional is
given by a selfadjoint operator in the commutant. -/
theorem exists_commutant (η : H) {θ : C → ℂ} (hθ : IsPos θ) (k : ℝ)
    (hk : ∀ c, (θ (star c * c)).re ≤ k * (vec ρ η (star c * c)).re) :
    ∃ T : H →L[ℂ] H, IsSelfAdjoint T ∧ (∀ c, Commute T (ρ c)) ∧
      ∀ c, θ c = ⟪T η, ρ c η⟫_ℂ := by
  letI := CStarAlgebra.spectralOrder C
  haveI := CStarAlgebra.spectralOrderedRing C
  let t := hθ.toPLM
  have ht (c : C) : t c = θ c := rfl
  let e₀ : C →ₗ[ℂ] H :=
    { toFun := fun c => ρ c η
      map_add' := fun a b => by simp
      map_smul' := fun z a => by simp }
  let K : Submodule ℂ H := (LinearMap.range e₀).topologicalClosure
  have hKc : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace K := hKc.completeSpace_coe
  have hmem (c : C) : ρ c η ∈ K := Submodule.le_topologicalClosure _ ⟨c, rfl⟩
  let e : C →ₗ[ℂ] K := e₀.codRestrict K hmem
  have hed : DenseRange e := by
    intro x
    rw [closure_subtype]
    have hx : (x : H) ∈ closure (range e₀) := x.2
    refine closure_mono ?_ hx
    rintro _ ⟨c, rfl⟩
    exact ⟨e c, ⟨c, rfl⟩, rfl⟩
  let π := t.gnsStarAlgHom
  let f : C →ₗ[ℂ] t.GNS :=
    { toFun := fun c => ((t.toPreGNS c : t.PreGNS) : t.GNS)
      map_add' := fun a b => by rw [map_add, UniformSpace.Completion.coe_add]
      map_smul' := fun z a => by rw [map_smul, UniformSpace.Completion.coe_smul]; rfl }
  have hfin (a b : C) : ⟪f a, f b⟫_ℂ = θ (star a * b) := by
    change ⟪((t.toPreGNS a : t.PreGNS) : t.GNS), ((t.toPreGNS b : t.PreGNS) : t.GNS)⟫_ℂ = _
    rw [UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]
    rfl
  have hπf (b c : C) : π b (f c) = f (b * c) := by
    change t.gnsStarAlgHom b ((t.toPreGNS c : t.PreGNS) : t.GNS) = _
    simp [f]
  have hbound (c : C) : ‖f c‖ ≤ √k * ‖e c‖ := by
    have h1 : ‖f c‖ ^ 2 = (θ (star c * c)).re := by
      rw [← hfin, inner_self_eq_norm_sq_to_K]
      norm_cast
    have h2 : (vec ρ η (star c * c)).re = ‖e c‖ ^ 2 := by
      rw [vec_star_mul, Complex.ofReal_re]; rfl
    have h3 := hk c
    rw [← h1, h2] at h3
    rcases le_or_gt 0 k with hk0 | hk0
    · rw [← Real.sqrt_sq (norm_nonneg (f c)), ← Real.sqrt_sq (norm_nonneg (e c)),
        ← Real.sqrt_mul hk0]
      exact Real.sqrt_le_sqrt h3
    · have : ‖f c‖ ^ 2 ≤ 0 := h3.trans (mul_nonpos_of_nonpos_of_nonneg hk0.le (sq_nonneg _))
      have : ‖f c‖ = 0 := by
        have h0 := le_antisymm this (sq_nonneg _)
        exact pow_eq_zero_iff (two_ne_zero) |>.mp h0
      rw [this]
      positivity
  let V : K →L[ℂ] t.GNS := f.extendOfNorm e
  have hV (c : C) : V (e c) = f c := LinearMap.extendOfNorm_eq hed ⟨_, hbound⟩ c
  have hinv (b : C) (x : H) (hx : x ∈ K) : ρ b x ∈ K := by
    have : K ≤ K.comap (ρ b).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_ (hKc.preimage (ρ b).continuous)
      rintro _ ⟨c, rfl⟩
      change ρ b (ρ c η) ∈ K
      rw [← rep_mul]
      exact hmem _
    exact this hx
  have hinter (b : C) (x : K) : V ⟨ρ b x, hinv b x x.2⟩ = π b (V x) := by
    have hc1 : Continuous fun x : K => (⟨ρ b x, hinv b x x.2⟩ : K) :=
      ((ρ b).continuous.comp continuous_subtypeVal).subtype_mk _
    refine hed.induction_on x (isClosed_eq (V.continuous.comp hc1)
      ((π b).continuous.comp V.continuous)) fun c => ?_
    have : (⟨ρ b (e c : H), hinv b _ (e c).2⟩ : K) = e (b * c) := by
      apply Subtype.ext
      change ρ b (ρ c η) = ρ (b * c) η
      rw [map_mul]; rfl
    rw [this, hV, hV, hπf]
  let W : H →L[ℂ] t.GNS := V ∘L K.orthogonalProjectionOnto
  have hW (b : C) (x : H) : W (ρ b x) = π b (W x) := by
    change V _ = π b (V _)
    rw [← hinter]
    congr 1
    apply Subtype.ext
    change K.starProjection (ρ b x) = ρ b (K.starProjection x)
    refine Submodule.eq_starProjection_of_mem_orthogonal' (hinv b _ (Submodule.coe_mem _))
      (z := ρ b (x - K.starProjection x)) ?_ (by rw [← map_add, add_sub_cancel])
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [← rep_adj]
    exact K.sub_starProjection_mem_orthogonal x _ (hinv _ _ hu)
  have hWη (c : C) : W (ρ c η) = f c := by
    rw [← hV]
    change V _ = V _
    congr 1
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e c)
  refine ⟨W† ∘L W, ?_, fun c => ?_, fun c => ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff']
    simp [ContinuousLinearMap.adjoint_comp]
  · ext x
    refine ext_inner_right ℂ fun y => ?_
    change ⟪(W†) (W (ρ c x)), y⟫_ℂ = ⟪ρ c ((W†) (W x)), y⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, rep_adj', ContinuousLinearMap.adjoint_inner_left,
      hW, hW]
    exact rep_adj' π c _ _
  · change _ = ⟪(W†) (W η), ρ c η⟫_ℂ
    have h1 : W η = f 1 := by simpa using hWη 1
    rw [ContinuousLinearMap.adjoint_inner_left, hWη, h1, hfin]
    simp

/-- The commutant is trivial. -/
def Irr : Prop := ∀ T : H →L[ℂ] H, (∀ c, Commute T (ρ c)) → ∃ z : ℂ, ∀ x, T x = z • x

variable {ρ}

theorem Irr.dominating (h : Irr ρ) (η : H) : Dominating (vec ρ η) := by
  intro θ hθ k hk
  obtain ⟨T, -, hT, he⟩ := exists_commutant ρ η hθ k hk
  obtain ⟨z, hz⟩ := h T hT
  refine ⟨star z, funext fun c => ?_⟩
  rw [he, hz, inner_smul_left]
  rfl

theorem Irr.denseRange (h : Irr ρ) {η : H} (hη : η ≠ 0) : DenseRange fun c => ρ c η := by
  let e₀ : C →ₗ[ℂ] H :=
    { toFun := fun c => ρ c η
      map_add' := fun a b => by simp
      map_smul' := fun z a => by simp }
  let K : Submodule ℂ H := (LinearMap.range e₀).topologicalClosure
  have hKc : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace K := hKc.completeSpace_coe
  have hinv (b : C) (x : H) (hx : x ∈ K) : ρ b x ∈ K := by
    have : K ≤ K.comap (ρ b).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_ (hKc.preimage (ρ b).continuous)
      rintro _ ⟨c, rfl⟩
      change ρ b (ρ c η) ∈ K
      rw [← rep_mul]
      exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩
    exact this hx
  obtain ⟨z, hz⟩ := h K.starProjection fun b => by
    ext x
    change K.starProjection (ρ b x) = ρ b (K.starProjection x)
    refine Submodule.eq_starProjection_of_mem_orthogonal' (hinv b _ (Submodule.coe_mem _))
      (z := ρ b (x - K.starProjection x)) ?_ (by rw [← map_add, add_sub_cancel])
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [← rep_adj]
    exact K.sub_starProjection_mem_orthogonal x _ (hinv _ _ hu)
  have hηK : η ∈ K := Submodule.le_topologicalClosure _ ⟨1, by simp [e₀]⟩
  have h1 := hz η
  rw [Submodule.starProjection_eq_self_iff.mpr hηK] at h1
  have hz1 : z = 1 := by
    have : (z - 1) • η = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hη)
  intro x
  have hx := hz x
  rw [hz1, one_smul, Submodule.starProjection_eq_self_iff] at hx
  exact hx

/-- Polarisation: if every `ζ + z η` has a vector functional proportional to
that of the cyclic vector `η`, then `ζ` is a multiple of `η`. -/
theorem proportional {η ζ : H} (hη : DenseRange fun c => ρ c η)
    (h : ∀ z : ℂ, ∃ t : ℂ, vec ρ (ζ + z • η) = t • vec ρ η) : ∃ μ : ℂ, ζ = μ • η := by
  obtain ⟨t0, h0⟩ := h 0
  obtain ⟨t1, h1⟩ := h 1
  obtain ⟨t2, h2⟩ := h Complex.I
  let μ : ℂ := ((t1 - t0 - 1) + Complex.I * (t2 - t0 - 1)) / 2
  have key (c : C) : ⟪η, ρ c ζ⟫_ℂ = μ * vec ρ η c := by
    have e0 := congrFun h0 c
    have e1 := congrFun h1 c
    have e2 := congrFun h2 c
    simp only [vec, zero_smul, add_zero, one_smul, Pi.smul_apply, smul_eq_mul, map_add, map_smul,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      at e0 e1 e2
    simp only [vec, μ]
    linear_combination (1/2) * (e1 - e0) + (Complex.I / 2) * (e2 - e0) +
      ((⟪η, ρ c ζ⟫_ℂ - ⟪ζ, ρ c η⟫_ℂ + Complex.I * ⟪η, ρ c η⟫_ℂ) / 2) * Complex.I_mul_I
  refine ⟨μ, sub_eq_zero.mp ?_⟩
  have horth : ∀ x : H, ⟪x, ζ - μ • η⟫_ℂ = 0 := by
    intro x
    refine hη.induction_on x (isClosed_eq (by fun_prop) continuous_const) fun c => ?_
    have h3 := key (star c)
    simp only [vec] at h3
    rw [inner_sub_right, inner_smul_right, rep_adj', rep_adj', h3, sub_self]
  exact inner_self_eq_zero.mp (horth _)

/-- **Schur.** A cyclic vector with a dominating vector functional forces a
trivial commutant. -/
theorem irr_of_dominating {ξ : H} (hξ : DenseRange fun c => ρ c ξ)
    (hd : Dominating (vec ρ ξ)) : Irr ρ := by
  intro T hT
  have hvec (S : H →L[ℂ] H) (hS : ∀ c, Commute S (ρ c)) : ∃ t : ℂ, vec ρ (S ξ) = t • vec ρ ξ := by
    refine hd _ (vec_isPos ρ _) (‖S‖ ^ 2) fun c => ?_
    rw [vec_star_mul, vec_star_mul, Complex.ofReal_re, Complex.ofReal_re, ← mul_pow]
    have : ρ c (S ξ) = S (ρ c ξ) := (congrArg (fun R : H →L[ℂ] H => R ξ) (hS c).eq).symm
    rw [this]
    gcongr
    exact S.le_opNorm _
  obtain ⟨μ, hμ⟩ := proportional (ζ := T ξ) hξ fun z => by
    have := hvec (T + z • 1) fun c => (hT c).add_left ((Commute.one_left _).smul_left z)
    simpa using this
  refine ⟨μ, fun x => ?_⟩
  refine hξ.induction_on x (isClosed_eq T.continuous (continuous_const_smul μ)) fun c => ?_
  have : T (ρ c ξ) = ρ c (T ξ) := congrArg (fun R : H →L[ℂ] H => R ξ) (hT c).eq
  rw [this, hμ, map_smul]

/-- In an irreducible representation, vectors with the same vector functional
are proportional. -/
theorem Irr.proportional (h : Irr ρ) {η ζ : H} (hη : η ≠ 0) (he : vec ρ ζ = vec ρ η) :
    ∃ μ : ℂ, ζ = μ • η := by
  refine NuclearCase.proportional (h.denseRange hη) fun z => ?_
  refine h.dominating η _ (vec_isPos ρ _) (2 + 2 * ‖z‖ ^ 2) fun c => ?_
  have h1 : ‖ρ c ζ‖ ^ 2 = ‖ρ c η‖ ^ 2 := by
    have := congrFun he (star c * c)
    rw [vec_star_mul, vec_star_mul] at this
    exact_mod_cast this
  rw [vec_star_mul, vec_star_mul, Complex.ofReal_re, Complex.ofReal_re, map_add, map_smul]
  have h2 := parallelogram_law_with_norm ℂ (ρ c ζ) (z • ρ c η)
  rw [norm_smul] at h2
  nlinarith [mul_self_nonneg ‖ρ c ζ - z • ρ c η‖]

end NuclearCase
