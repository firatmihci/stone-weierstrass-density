import NuclearCase.Nuclear

/-!
# The weak expectation property

Step 5 of the text: a *-representation `π : B → B(H)` extends to a positive
map `A → B(H)` (Arveson; here obtained from the finite dimensional case by an
ultrafilter limit of forms), and composing with a weak expectation
`B(H) → B**` gives the map `F`.
-/

set_option linter.style.haveILetI false

open scoped ComplexOrder InnerProductSpace Cardinal
open Set Filter Topology

namespace NuclearCase

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A linear family of sesquilinear forms, positive on positive elements. -/
structure IsPosForm (k : A → H → H → ℂ) : Prop where
  lin : ∀ x y, IsLinearMap ℂ fun a => k a x y
  add_left : ∀ a x x' y, k a (x + x') y = k a x y + k a x' y
  smul_left : ∀ a (z : ℂ) x y, k a (z • x) y = star z * k a x y
  add_right : ∀ a x y y', k a x (y + y') = k a x y + k a x y'
  smul_right : ∀ a (z : ℂ) x y, k a x (z • y) = z * k a x y
  pos : ∀ a x, 0 ≤ k (star a * a) x x

namespace IsPosForm

variable {k : A → H → H → ℂ}

omit [CompleteSpace H] in
theorem isPos (hk : IsPosForm k) (x : H) : IsPos fun a => k a x x :=
  ⟨hk.lin x x, fun a => hk.pos a x⟩

omit [CompleteSpace H] in
theorem polar (hk : IsPosForm k) (a : A) (x y : H) :
    k a x y = (k a (x + y) (x + y) - k a (x + (-1 : ℂ) • y) (x + (-1 : ℂ) • y)
      - Complex.I * k a (x + Complex.I • y) (x + Complex.I • y)
      + Complex.I * k a (x + (-Complex.I) • y) (x + (-Complex.I) • y)) / 4 := by
  simp only [hk.add_left, hk.add_right, hk.smul_left, hk.smul_right, star_neg, star_one,
    Complex.star_def, Complex.conj_I]
  linear_combination ((k a x y - k a y x) / 2) * Complex.I_mul_I

end IsPosForm

/-- The compression to the span of finitely many vectors. -/
theorem exists_form (j : B →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (F : Finset H) :
    ∃ k : A → H → H → ℂ, IsPosForm k ∧
      ∀ x ∈ F, ∀ y ∈ F, ∀ b, k (j b) x y = ⟪x, π b y⟫_ℂ := by
  let K : Submodule ℂ H := Submodule.span ℂ (F : Set H)
  haveI : FiniteDimensional ℂ K := FiniteDimensional.span_finset ℂ F
  let e := stdOrthonormalBasis ℂ K
  let c (p q : Fin (Module.finrank ℂ K)) : B →ₗ[ℂ] ℂ :=
    { toFun := fun b => ⟪(e p : H), π b (e q)⟫_ℂ
      map_add' := fun a b => by simp [inner_add_right]
      map_smul' := fun z a => by simp [inner_smul_right] }
  obtain ⟨c', hc', hpos⟩ := exists_coeff_extension j hj c fun Y => by
    have h (k p q) : c p q (star (Y k p) * Y k q) = ⟪π (Y k p) (e p), π (Y k q) (e q)⟫_ℂ := by
      change ⟪(e p : H), π (star (Y k p) * Y k q) (e q)⟫_ℂ = _
      rw [rep_mul, rep_adj']
    simp only [map_sum, h]
    have h2 : ∑ p, ∑ q, ∑ k, ⟪π (Y k p) (e p), π (Y k q) (e q)⟫_ℂ =
        ∑ k, ⟪∑ p, π (Y k p) (e p), ∑ q, π (Y k q) (e q)⟫_ℂ := by
      simp only [sum_inner, inner_sum]
      calc _ = ∑ p, ∑ k, ∑ q, ⟪π (Y k p) (e p), π (Y k q) (e q)⟫_ℂ :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ k, ∑ p, ∑ q, ⟪π (Y k p) (e p), π (Y k q) (e q)⟫_ℂ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [h2]
    refine Finset.sum_nonneg fun k _ => ?_
    have h3 (v : H) : 0 ≤ ⟪v, v⟫_ℂ := by
      rw [show ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) from
        (inner_self_eq_norm_sq_to_K v).trans (by norm_cast)]
      exact Complex.zero_le_real.mpr (sq_nonneg _)
    exact h3 _
  refine ⟨fun a x y => ∑ p, ∑ q, ⟪x, (e p : H)⟫_ℂ * ⟪(e q : H), y⟫_ℂ * c' p q a,
    ⟨fun x y => ⟨fun a b => ?_, fun z a => ?_⟩, fun a x x' y => ?_, fun a z x y => ?_,
      fun a x y y' => ?_, fun a z x y => ?_, fun a x => ?_⟩, fun x hx y hy b => ?_⟩
  · simp only [map_add, mul_add, Finset.sum_add_distrib]
  · simp only [map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  · simp only [inner_add_left, add_mul, Finset.sum_add_distrib]
  · simp only [inner_smul_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [Complex.star_def]; ring
  · simp only [inner_add_right, mul_add, add_mul, Finset.sum_add_distrib]
  · simp only [inner_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  · have := hpos (fun q => ⟪(e q : H), x⟫_ℂ) a
    simpa only [Complex.star_def, inner_conj_symm] using this
  · have hexp (v : H) (hv : v ∈ F) : v = ∑ p, ⟪(e p : H), v⟫_ℂ • (e p : H) := by
      have hvK : v ∈ K := Submodule.subset_span hv
      have := congrArg (Subtype.val : K → H) (e.sum_repr' ⟨v, hvK⟩)
      simpa using this.symm
    have h1 : ⟪x, π b y⟫_ℂ = ∑ p, ∑ q, ⟪x, (e p : H)⟫_ℂ * ⟪(e q : H), y⟫_ℂ *
        ⟪(e p : H), π b (e q)⟫_ℂ := by
      conv_lhs => rw [hexp x hx, hexp y hy]
      simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        inner_conj_symm, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [h1]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hc']; rfl

/-- The limit form on all of `H`. -/
theorem exists_limit_form (j : B →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    ∃ k : A → H → H → ℂ, IsPosForm k ∧ ∀ x y b, k (j b) x y = ⟪x, π b y⟫_ℂ := by
  classical
  choose k hk hkF using exists_form j hj π
  let U : Ultrafilter (Finset H) := Ultrafilter.of atTop
  have hU : (U : Filter (Finset H)) ≤ atTop := Ultrafilter.of_le _
  have hmem (x : H) : ∀ᶠ F in (U : Filter (Finset H)), x ∈ F :=
    hU ((eventually_ge_atTop {x}).mono fun F hF => hF (by simp))
  have hdiag (a : A) (x : H) : ∃ z, Tendsto (fun F => k F a x x) U (𝓝 z) := by
    have h2 : ∀ᶠ F in (U : Filter (Finset H)), k F a x x ∈ Metric.closedBall (0 : ℂ)
        (‖x‖ ^ 2 * ‖a‖) := by
      filter_upwards [hmem x] with F hF
      rw [mem_closedBall_zero_iff]
      have h1 := ((hk F).isPos x).norm_le a
      have h3 : k F 1 x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [← map_one j, hkF F x hF x hF, map_one]
        exact (inner_self_eq_norm_sq_to_K x).trans (by norm_cast)
      rwa [h3, Complex.ofReal_re] at h1
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) (‖x‖ ^ 2 * ‖a‖)).ultrafilter_le_nhds'
      (U.map fun F => k F a x x) h2
    exact ⟨z, hz⟩
  have hall (a : A) (x y : H) : ∃ z, Tendsto (fun F => k F a x y) U (𝓝 z) := by
    obtain ⟨z1, h1⟩ := hdiag a (x + y)
    obtain ⟨z2, h2⟩ := hdiag a (x + (-1 : ℂ) • y)
    obtain ⟨z3, h3⟩ := hdiag a (x + Complex.I • y)
    obtain ⟨z4, h4⟩ := hdiag a (x + (-Complex.I) • y)
    exact ⟨_, ((((h1.sub h2).sub (h3.const_mul Complex.I)).add
      (h4.const_mul Complex.I)).div_const 4).congr fun F => ((hk F).polar a x y).symm⟩
  choose m hm using hall
  have uniq {f g : Finset H → ℂ} {z w : ℂ} (hf : Tendsto f U (𝓝 z)) (hg : Tendsto g U (𝓝 w))
      (h : ∀ F, f F = g F) : z = w := tendsto_nhds_unique hf (hg.congr fun F => (h F).symm)
  refine ⟨m, ⟨fun x y => ⟨fun a b => ?_, fun z a => ?_⟩, fun a x x' y => ?_, fun a z x y => ?_,
      fun a x y y' => ?_, fun a z x y => ?_, fun a x => ?_⟩, fun x y b => ?_⟩
  · exact uniq (hm _ x y) ((hm a x y).add (hm b x y)) fun F => ((hk F).lin x y).map_add a b
  · exact uniq (hm _ x y) ((hm a x y).const_smul z) fun F => ((hk F).lin x y).map_smul z a
  · exact uniq (hm _ _ _) ((hm a x y).add (hm a x' y)) fun F => (hk F).add_left a x x' y
  · exact uniq (hm _ _ _) ((hm a x y).const_mul (star z)) fun F => (hk F).smul_left a z x y
  · exact uniq (hm _ _ _) ((hm a x y).add (hm a x y')) fun F => (hk F).add_right a x y y'
  · exact uniq (hm _ _ _) ((hm a x y).const_mul z) fun F => (hk F).smul_right a z x y
  · exact isClosed_Ici.mem_of_tendsto (hm _ x x) (Eventually.of_forall fun F => (hk F).pos a x)
  · refine tendsto_nhds_unique (hm _ x y) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hmem x, hmem y] with F hx hy
    exact (hkF F x hx y hy b).symm

/-- **Arveson extension for a representation** (positivity only). -/
theorem exists_positive_extension (j : B →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    ∃ P : A →ₗ[ℂ] (H →L[ℂ] H), (∀ b, P (j b) = π b) ∧ ∀ a, ∃ S, P (star a * a) = star S * S := by
  obtain ⟨k, hk, hkj⟩ := exists_limit_form j hj π
  have hone (x : H) : (k 1 x x).re = ‖x‖ ^ 2 := by
    have h3 : k 1 x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← map_one j, hkj, map_one]
      exact (inner_self_eq_norm_sq_to_K x).trans (by norm_cast)
    rw [h3, Complex.ofReal_re]
  have hdiag (a : A) (x : H) : ‖k a x x‖ ≤ ‖x‖ ^ 2 * ‖a‖ := by
    have := (hk.isPos x).norm_le a
    rwa [hone] at this
  have hrough (a : A) (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖k a x y‖ ≤ 4 * ‖a‖ := by
    have hb (z : ℂ) (hz : ‖z‖ = 1) : ‖k a (x + z • y) (x + z • y)‖ ≤ 4 * ‖a‖ := by
      refine (hdiag a _).trans ?_
      have h1 : ‖x + z • y‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, hz, hx, hy]; norm_num
      have h2 : ‖x + z • y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (x + z • y)]
      gcongr
    have h1 := hb 1 (by simp)
    have h2 := hb (-1) (by simp)
    have h3 := hb Complex.I (by simp)
    have h4 := hb (-Complex.I) (by simp)
    rw [one_smul] at h1
    rw [hk.polar, norm_div]
    have h5 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h5, div_le_iff₀ (by norm_num)]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I]
    linarith
  have hbound (a : A) (x y : H) : ‖k a x y‖ ≤ 4 * ‖a‖ * ‖x‖ * ‖y‖ := by
    have hz1 (y : H) : k a 0 y = 0 := by simpa using hk.smul_left a 0 0 y
    have hz2 (x : H) : k a x 0 = 0 := by simpa using hk.smul_right a 0 x 0
    by_cases hx : x = 0
    · simp [hx, hz1]
    by_cases hy : y = 0
    · simp [hy, hz2]
    have hx' : (‖x‖ : ℂ) ≠ 0 := by simpa using hx
    have hy' : (‖y‖ : ℂ) ≠ 0 := by simpa using hy
    have h := hrough a ((‖x‖ : ℂ)⁻¹ • x) ((‖y‖ : ℂ)⁻¹ • y)
      (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (by simpa using hx)])
      (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (by simpa using hy)])
    have hxy : k a x y = (‖x‖ : ℂ) * (‖y‖ : ℂ) * k a ((‖x‖ : ℂ)⁻¹ • x) ((‖y‖ : ℂ)⁻¹ • y) := by
      rw [hk.smul_left, hk.smul_right, Complex.star_def, map_inv₀, Complex.conj_ofReal]
      field_simp
    rw [hxy, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_norm, norm_norm]
    calc _ ≤ ‖x‖ * ‖y‖ * (4 * ‖a‖) := by gcongr
      _ = _ := by ring
  have hop (a : A) : ∃ R : H →L[ℂ] H, ∀ x y, ⟪x, R y⟫_ℂ = k a x y := by
    let f : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ _ _ (k a) (hk.add_left a)
      (fun z x y => hk.smul_left a z x y) (hk.add_right a) (fun z x y => hk.smul_right a z x y)
    let G : H →L⋆[ℂ] H →L[ℂ] ℂ := f.mkContinuous₂ (4 * ‖a‖) (hbound a)
    refine ⟨ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin G),
      fun x y => ?_⟩
    rw [ContinuousLinearMap.adjoint_inner_right,
      InnerProductSpace.continuousLinearMapOfBilin_apply]
    rfl
  choose R hR using hop
  let P : A →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := R
      map_add' := fun a b => by
        ext y
        refine ext_inner_left ℂ fun x => ?_
        rw [hR, (hk.lin x y).map_add, add_apply, inner_add_right, hR, hR]
      map_smul' := fun z a => by
        ext y
        refine ext_inner_left ℂ fun x => ?_
        rw [hR, (hk.lin x y).map_smul, RingHom.id_apply, smul_apply, inner_smul_right, hR]
        rfl }
  refine ⟨P, fun b => ?_, fun a => ?_⟩
  · ext y
    refine ext_inner_left ℂ fun x => ?_
    exact (hR _ x y).trans (hkj x y b)
  · have hpos : 0 ≤ P (star a * a) := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
      intro x
      have h1 : ⟪x, P (star a * a) x⟫_ℂ = k (star a * a) x x := hR _ x x
      have h2 := Complex.nonneg_iff.mp (hk.pos a x)
      have h3 : ⟪P (star a * a) x, x⟫_ℂ = k (star a * a) x x := by
        rw [← inner_conj_symm, h1]
        exact Complex.conj_eq_iff_im.mpr h2.2.symm
      rw [h3]
      exact ⟨Complex.ext rfl (by simpa using h2.2), h2.1⟩
    exact exists_factor hpos

universe u

/-- **The weak expectation property** in the form used: for some
representation `π` of `B` there is a positive linear map `Φ : B(H) → B**` with
`Φ ∘ π` the canonical inclusion. Lance's definition asks for a unital
completely positive (or contractive) such map for the universal
representation, so it implies this. -/
def HasWEP (B : Type u) [CStarAlgebra B] : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (Φ : (H →L[ℂ] H) →ₗ[ℂ] StrongDual ℂ (StrongDual ℂ B)),
    (∀ b, Φ (π b) = NormedSpace.inclusionInDoubleDual ℂ B b) ∧
    ∀ S, ∀ g : StrongDual ℂ B, IsPos (g : B → ℂ) → 0 ≤ Φ (star S * S) g

/-- **Step 5.** -/
theorem HasWEP.hasBidualMap {B : Type u} [CStarAlgebra B] (hB : HasWEP B) (j : B →⋆ₐ[ℂ] A)
    (hj : Function.Injective j) : HasBidualMap j := by
  obtain ⟨H, _, _, _, π, Φ, hΦ, hpos⟩ := hB
  obtain ⟨P, hP, hPpos⟩ := exists_positive_extension j hj π
  refine ⟨Φ ∘ₗ P, fun b => ?_, fun a g hg => ?_⟩
  · rw [LinearMap.comp_apply, hP, hΦ]
  · obtain ⟨S, hS⟩ := hPpos a
    rw [LinearMap.comp_apply, hS]
    exact hpos S g hg

/-- **WEP case.** -/
theorem eq_top_of_WEP {A : Type u} [CStarAlgebra A] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hMC : MC κ) (B : StarSubalgebra ℂ A) [hBc : IsClosed (B : Set A)] (hB : DensityLE B κ)
    (hsep : ∀ f ∈ pureStates A, ∀ g ∈ pureStates A, (∀ b ∈ B, f b = g b) → f = g)
    (hwep : HasWEP B) : B = ⊤ :=
  eq_top_of_MC hκ hMC B hB hsep (hwep.hasBidualMap B.subtype Subtype.val_injective)

/-- **The theorem of the note.** Let `κ` be an infinite cardinal with (MC_κ),
`B` a C*-subalgebra of the unital C*-algebra `A` with the same unit, of
density at most `κ`, which separates the pure states of `A`. If `B` is nuclear
or has the weak expectation property, then `B = A`. -/
theorem main_theorem {A : Type u} [CStarAlgebra A] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hMC : MC κ) (B : StarSubalgebra ℂ A) [hBc : IsClosed (B : Set A)] (hB : DensityLE B κ)
    (hsep : ∀ f ∈ pureStates A, ∀ g ∈ pureStates A, (∀ b ∈ B, f b = g b) → f = g)
    (h : IsNuclear B ∨ HasWEP B) : B = ⊤ :=
  h.elim (eq_top_of_nuclear hκ hMC B hB hsep) (eq_top_of_WEP hκ hMC B hB hsep)

end NuclearCase
