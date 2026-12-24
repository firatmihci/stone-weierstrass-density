import Mathlib

/-!
# Positive functionals and states as functions

Functionals are kept as plain functions `A → ℂ`, so that sums and convex
combinations are pointwise and the topology is pointwise convergence (the
weak* topology). Positivity is `0 ≤ f (a* a)`; no order on `A` is needed in
the statements.
-/

set_option linter.style.haveILetI false

open scoped ComplexOrder
open Set

namespace NuclearCase

noncomputable section

/-- A positive linear functional on a unital C*-algebra. -/
structure IsPos {A : Type*} [CStarAlgebra A] (f : A → ℂ) : Prop where
  lin : IsLinearMap ℂ f
  nonneg : ∀ a, 0 ≤ f (star a * a)

/-- The state space, with the topology of pointwise convergence. -/
def states (A : Type*) [CStarAlgebra A] : Set (A → ℂ) := {f | IsPos f ∧ f 1 = 1}

/-- Pure states: the extreme points of the state space. -/
def pureStates (A : Type*) [CStarAlgebra A] : Set (A → ℂ) := extremePoints ℝ (states A)

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

namespace IsPos

variable {f g : A → ℂ}

/-- The corresponding bundled positive map, for the spectral order. -/
def toPLM (hf : IsPos f) :
    letI := CStarAlgebra.spectralOrder A
    A →ₚ[ℂ] ℂ :=
  letI := CStarAlgebra.spectralOrder A
  haveI := CStarAlgebra.spectralOrderedRing A
  { IsLinearMap.mk' f hf.lin with
    monotone' := by
      intro a b hab
      obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hab)
      have h := hf.nonneg c
      rw [← hc] at h
      have hs := (IsLinearMap.mk' f hf.lin).map_sub b a
      simp only [IsLinearMap.mk'_apply] at hs
      rw [hs] at h
      exact sub_nonneg.mp h }

theorem norm_le (hf : IsPos f) (a : A) : ‖f a‖ ≤ (f 1).re * ‖a‖ := by
  letI := CStarAlgebra.spectralOrder A
  haveI := CStarAlgebra.spectralOrderedRing A
  have h := (hf.toPLM.toPositiveContinuousLinearMap).toContinuousLinearMap.le_opNorm a
  have h1 := PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one
    (hf.toPLM.toPositiveContinuousLinearMap)
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re] at h2
  rw [h2] at h
  exact h

theorem map_sub (hf : IsPos f) (a b : A) : f (a - b) = f a - f b :=
  (IsLinearMap.mk' f hf.lin).map_sub a b

theorem continuous (hf : IsPos f) : Continuous f := by
  have : LipschitzWith (f 1).re.toNNReal f := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm, ← hf.map_sub]
    exact (hf.norm_le _).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  exact this.continuous

theorem one_nonneg (hf : IsPos f) : 0 ≤ f 1 := by simpa using hf.nonneg 1

theorem eq_zero (hf : IsPos f) (h : f 1 = 0) : f = 0 := by
  funext a
  simpa [h] using hf.norm_le a

theorem add (hf : IsPos f) (hg : IsPos g) : IsPos (f + g) where
  lin := ((IsLinearMap.mk' f hf.lin) + (IsLinearMap.mk' g hg.lin)).isLinear
  nonneg a := add_nonneg (hf.nonneg a) (hg.nonneg a)

theorem zero : IsPos (0 : A → ℂ) where
  lin := (0 : A →ₗ[ℂ] ℂ).isLinear
  nonneg _ := le_rfl

theorem smul (hf : IsPos f) {r : ℝ} (hr : 0 ≤ r) : IsPos (r • f) where
  lin := by
    refine ⟨fun a b => ?_, fun z a => ?_⟩
    · simp [hf.lin.map_add]
    · simp only [Pi.smul_apply, hf.lin.map_smul]
      rw [smul_comm]
  nonneg a := smul_nonneg hr (hf.nonneg a)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → A → ℂ} (h : ∀ i ∈ s, IsPos (F i)) :
    IsPos (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem comp (hf : IsPos f) (j : B →⋆ₐ[ℂ] A) : IsPos (f ∘ j) where
  lin := ((IsLinearMap.mk' f hf.lin) ∘ₗ (j : B →ₐ[ℂ] A).toLinearMap).isLinear
  nonneg b := by simpa [← map_star, ← map_mul] using hf.nonneg (j b)

/-- Normalise a positive functional. -/
theorem normalize (hf : IsPos f) (h : f 1 ≠ 0) : ((f 1).re)⁻¹ • f ∈ states A := by
  have h1 := Complex.nonneg_iff.mp hf.one_nonneg
  have h2 : f 1 = ((f 1).re : ℂ) := Complex.ext rfl (by simp [← h1.2])
  have h3 : (f 1).re ≠ 0 := fun h0 => h (by rw [h2, h0]; simp)
  refine ⟨hf.smul (inv_nonneg.mpr h1.1), ?_⟩
  rw [Pi.smul_apply, Complex.real_smul]
  nth_rw 2 [h2]
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ h3, Complex.ofReal_one]

end IsPos

theorem states_norm_le {f : A → ℂ} (hf : f ∈ states A) (a : A) : ‖f a‖ ≤ ‖a‖ := by
  simpa [hf.2] using hf.1.norm_le a

theorem states_comp {f : A → ℂ} (hf : f ∈ states A) (j : B →⋆ₐ[ℂ] A) : f ∘ j ∈ states B :=
  ⟨hf.1.comp j, by simp [hf.2]⟩

theorem convex_states : Convex ℝ (states A) := by
  intro f hf g hg a b ha hb hab
  refine ⟨(hf.1.smul ha).add (hg.1.smul hb), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, hf.2, hg.2]
  rw [← add_smul, hab, one_smul]

theorem isClosed_states : IsClosed (states A) := by
  have ev (a : A) : Continuous (fun g : A → ℂ ↦ g a) := continuous_apply a
  have : states A = (⋂ a, ⋂ b, {f : A → ℂ | f (a + b) = f a + f b}) ∩
      (⋂ z : ℂ, ⋂ a, {f : A → ℂ | f (z • a) = z • f a}) ∩
      (⋂ a, {f : A → ℂ | 0 ≤ f (star a * a)}) ∩ {f | f 1 = 1} := by
    ext f
    simp only [states, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  rw [this]
  refine (((isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_eq (ev _) ((ev a).add (ev b))).inter (isClosed_iInter fun z => isClosed_iInter fun a =>
    isClosed_eq (ev _) ((ev a).const_smul z))).inter (isClosed_iInter fun a => ?_)).inter
    (isClosed_eq (ev 1) continuous_const)
  exact isClosed_le continuous_const (ev _)

theorem isCompact_states : IsCompact (states A) := by
  have hc : IsCompact (univ.pi fun a : A ↦ Metric.closedBall (0 : ℂ) ‖a‖) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  refine hc.of_isClosed_subset isClosed_states fun f hf a _ ↦ ?_
  simpa using states_norm_le hf a

/-- Extension of states along an injective unital *-homomorphism. -/
theorem exists_state_extension (j : B →⋆ₐ[ℂ] A) (hj : Function.Injective j) {g : B → ℂ}
    (hg : g ∈ states B) : ∃ f ∈ states A, f ∘ j = g := by
  let e := LinearEquiv.ofInjective (j : B →ₐ[ℂ] A).toLinearMap hj
  have hen (y : LinearMap.range (j : B →ₐ[ℂ] A).toLinearMap) : ‖e.symm y‖ = ‖y‖ := by
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply]
    exact (NonUnitalStarAlgHom.norm_map j hj b).symm
  let g' : StrongDual ℂ (LinearMap.range (j : B →ₐ[ℂ] A).toLinearMap) :=
    ((IsLinearMap.mk' g hg.1.lin) ∘ₗ e.symm.toLinearMap).mkContinuous 1 fun y => by
      rw [one_mul, ← hen]
      exact states_norm_le hg _
  obtain ⟨F, hF, hn⟩ := exists_extension_norm_eq _ g'
  have hFj (b : B) : F (j b) = g b := by
    have h := hF (e b)
    have h2 : g' (e b) = g b := by
      change g (e.symm (e b)) = g b
      rw [e.symm_apply_apply]
    rw [h2] at h
    exact h
  have h1 : F 1 = 1 := by rw [← map_one j, hFj, hg.2]
  have hle : ‖F‖ ≤ 1 := by
    rw [hn]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  have : Nontrivial A := ⟨1, 0, fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1⟩
  have hge : 1 ≤ ‖F‖ := by
    have := F.le_opNorm 1
    rwa [h1, norm_one, CStarRing.norm_one, mul_one] at this
  letI := CStarAlgebra.spectralOrder A
  haveI := CStarAlgebra.spectralOrderedRing A
  have hm : Monotone F := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr
    (by rw [h1, le_antisymm hle hge, Complex.ofReal_one])
  refine ⟨F, ⟨⟨F.toLinearMap.isLinear, fun a => ?_⟩, h1⟩, funext hFj⟩
  simpa using hm (star_mul_self_nonneg a)

omit [CStarAlgebra A] [CStarAlgebra B] in
/-- Restriction to a smaller algebra is continuous for pointwise convergence. -/
theorem continuous_restrict (j : B → A) : Continuous fun f : A → ℂ => f ∘ j :=
  continuous_pi fun b => continuous_apply (j b)

/-- Pure states extend to pure states: an extreme point of the compact fibre
of extensions is extreme in the whole state space. -/
theorem exists_pure_extension (j : B →⋆ₐ[ℂ] A) (hj : Function.Injective j) {g : B → ℂ}
    (hg : g ∈ pureStates B) : ∃ f ∈ pureStates A, f ∘ j = g := by
  let F := states A ∩ {z | z ∘ j = g}
  have face : IsExtreme ℝ (states A) F := by
    refine ⟨inter_subset_left, ?_⟩
    rintro x hx y hy z hz ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hx, (mem_extremePoints_iff_left.mp hg).2 _ (states_comp hx j) _ (states_comp hy j) ?_⟩
    exact ⟨a, b, ha, hb, hab, hz.2⟩
  have hc : IsCompact F := isCompact_states.inter_right
    (isClosed_eq (continuous_restrict j) continuous_const)
  obtain ⟨f₀, hf₀, he⟩ := exists_state_extension j hj (extremePoints_subset hg)
  obtain ⟨f, hf⟩ := hc.extremePoints_nonempty ⟨f₀, hf₀, he⟩
  exact ⟨f, face.extremePoints_subset_extremePoints hf, (extremePoints_subset hf).2⟩

end

end NuclearCase
