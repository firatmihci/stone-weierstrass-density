import NuclearCase.Covering

/-!
# Stage 6: the combined theorem
-/

open scoped ComplexOrder Cardinal Pointwise
open Set Topology

namespace NuclearCase

universe u

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]

/-- The density character of `X` is at most `κ`. -/
def DensityLE (X : Type u) [TopologicalSpace X] (κ : Cardinal.{u}) : Prop :=
  ∃ S : Set X, Dense S ∧ #S ≤ κ

/-- The theorem for a big algebra whose states are distinguished by at most
`κ` elements. -/
theorem surjective_of_small {κ : Cardinal.{u}} (hMC : MC κ) (hκ : ℵ₀ ≤ κ) {D : Set A}
    (hD : Distinguishes D) (hDκ : #D ≤ κ) (j : B →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (hsep : SeparatesPure j) (hE : HasAdditiveExtension j) : Function.Surjective j := by
  refine surjective_of_finiteReturn j hj hE fun α hα => ?_
  obtain ⟨μ, _, _, hrep, hmax⟩ := exists_maximal_representing hα
  exact finiteReturn_of_measure hsep μ hrep (exists_pure_mem hMC hκ hD hDκ hmax)

theorem mk_monoidClosure_le {M : Type u} [Monoid M] (s : Set M) {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hs : #s ≤ κ) : #(Submonoid.closure s : Set M) ≤ κ := by
  have hsub : (Submonoid.closure s : Set M) ⊆ range fun l : List s => (l.map Subtype.val).prod := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    exact ⟨l.attach.map fun y => ⟨y.1, hl y.1 y.2⟩, by simp⟩
  exact (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_range_le.trans
    ((Cardinal.mk_list_le_max _).trans (max_le hκ hs)))

/-- **Reduction and conclusion**, for an injective unital *-homomorphism
`j : B → A`. -/
theorem surjective_of_MC {κ : Cardinal.{u}} (hMC : MC κ) (hκ : ℵ₀ ≤ κ) (hB : DensityLE B κ)
    (j : B →⋆ₐ[ℂ] A) (hj : Function.Injective j) (hsep : SeparatesPure j)
    (hE : HasAdditiveExtension j) : Function.Surjective j := by
  intro a
  obtain ⟨B₀, hB₀, hB₀κ⟩ := hB
  let M : Set A := j '' B₀ ∪ {a}
  let S₀ : StarSubalgebra ℂ A := StarAlgebra.adjoin ℂ M
  let D : StarSubalgebra ℂ A := S₀.topologicalClosure
  have hDc : IsClosed (D : Set A) := S₀.isClosed_topologicalClosure
  have hS₀D : S₀ ≤ D := S₀.le_topologicalClosure
  have hjcont : Continuous j := (NonUnitalStarAlgHom.isometry j hj).continuous
  have hjD (b : B) : j b ∈ D := by
    have h1 : j b ∈ closure (j '' B₀) := image_closure_subset_closure_image hjcont ⟨b, hB₀ b, rfl⟩
    exact closure_mono (fun x hx => StarAlgebra.subset_adjoin ℂ M (Or.inl hx)) h1
  have haD : a ∈ D := hS₀D (StarAlgebra.subset_adjoin ℂ M (Or.inr rfl))
  let j' : B →⋆ₐ[ℂ] D := j.codRestrict D hjD
  have hjj' : (D.subtype : D → A) ∘ j' = j := rfl
  -- hypotheses pass to `D`
  have hj' : Function.Injective j' := fun x y h => hj (congrArg Subtype.val h)
  have hsep' : SeparatesPure j' := by
    intro f hf g hg h
    obtain ⟨F, hF, rfl⟩ := exists_pure_extension D.subtype Subtype.val_injective hf
    obtain ⟨G, hG, rfl⟩ := exists_pure_extension D.subtype Subtype.val_injective hg
    rw [hsep F hF G hG h]
  have hE' : HasAdditiveExtension j' := by
    obtain ⟨E, h1, h2, h3⟩ := hE
    refine ⟨fun g => E g ∘ D.subtype, fun g hg => (h1 g hg).comp _, fun g h hg hh => ?_,
      fun g hg => h3 g hg⟩
    change E (g + h) ∘ D.subtype = _
    rw [h2 g h hg hh]
    rfl
  -- a small set of monomials distinguishes the states of `D`
  let M' : Set A := M ∪ star M
  let T : Set D := {d | (d : A) ∈ Submonoid.closure M'}
  have hMκ : #M ≤ κ := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    refine (add_le_add (Cardinal.mk_image_le.trans hB₀κ) ?_).trans (Cardinal.add_eq_self hκ).le
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_le_aleph0.trans hκ
  have hM'κ : #M' ≤ κ := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    refine (add_le_add hMκ ?_).trans (Cardinal.add_eq_self hκ).le
    rw [← Set.image_star]
    exact Cardinal.mk_image_le.trans hMκ
  have hTκ : #T ≤ κ :=
    (Cardinal.mk_preimage_of_injective (Subtype.val : D → A) _ Subtype.val_injective).trans
      (mk_monoidClosure_le M' hκ hM'κ)
  have hT : Distinguishes T := by
    intro x hx y hy hxy
    have hspan : ∀ s : A, s ∈ S₀ → ∀ hs : s ∈ D, x ⟨s, hs⟩ = y ⟨s, hs⟩ := by
      intro s hs
      have hs' : s ∈ Submodule.span ℂ (Submonoid.closure M' : Set A) := by
        rw [← Algebra.adjoin_eq_span, ← StarAlgebra.adjoin_toSubalgebra]
        exact hs
      have hTD : ∀ t ∈ Submodule.span ℂ (Submonoid.closure M' : Set A), t ∈ D := by
        intro t ht
        rw [← Algebra.adjoin_eq_span, ← StarAlgebra.adjoin_toSubalgebra] at ht
        exact hS₀D ht
      clear hs
      induction hs' using Submodule.span_induction with
      | mem t ht => exact fun h => hxy ⟨t, h⟩ ht
      | zero =>
        intro h
        have : x (0 : D) = y (0 : D) := by rw [hx.1.lin.map_zero, hy.1.lin.map_zero]
        exact this
      | add s t hs ht ihs iht =>
        intro h
        have := hx.1.lin.map_add ⟨s, hTD s hs⟩ ⟨t, hTD t ht⟩
        rw [ihs, iht, ← hy.1.lin.map_add] at this
        exact this
      | smul c s hs ih =>
        intro h
        have := hx.1.lin.map_smul c ⟨s, hTD s hs⟩
        rw [ih, ← hy.1.lin.map_smul] at this
        exact this
    have hdense : Dense {d : D | (d : A) ∈ S₀} := by
      intro d
      rw [closure_subtype]
      refine closure_mono ?_ d.2
      exact fun s hs => ⟨⟨s, hS₀D hs⟩, hs, rfl⟩
    have := Continuous.ext_on hdense hx.1.continuous hy.1.continuous
      fun d hd => hspan d.1 hd d.2
    exact this
  obtain ⟨b, hb⟩ := surjective_of_small hMC hκ hT hTκ j' hj' hsep' hE' ⟨a, haD⟩
  exact ⟨b, congrArg Subtype.val hb⟩

/-- **Main theorem.** Let `κ` be an infinite cardinal with (MC_κ). Let `B` be a
C*-subalgebra of a unital C*-algebra `A` with the same unit and density at
most `κ`, which separates the pure states of `A`. If there is a positive
linear map `F : A → B**` which is the identity on `B`, then `B = A`. -/
theorem eq_top_of_MC {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hMC : MC κ)
    (B : StarSubalgebra ℂ A) [hBc : IsClosed (B : Set A)] (hB : DensityLE B κ)
    (hsep : ∀ f ∈ pureStates A, ∀ g ∈ pureStates A, (∀ b ∈ B, f b = g b) → f = g)
    (hF : HasBidualMap B.subtype) : B = ⊤ := by
  have h := surjective_of_MC hMC hκ hB B.subtype Subtype.val_injective
    (fun f hf g hg he => hsep f hf g hg fun b hb => congrFun he ⟨b, hb⟩) hF.hasAdditiveExtension
  refine eq_top_iff.mpr fun a _ => ?_
  obtain ⟨b, rfl⟩ := h a
  exact b.2

end NuclearCase
