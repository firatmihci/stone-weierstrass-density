import NuclearCase.Final

/-!
# Stage 2: finite return and an additive positive extension give `B = A`
-/

open scoped ComplexOrder
open Set

namespace NuclearCase

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Finite return at the state `α`: for finitely many test elements and a
tolerance there is a finite positive decomposition of `α|_B` such that every
choice of positive extensions of the pieces adds up to something close to
`α` on the test elements. -/
def FiniteReturn (j : B →⋆ₐ[ℂ] A) (α : A → ℂ) : Prop :=
  ∀ (s : Finset A) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (γ : Fin n → B → ℂ),
    (∀ i, IsPos (γ i)) ∧ ∑ i, γ i = α ∘ j ∧
    ∀ β : Fin n → A → ℂ, (∀ i, IsPos (β i)) → (∀ i, β i ∘ j = γ i) →
      ∀ d ∈ s, ‖(∑ i, β i d) - α d‖ < ε

/-- An additive choice of positive extensions of positive functionals. -/
def HasAdditiveExtension (j : B →⋆ₐ[ℂ] A) : Prop :=
  ∃ E : (B → ℂ) → (A → ℂ), (∀ g, IsPos g → IsPos (E g)) ∧
    (∀ g h, IsPos g → IsPos h → E (g + h) = E g + E h) ∧ ∀ g, IsPos g → E g ∘ j = g

/-- A positive linear map `F : A → B**` with `F ∘ j` the canonical inclusion.
The bidual is the Banach space bidual, and an element of it is positive when
it is nonnegative on all positive functionals of `B`. -/
def HasBidualMap (j : B →⋆ₐ[ℂ] A) : Prop :=
  ∃ F : A →ₗ[ℂ] StrongDual ℂ (StrongDual ℂ B),
    (∀ b, F (j b) = NormedSpace.inclusionInDoubleDual ℂ B b) ∧
    ∀ a, ∀ g : StrongDual ℂ B, IsPos (g : B → ℂ) → 0 ≤ F (star a * a) g

/-- A positive functional as an element of the dual. -/
noncomputable def IsPos.toDual {g : B → ℂ} (hg : IsPos g) : StrongDual ℂ B :=
  ⟨IsLinearMap.mk' g hg.lin, hg.continuous⟩

/-- Composition with `F` is an additive positive extension operator. -/
theorem HasBidualMap.hasAdditiveExtension {j : B →⋆ₐ[ℂ] A} (h : HasBidualMap j) :
    HasAdditiveExtension j := by
  classical
  obtain ⟨F, hF, hpos⟩ := h
  refine ⟨fun g a => if hg : IsPos g then F a hg.toDual else 0, ?_, ?_, ?_⟩
  · intro g hg
    simp only [hg, dite_true]
    refine ⟨⟨fun a b => ?_, fun z a => ?_⟩, fun a => hpos a hg.toDual hg⟩
    · rw [map_add]; rfl
    · rw [map_smul]; rfl
  · intro g h hg hh
    funext a
    simp only [hg, hh, hg.add hh, dite_true, Pi.add_apply]
    rw [← map_add]
    rfl
  · intro g hg
    funext b
    simp only [hg, dite_true, Function.comp_apply, hF]
    rfl

/-- **Stage 2.** -/
theorem surjective_of_finiteReturn (j : B →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (hE : HasAdditiveExtension j) (hret : ∀ α ∈ states A, FiniteReturn j α) :
    Function.Surjective j := by
  obtain ⟨E, hpos, hadd, hres⟩ := hE
  have hzero : E 0 = 0 := by
    have := hadd 0 0 IsPos.zero IsPos.zero
    rw [add_zero] at this
    exact left_eq_add.mp this
  have hsum {n : ℕ} (γ : Fin n → B → ℂ) (hγ : ∀ i, IsPos (γ i)) (s : Finset (Fin n)) :
      E (∑ i ∈ s, γ i) = ∑ i ∈ s, E (γ i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        hadd _ _ (hγ i) (IsPos.sum s fun k _ => hγ k), ih]
  have key (α) (hα : α ∈ states A) : α = E (α ∘ j) := by
    funext d
    refine (eq_of_norm_sub_le_zero (le_of_forall_pos_le_add fun ε hε => ?_)).symm
    obtain ⟨n, γ, hγ, hs, hclose⟩ := hret α hα {d} ε hε
    have := hclose (fun i => E (γ i)) (fun i => hpos _ (hγ i)) (fun i => hres _ (hγ i)) d
      (by simp)
    rw [← hs, hsum γ hγ, Finset.sum_apply, zero_add]
    exact this.le
  refine surjective_of_determined j hj fun f hf g hg h => ?_
  rw [key f hf, key g hg, h]

end NuclearCase
