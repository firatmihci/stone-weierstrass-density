import NuclearCase.Wep

/-!
# Sanity checks

* The hypotheses of the theorems can be satisfied together.
* Without separation the statement is false: diagonal matrices in `M₂(ℂ)`.
* `MC` is neither always true nor always false.
-/

set_option maxSynthPendingDepth 3

open scoped ComplexOrder Cardinal CStarAlgebra
open Set Topology MeasureTheory TopologicalSpace

namespace NuclearCase

universe u

instance isClosed_top (A : Type u) [CStarAlgebra A] :
    IsClosed ((⊤ : StarSubalgebra ℂ A) : Set A) := isClosed_univ

/-- The whole algebra as a subalgebra of itself always has the map `F`. -/
theorem hasBidualMap_top (A : Type u) [CStarAlgebra A] :
    HasBidualMap (⊤ : StarSubalgebra ℂ A).subtype := by
  let F : A →ₗ[ℂ] StrongDual ℂ (StrongDual ℂ (⊤ : StarSubalgebra ℂ A)) :=
    { toFun := fun a => NormedSpace.inclusionInDoubleDual ℂ _ ⟨a, trivial⟩
      map_add' := fun a b => map_add (NormedSpace.inclusionInDoubleDual ℂ _)
        (⟨a, trivial⟩ : (⊤ : StarSubalgebra ℂ A)) ⟨b, trivial⟩
      map_smul' := fun z a => map_smul (NormedSpace.inclusionInDoubleDual ℂ _) z
        (⟨a, trivial⟩ : (⊤ : StarSubalgebra ℂ A)) }
  exact ⟨F, fun b => rfl, fun a g hg => hg.nonneg ⟨a, trivial⟩⟩

/-- All hypotheses of `eq_top_of_MC` hold together, for every separable `A`,
with `B = A` and `κ = ℵ₀`. -/
theorem hypotheses_satisfiable (A : Type u) [CStarAlgebra A] [SeparableSpace A] :
    MC.{u} ℵ₀ ∧ DensityLE (⊤ : StarSubalgebra ℂ A) ℵ₀ ∧
    (∀ f ∈ pureStates A, ∀ g ∈ pureStates A, (∀ b ∈ (⊤ : StarSubalgebra ℂ A), f b = g b) → f = g) ∧
    HasBidualMap (⊤ : StarSubalgebra ℂ A).subtype := by
  refine ⟨MC_aleph0, ?_, fun f _ g _ h => funext fun a => h a trivial, hasBidualMap_top A⟩
  obtain ⟨s, hs, hd⟩ := exists_countable_dense (⊤ : StarSubalgebra ℂ A)
  exact ⟨s, hd, Cardinal.mk_le_aleph0_iff.mpr hs⟩

/-- Matrix algebras are nuclear in the sense used here. -/
theorem isNuclear_matrix (n : ℕ) : IsNuclear (CStarMatrix (Fin n) (Fin n) ℂ) := by
  intro s ε hε
  let i : CStarMatrix (Fin n) (Fin n) ℂ →CP CStarMatrix (Fin n) (Fin n) ℂ :=
    { LinearMap.id with map_cstarMatrix_nonneg' := fun k M hM => hM }
  have h1 : ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial (CStarMatrix (Fin n) (Fin n) ℂ) with h | h
    · rw [Subsingleton.elim (1 : CStarMatrix (Fin n) (Fin n) ℂ) 0, norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_one).le
  refine ⟨n, i, i, h1, h1, fun b _ => ?_⟩
  change ‖b - b‖ < ε
  rwa [sub_self, norm_zero]

/-- `B(H)` has the weak expectation property in the sense used here. -/
theorem hasWEP_BH (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    HasWEP (H →L[ℂ] H) :=
  ⟨H, inferInstance, inferInstance, inferInstance, StarAlgHom.id ℂ _,
    (NormedSpace.inclusionInDoubleDual ℂ (H →L[ℂ] H)).toLinearMap, fun _ => rfl,
    fun S _ hg => hg.nonneg S⟩

/-- (MC_𝔠) is false: the points cover `[0,1]`. So `MC` is a real restriction. -/
theorem not_MC_continuum : ¬ MC.{0} 𝔠 := by
  intro h
  refine h unitInterval volume ?_ unitInterval (fun x => {x}) ?_
    (fun x => isClosed_singleton) (fun x => measure_singleton x) ?_
  · obtain ⟨b, hbc, -, hb⟩ := exists_countable_basis unitInterval
    exact ⟨b, hb, (Cardinal.mk_le_aleph0_iff.mpr hbc).trans Cardinal.aleph0_le_continuum⟩
  · exact (Cardinal.mk_set_le _).trans Cardinal.mk_real.le
  · exact iUnion_of_singleton _

/-- `M₂(ℂ)`. -/
abbrev M2 := CStarMatrix (Fin 2) (Fin 2) ℂ

/-- The diagonal matrices. -/
def diag2 : StarSubalgebra ℂ M2 where
  carrier := {M | M 0 1 = 0 ∧ M 1 0 = 0}
  mul_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    constructor <;> simp [CStarMatrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    constructor <;> simp [h1, h2, h3, h4]
  algebraMap_mem' z := by
    constructor <;> simp [Algebra.algebraMap_eq_smul_one]
  star_mem' := by
    rintro a ⟨h1, h2⟩
    constructor <;> simp [CStarMatrix.star_apply, h1, h2]

instance : IsClosed (diag2 : Set M2) := by
  have hc (p q : Fin 2) : Continuous fun M : M2 => M p q :=
    (continuous_apply q).comp (continuous_apply p)
  exact (isClosed_eq (hc 0 1) continuous_const).inter (isClosed_eq (hc 1 0) continuous_const)

theorem diag2_ne_top : diag2 ≠ ⊤ := by
  intro h
  have : (CStarMatrix.ofMatrix !![0, 1; 0, 0] : M2) ∈ diag2 := h ▸ trivial
  exact one_ne_zero (this.1 : (1 : ℂ) = 0)

/-- Diagonal matrix with given entries. -/
def mkDiag (x y : ℂ) : diag2 := ⟨CStarMatrix.ofMatrix !![x, 0; 0, y], rfl, rfl⟩

theorem hasBidualMap_diag2 : HasBidualMap diag2.subtype := by
  let D : M2 →ₗ[ℂ] diag2 :=
    { toFun := fun M => mkDiag (M 0 0) (M 1 1)
      map_add' := fun M N => by
        apply Subtype.ext
        ext p q
        fin_cases p <;> fin_cases q <;> simp [mkDiag]
      map_smul' := fun z M => by
        apply Subtype.ext
        ext p q
        fin_cases p <;> fin_cases q <;> simp [mkDiag] }
  refine ⟨(NormedSpace.inclusionInDoubleDual ℂ diag2).toLinearMap ∘ₗ D, fun b => ?_,
    fun a g hg => ?_⟩
  · have : D (diag2.subtype b) = b := by
      obtain ⟨b, h1, h2⟩ := b
      apply Subtype.ext
      ext p q
      fin_cases p <;> fin_cases q
      · rfl
      · exact h1.symm
      · exact h2.symm
      · rfl
    rw [LinearMap.comp_apply, this]
    rfl
  · change 0 ≤ g (D (star a * a))
    let r (i : Fin 2) : ℝ := ‖a 0 i‖ ^ 2 + ‖a 1 i‖ ^ 2
    have hr (i : Fin 2) : (star a * a) i i = ((√(r i) : ℝ) : ℂ) * ((√(r i) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), CStarMatrix.mul_apply,
        Fin.sum_univ_two]
      simp only [r, CStarMatrix.star_apply, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    have : D (star a * a) = star (mkDiag (√(r 0) : ℝ) (√(r 1) : ℝ)) *
        mkDiag (√(r 0) : ℝ) (√(r 1) : ℝ) := by
      apply Subtype.ext
      ext p q
      change (mkDiag ((star a * a) 0 0) ((star a * a) 1 1) : M2) p q = _
      rw [hr, hr]
      fin_cases p <;> fin_cases q <;>
        simp [mkDiag, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two]
    rw [this]
    exact hg.nonneg _

/-- **Separation cannot be dropped.** Diagonal matrices in `M₂(ℂ)` satisfy
every other hypothesis of `eq_top_of_MC`, but not the conclusion. -/
theorem separation_needed :
    ¬ ∀ (A : Type) [CStarAlgebra A] (κ : Cardinal.{0}), ℵ₀ ≤ κ → MC κ →
      ∀ (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)], DensityLE B κ →
        HasBidualMap B.subtype → B = ⊤ := by
  intro h
  have : SeparableSpace diag2 := by
    have : SecondCountableTopology M2 :=
      inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
    infer_instance
  obtain ⟨s, hs, hd⟩ := exists_countable_dense diag2
  exact diag2_ne_top (h M2 ℵ₀ le_rfl MC_aleph0 diag2 ⟨s, hd, Cardinal.mk_le_aleph0_iff.mpr hs⟩
    hasBidualMap_diag2)

/-- Consequently the diagonal matrices do not separate the pure states of
`M₂(ℂ)`: the separation hypothesis is not vacuous. -/
theorem diag2_not_separating :
    ¬ ∀ f ∈ pureStates M2, ∀ g ∈ pureStates M2, (∀ b ∈ diag2, f b = g b) → f = g := by
  intro h
  have : SecondCountableTopology M2 :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  obtain ⟨s, hs, hd⟩ := exists_countable_dense diag2
  exact diag2_ne_top (eq_top_of_MC le_rfl MC_aleph0 diag2
    ⟨s, hd, Cardinal.mk_le_aleph0_iff.mpr hs⟩ h hasBidualMap_diag2)

end NuclearCase
