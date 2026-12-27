import WithMathlib.Hochschild
import WithMathlib.Quiver

/-!
# Rank support of bimodules

For a ranked family of idempotents, upper triangular support is inherited by
submodules. The regular bimodule has this support. Throughout, both actions are
encoded by the left action of the enveloping algebra.
-/

open CategoryTheory TensorProduct MulOpposite Han.Hochschild

noncomputable section
namespace Han.Triangular

attribute [local instance] Han.Hochschild.scalars

universe u v
variable {I : Type v} (k : Type u) [Field k] {A : Type u} [Ring A] [Algebra k A]

/-- The projector onto the (i,j) block of any bimodule. -/
def cut (e : I → A) (i j : I) : Env k A := e i ⊗ₜ[k] op (e j)

/-- Blocks below the rank diagonal are zero. Distinct vertices may have equal rank. -/
def Up (e : I → A) (rank : I → ℕ) (X : ModuleCat.{u} (Env k A)) : Prop :=
  ∀ i j (x : X), cut k e i j • x ≠ 0 → rank i ≤ rank j

variable {e : I → A} {rank : I → ℕ}

theorem diagonal_up (hb : Quiver.Ranked e rank) : Up k e rank (diagonal k A) := by
  intro i j x h
  by_cases hij : i = j
  · exact le_of_eq (congrArg rank hij)
  apply (hb hij (show A from x) ?_).le
  intro hz
  apply h
  change e i * ((show A from x) * e j) = 0
  rwa [← mul_assoc]

variable {k} {X Y Z : ModuleCat.{u} (Env k A)}

theorem up_of_mono (f : X ⟶ Y) [Mono f] (hy : Up k e rank Y) : Up k e rank X := by
  intro i j x h
  apply hy i j (f.hom x)
  rw [← map_smul]
  exact fun hz => h ((ModuleCat.mono_iff_injective f).mp inferInstance
    (hz.trans (map_zero f.hom).symm))

/-- Surjectivity descends to the quotient by commutators for every bimodule. -/
theorem coinvariants_map_epi (f : X ⟶ Y) [Epi f] :
    Epi ((coinvariants k A).map f) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro q
  obtain ⟨y, rfl⟩ := (relations k A Y).mkQ_surjective q
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective f).mp inferInstance y
  exact ⟨(relations k A X).mkQ x, rfl⟩

variable [Fintype I]

theorem sum_cut (k : Type u) [Field k] [Algebra k A]
    (he : CompleteOrthogonalIdempotents e) :
    ∑ i, ∑ j, cut k e i j = 1 := by
  have hop : ∑ j, op (e j) = 1 := by
    change ∑ j, opAddEquiv (e j) = 1
    rw [← map_sum, he.complete]
    rfl
  simp only [cut, ← tmul_sum, hop, ← sum_tmul, he.complete]
  rfl

theorem sum_cut_smul (he : CompleteOrthogonalIdempotents e) (x : X) :
    ∑ i, ∑ j, cut k e i j • x = x := by
  simp only [← Finset.sum_smul, sum_cut k he, one_smul]

end Han.Triangular
