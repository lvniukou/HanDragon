import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Detecting nonzero connective objects in the derived category

We index homology by nonnegative integers, using cohomological degree
`-j` for homological degree `j`. A shift by one lowers this index by one.
-/

open CategoryTheory CategoryTheory.Limits DerivedCategory
namespace Han

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The cohomology of a shift is cohomology one degree higher. -/
noncomputable def shiftHomology (X : DerivedCategory C) (n : ℤ) :
    (homologyFunctor C n).obj (X⟦(1 : ℤ)⟧) ≅ (homologyFunctor C (n + 1)).obj X :=
  ((homologyFunctor C 0).shiftIso 1 n (n + 1) (add_comm 1 n)).app X

/-- In negative cohomological degrees, the shift changes j + 1 to j. -/
noncomputable def shiftHomologySucc (X : DerivedCategory C) (j : ℕ) :
    (homologyFunctor C (-((j + 1 : ℕ) : ℤ))).obj (X⟦(1 : ℤ)⟧) ≅
      (homologyFunctor C (-(j : ℤ))).obj X :=
  ((homologyFunctor C 0).shiftIso 1 (-((j + 1 : ℕ) : ℤ)) (-(j : ℤ)) (by omega)).app X

/-- The homology functors jointly detect zero objects. Apply their
isomorphism criterion to the zero endomorphism of X. -/
theorem isZero_iff_homology (X : DerivedCategory C) :
    IsZero X ↔ ∀ i : ℤ, IsZero ((homologyFunctor C i).obj X) := by
  refine ⟨fun hX i => (homologyFunctor C i).map_isZero hX, fun h => ?_⟩
  have : IsIso (0 : X ⟶ X) :=
    (DerivedCategory.isIso_iff C _).mpr (fun i => (h i).isIso (h i) _)
  exact IsZero.of_mono_zero X X

/-- If all positive cohomology vanishes, a nonzero object has a nonzero
homology object in some nonnegative homological degree. -/
theorem exists_nonzero_homology (X : DerivedCategory C) (hX : ¬ IsZero X)
    (hpos : ∀ i : ℤ, 0 < i → IsZero ((homologyFunctor C i).obj X)) :
    ∃ j : ℕ, ¬ IsZero ((homologyFunctor C (-(j : ℤ))).obj X) := by
  by_contra! h
  apply hX
  rw [isZero_iff_homology]
  intro i
  by_cases hi : 0 < i
  · exact hpos i hi
  · have e : -((-i).toNat : ℤ) = i := by omega
    rw [← e]
    exact h _

end Han
