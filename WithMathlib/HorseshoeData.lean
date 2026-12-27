import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension

/-! A simultaneous lift of three objects and two maps to projective
resolutions, split in every degree, without choosing compatible splittings. -/
open CategoryTheory
namespace Han

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

structure HorseshoeData (E : ShortComplex C) where
  P : ProjectiveResolution E.X₁
  Q : ProjectiveResolution E.X₂
  R : ProjectiveResolution E.X₃
  f : P.complex ⟶ Q.complex
  g : Q.complex ⟶ R.complex
  wf : f ≫ Q.π = P.π ≫ (ChainComplex.single₀ C).map E.f
  wg : g ≫ R.π = Q.π ≫ (ChainComplex.single₀ C).map E.g
  zero : f ≫ g = 0
  split : ∀ n : ℕ, (ShortComplex.mk (f.f n) (g.f n)
    (by simpa using HomologicalComplex.congr_hom zero n)).Splitting

end Han
