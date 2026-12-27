import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Projective covers of short exact sequences

Each step takes the biproduct of projectives over the two endpoints.
The snake lemma ensures that its kernel row is again short exact, so the
same step can be iterated.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
noncomputable section
namespace Han.Horseshoe

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The first two exactness assertions of the snake lemma apply to the
kernel row. Surjectivity on the left kills the connecting morphism. -/
theorem kernel_shortExact {T E : ShortComplex C} (φ : T ⟶ E)
    (hT : T.ShortExact) (hE : E.ShortExact) [Epi φ.τ₁] :
    (kernel φ).ShortExact := by
  let D : ShortComplex.SnakeInput C :=
    { L₀ := kernel φ
      L₁ := T
      L₂ := E
      L₃ := cokernel φ
      v₀₁ := kernel.ι φ
      v₁₂ := φ
      v₂₃ := cokernel.π φ
      w₀₂ := kernel.condition φ
      w₁₃ := cokernel.condition φ
      h₀ := kernelIsKernel φ
      h₃ := cokernelIsCokernel φ
      L₁_exact := hT.exact
      epi_L₁_g := hT.epi_g
      L₂_exact := hE.exact
      mono_L₂_f := hE.mono_f }
  have : Mono D.L₁.f := hT.mono_f
  have : Epi D.v₁₂.τ₁ := ‹Epi φ.τ₁›
  have hz : IsZero D.L₃.X₁ := CokernelCofork.IsColimit.isZero_of_epi D.h₃τ₁
  exact ShortComplex.ShortExact.mk' D.L₀_exact D.mono_L₀_f
    ((D.L₁'.exact_iff_epi (hz.eq_zero_of_tgt D.δ)).mp D.L₁'_exact)

/-- A morphism from a split row of projectives onto a short exact row. -/
structure Cover (E : ShortComplex C) where
  T : ShortComplex C
  splitting : T.Splitting
  p : T ⟶ E
  proj₁ : Projective T.X₁
  proj₂ : Projective T.X₂
  proj₃ : Projective T.X₃
  epi₁ : Epi p.τ₁
  epi₂ : Epi p.τ₂
  epi₃ : Epi p.τ₃

variable [EnoughProjectives C]

/-- Lift the epimorphism over the right endpoint through the quotient
and add the epimorphism over the left endpoint along the inclusion. -/
def cover (E : ShortComplex C) (hE : E.ShortExact) : Cover E := by
  have := hE.epi_g
  let T := ShortComplex.mk
    (biprod.inl : Projective.over E.X₁ ⟶ Projective.over E.X₁ ⊞ Projective.over E.X₃)
    biprod.snd (by simp)
  let s : T.Splitting := ShortComplex.Splitting.ofHasBinaryBiproduct _ _
  let p : T ⟶ E :=
    { τ₁ := Projective.π E.X₁
      τ₂ := biprod.desc (Projective.π E.X₁ ≫ E.f)
        (Projective.factorThru (Projective.π E.X₃) E.g)
      τ₃ := Projective.π E.X₃
      comm₁₂ := by simp [T]
      comm₂₃ := by
        apply biprod.hom_ext'
        · simp [T]
        · simp [T] }
  have : Epi T.g := s.shortExact.epi_g
  have h₁ : Epi p.τ₁ := Projective.π_epi _
  have h₃ : Epi p.τ₃ := Projective.π_epi _
  exact
    { T := T
      splitting := s
      p := p
      proj₁ := Projective.projective_over _
      proj₂ := inferInstanceAs (Projective (Projective.over E.X₁ ⊞ Projective.over E.X₃))
      proj₃ := Projective.projective_over _
      epi₁ := h₁
      epi₂ := ShortComplex.epi_τ₂_of_exact_of_epi p hE.exact
      epi₃ := h₃ }

end Han.Horseshoe
