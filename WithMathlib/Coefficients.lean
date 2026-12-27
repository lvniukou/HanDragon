import WithMathlib.Hochschild
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The short exact sequence of bimodule coefficients

A two-sided ideal J of a k-algebra A is a submodule of the diagonal
module over A ⊗[k] Aᵐᵒᵖ. Its inclusion and the quotient map give the
coefficient sequence. We also construct the induced complex in each
Hochschild degree. Exactness of that induced complex is a separate issue.
-/

open CategoryTheory MulOpposite
noncomputable section

namespace Han.Coefficients

open Hochschild

universe u

variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
  (J : Ideal A) [J.IsTwoSided]

local instance diagonalAction : Module (Env k A) A := TensorProduct.Algebra.module

/-- Closure under the left and right regular actions gives a submodule over
the enveloping algebra. -/
def submodule : Submodule (Env k A) (diagonal k A) :=
  Subbimodule.mk (R := k) (A := A) (B := Aᵐᵒᵖ) (M := A) J.toAddSubmonoid
    (fun a _ hx => J.mul_mem_left a hx)
    (fun b _ hx => J.mul_mem_right b.unop hx)

theorem mem_submodule (a : A) : a ∈ submodule k A J ↔ a ∈ J := Iff.rfl

def idealModule : ModuleCat.{u} (Env k A) :=
  ModuleCat.of (Env k A) (submodule k A J)

def quotientModule : ModuleCat.{u} (Env k A) :=
  ModuleCat.of (Env k A) ((diagonal k A) ⧸ submodule k A J)

def inclusion : idealModule k A J ⟶ diagonal k A :=
  ModuleCat.ofHom (submodule k A J).subtype

def projection : diagonal k A ⟶ quotientModule k A J :=
  ModuleCat.ofHom (submodule k A J).mkQ

theorem comp_zero : inclusion k A J ≫ projection k A J = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (Submodule.Quotient.mk_eq_zero (submodule k A J)).mpr x.property

def seq : ShortComplex (ModuleCat.{u} (Env k A)) :=
  ShortComplex.mk (inclusion k A J) (projection k A J) (comp_zero k A J)

/-- The coefficient sequence 0 → J → A → A/J → 0 is short exact over Aᵉ. -/
theorem shortExact : (seq k A J).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range (submodule k A J).subtype = LinearMap.ker (submodule k A J).mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  mono_f := (ModuleCat.mono_iff_injective _).mpr (submodule k A J).subtype_injective
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (submodule k A J).mkQ_surjective

/-- Compute the derived action of the zero morphism using the zero map
between projective resolutions. -/
theorem leftDerived_map_zero (n : ℕ) (X Y : ModuleCat.{u} (Env k A)) :
    ((coinvariants k A).leftDerived n).map (0 : X ⟶ Y) = 0 := by
  rw [(coinvariants k A).leftDerived_map_eq n (0 : X ⟶ Y)
    (P := projectiveResolution X) (Q := projectiveResolution Y) 0 (by simp)]
  simp
  exact Limits.zero_comp

theorem hh_comp_zero (n : ℕ) :
    ((coinvariants k A).leftDerived n).map (inclusion k A J) ≫
      ((coinvariants k A).leftDerived n).map (projection k A J) = 0 := by
  rw [← Functor.map_comp, comp_zero, leftDerived_map_zero]

/-- HHₙ(A,J) → HHₙ(A,A) → HHₙ(A,A/J), with the canonical maps. -/
def hhSeq (n : ℕ) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk _ _ (hh_comp_zero k A J n)

end Han.Coefficients
