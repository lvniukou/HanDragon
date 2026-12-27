import WithMathlib.Hochschild
import WithMathlib.Finiteness
import WithMathlib.Concrete
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Restriction to A–S bimodules

Restrict the right action of an A-bimodule along i, or the left action of
an S-bimodule along p. The rings here can be noncommutative. Exactness follows
from the unchanged underlying functions on every short complex.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MulOpposite Han.Hochschild

noncomputable section
namespace Han.Restrictions

/-- Restricting scalars along a possibly noncommutative ring map leaves
the underlying functions of a short complex unchanged. -/
theorem restrict_exact {B C : Type} [Ring B] [Ring C] (h : B →+* C) :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{0} h) ∧
      PreservesFiniteColimits (ModuleCat.restrictScalars.{0} h) := by
  apply ((Functor.exact_tfae (ModuleCat.restrictScalars.{0} h)).out 1 3).mp
  intro D hD
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hD ⊢
  exact hD

section General

variable (k A S : Type) [Field k] [Ring A] [Ring S] [Algebra k A] [Algebra k S]

/-- A left A-action and a commuting right S-action over k. -/
abbrev Mixed := ModuleCat.{0} (A ⊗[k] Sᵐᵒᵖ)

variable {k A S} (i : S →ₐ[k] A) (p : A →ₐ[k] S)

def rightMap : A ⊗[k] Sᵐᵒᵖ →ₐ[k] Env k A :=
  Algebra.TensorProduct.map (AlgHom.id k A) i.op

def leftMap : A ⊗[k] Sᵐᵒᵖ →ₐ[k] Env k S :=
  Algebra.TensorProduct.map p (AlgHom.id k Sᵐᵒᵖ)

@[simp] theorem rightMap_tmul (a : A) (s : S) :
    rightMap i (a ⊗ₜ[k] op s) = a ⊗ₜ[k] op (i s) := rfl

@[simp] theorem leftMap_tmul (a : A) (s : S) :
    leftMap p (a ⊗ₜ[k] op s) = p a ⊗ₜ[k] op s := rfl

/-- Keep the left action and restrict the right action along i. -/
def G : ModuleCat.{0} (Env k A) ⥤ Mixed k A S :=
  ModuleCat.restrictScalars (rightMap i).toRingHom

/-- Keep the right action and restrict the left action along p. -/
def R : ModuleCat.{0} (Env k S) ⥤ Mixed k A S :=
  ModuleCat.restrictScalars (leftMap p).toRingHom

instance : (G i).Additive :=
  inferInstanceAs (ModuleCat.restrictScalars.{0} (rightMap i).toRingHom).Additive

instance : (R p).Additive :=
  inferInstanceAs (ModuleCat.restrictScalars.{0} (leftMap p).toRingHom).Additive

instance : PreservesFiniteLimits (G i) := (restrict_exact (rightMap i).toRingHom).1
instance : PreservesFiniteColimits (G i) := (restrict_exact (rightMap i).toRingHom).2
instance : PreservesFiniteLimits (R p) := (restrict_exact (leftMap p).toRingHom).1
instance : PreservesFiniteColimits (R p) := (restrict_exact (leftMap p).toRingHom).2

theorem G_smul (X : ModuleCat.{0} (Env k A)) (a : A) (s : S) (x : (G i).obj X) :
    (a ⊗ₜ[k] op s) • x = (a ⊗ₜ[k] op (i s)) • (show X from x) := rfl

theorem R_smul (X : ModuleCat.{0} (Env k S)) (a : A) (s : S) (x : (R p).obj X) :
    (a ⊗ₜ[k] op s) • x = (p a ⊗ₜ[k] op s) • (show X from x) := rfl

end General

section Encoding

open Han.Line Han.Encoding

variable (k : Type) [Field k] {B : Type} [Ring B] [Algebra k B] {d : ℕ}
  {Q : Fin (d+1) → Type} [∀ j, AddCommGroup (Q j)]
  [∀ j, Module B (Q j)] [∀ j, Module Bᵐᵒᵖ (Q j)] [∀ j, Module k (Q j)]
  [∀ j, SMulCommClass B Bᵐᵒᵖ (Q j)]
  [∀ j, IsScalarTower k B (Q j)] [∀ j, IsScalarTower k Bᵐᵒᵖ (Q j)]
  (c : Encoding.Complex B Q)

/-- The k-algebra section of the square-zero extension. -/
def inclusion : S B d →ₐ[k] Encoding.A c :=
  TrivSqZeroExt.inlAlgHom k (S B d) (Total c)

/-- The k-algebra projection of the square-zero extension. -/
def projection : Encoding.A c →ₐ[k] S B d :=
  TrivSqZeroExt.fstHom k (S B d) (Total c)

theorem projection_toRingHom : (projection k c).toRingHom = Encoding.projection c := rfl

@[simp] theorem projection_inclusion_apply (s : S B d) :
    projection k c (inclusion k c s) = s := rfl

@[simp] theorem projection_inclusion :
    (projection k c).comp (inclusion k c) = AlgHom.id k (S B d) :=
  AlgHom.ext (projection_inclusion_apply k c)

end Encoding
end Han.Restrictions
