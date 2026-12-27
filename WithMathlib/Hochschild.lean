import WithMathlib.Dimension
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Module.Bimodule

/-!
Hochschild homology over a field via left derived coinvariants on
modules over the enveloping algebra. Only comparison with the trace
calculus will be an external hypothesis.
-/
open CategoryTheory TensorProduct MulOpposite
noncomputable section
namespace Han.Hochschild
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]

abbrev Env := A ⊗[k] Aᵐᵒᵖ

/-- The two regular actions of A give its diagonal bimodule. -/
def diagonal : ModuleCat.{u} (Env k A) := by
  letI : Module (Env k A) A := TensorProduct.Algebra.module
  exact ModuleCat.of (Env k A) A

local instance scalars (X : ModuleCat.{u} (Env k A)) : Module k X :=
  Module.compHom X (algebraMap k (Env k A))

def relations (X : ModuleCat.{u} (Env k A)) : Submodule k X :=
  Submodule.span k {z | ∃ (a : A) (x : X), z =
    (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] op a) • x}

def underlying {X Y : ModuleCat.{u} (Env k A)} (f : X ⟶ Y) : X →ₗ[k] Y where
  toFun := f.hom
  map_add' := map_add f.hom
  map_smul' a x := map_smul f.hom (algebraMap k (Env k A) a) x

theorem respects {X Y : ModuleCat.{u} (Env k A)} (f : X ⟶ Y) :
    relations k A X ≤ (relations k A Y).comap (underlying k A f) := by
  apply Submodule.span_le.mpr
  rintro z ⟨a,x,rfl⟩
  apply Submodule.subset_span (R := k) (s := {z : Y | ∃ (b : A) (y : Y), z =
    (b ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • y - ((1 : A) ⊗ₜ[k] op b) • y})
  refine ⟨a, f.hom x, ?_⟩
  change f.hom _ = _
  rw [map_sub, map_smul, map_smul]

/-- X ↦ X/[A,X]. -/
def coinvariants : ModuleCat.{u} (Env k A) ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k (X ⧸ relations k A X)
  map {X Y} f := ModuleCat.ofHom ((relations k A X).mapQ (relations k A Y)
    (underlying k A f) (respects k A f))
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x⟩
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x⟩
    rfl

instance : (coinvariants k A).Additive where
  map_add {X Y} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x⟩
    rfl

def withCoefficients (X : ModuleCat.{u} (Env k A)) (n : ℕ) : ModuleCat.{u} k :=
  ((coinvariants k A).leftDerived n).obj X

def HH (n : ℕ) : ModuleCat.{u} k := withCoefficients k A (diagonal k A) n

theorem transfer {G : Recurrence.Graded.{u}}
    (e : ∀ n, Recurrence.Iso (G n) (Dimension.pointed (HH k A n)))
    (h : Recurrence.VanishesAboveZero G) (n : ℕ) (hn : 0 < n) :
    Subsingleton (HH k A n) := by
  have hz := (e n).zero_iff.mp (h n hn)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end Han.Hochschild
