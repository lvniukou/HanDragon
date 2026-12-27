import WithMathlib.Tower
import WithMathlib.DerivedDetection
import Han.Projection

/-! The projection argument now acts on the actual objects of a derived
category. The only class calculation used here is the composition with
the fixed kernel on the right. Nonzero objects are detected by Mathlib's
derived homology functors. -/
open CategoryTheory CategoryTheory.Limits DerivedCategory
noncomputable section
namespace Han.Tower
open Projection Projection.Site
universe u v w u' v' w' z

variable {K : Calculus.{z}} {a : Site}
theorem pow_right (x : K.Hom a a) (n : ℕ) :
    K.comp (K.pow x n) x = K.pow x (n+1) := by
  induction n with
  | zero => rw [Calculus.pow, K.unitL, Calculus.pow, Calculus.pow, K.unitR]
  | succ n ih => rw [Calculus.pow, K.assoc, ih]; rfl

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
    {T : DerivedCategory C ⥤ DerivedCategory C}
    {tr : DerivedCategory C ⥤ DerivedCategory D}
    {X Y : DerivedCategory C} {p : Witness K}

/-- The embedding records isomorphism classes of bimodules.
Only the unit, this one endofunctor, zero, and acyclic traces are used. -/
structure Model (p : Witness K) (T : DerivedCategory C ⥤ DerivedCategory C)
    (tr : DerivedCategory C ⥤ DerivedCategory D) (X : DerivedCategory C) where
  encode : DerivedCategory C → K.Hom layers layers
  unit : encode X = K.ident layers
  tensor : ∀ V, encode (T.obj V) = K.comp (encode V) p.M
  zero : ∀ V, IsZero V → encode V = K.nil
  trace : ∀ V, K.invisible (encode V) → IsZero (tr.obj V)

variable (m : Model p T tr X)

theorem Model.iter_eq (n : ℕ) : m.encode (iter T X n) = K.pow p.M n := by
  induction n with
  | zero => exact m.unit
  | succ n ih => rw [iter, m.tensor, ih, pow_right]

include m in
theorem Model.live (n : ℕ) : ¬ IsZero (iter T X n) := by
  intro hz
  exact p.powers_live n ((m.iter_eq n).symm.trans (m.zero _ hz))

include m in
theorem Model.invisible (n : ℕ) : IsZero (tr.obj (iter T X (n+1))) :=
  m.trace _ (by rw [m.iter_eq]; exact p.powers_invisible n)

variable [T.Additive] [T.CommShift ℤ]
    (e : Y ≅ X ⊞ ((T.obj Y)⟦(1 : ℤ)⟧))

include e m in
theorem unbounded
    (cx : ∀ n : ℕ, ∀ i : ℤ, 0 < i → IsZero ((homologyFunctor C i).obj (iter T X n))) :
    ∀ b : ℕ, ∃ d : ℕ, b < d ∧ ¬ IsZero ((homologyFunctor C (-(d : ℤ))).obj Y) := by
  intro b
  obtain ⟨j, hj⟩ := exists_nonzero_homology _ (m.live (b+1)) (cx _)
  refine ⟨j + (b+1), by omega, ?_⟩
  rw [show -(↑(j + (b+1) : ℕ) : ℤ) = -(j : ℤ) - ((b+1 : ℕ) : ℤ) by omega]
  exact descend T e (homologyFunctor C) shiftHomology (b+1) _ hj

variable [tr.Additive] [tr.CommShift ℤ]

def traceShift (tr : DerivedCategory C ⥤ DerivedCategory D) [tr.CommShift ℤ]
    (V : DerivedCategory C) (i : ℤ) :
    (homologyFunctor D i).obj (tr.obj (V⟦(1 : ℤ)⟧)) ≅
      (homologyFunctor D (i+1)).obj (tr.obj V) :=
  (homologyFunctor D i).mapIso ((tr.commShiftIso (1 : ℤ)).app V) ≪≫ shiftHomology _ i

include m e in
theorem trace_vanish
    (top : ∀ n : ℕ, IsZero ((homologyFunctor D 1).obj (tr.obj (iter T Y (n+1)))))
    (base : ∀ d : ℕ, 0 < d → IsZero ((homologyFunctor D (-(d : ℤ))).obj (tr.obj X)))
    (n d : ℕ) (pos : 0 < n + d) :
    IsZero ((homologyFunctor D (-(d : ℤ))).obj (tr.obj (iter T Y n))) :=
  trace_zero T e (fun i => tr ⋙ homologyFunctor D i) (traceShift tr) top base
    (fun n d => (homologyFunctor D (-(d : ℤ))).map_isZero (m.invisible n)) n d pos

end Han.Tower
