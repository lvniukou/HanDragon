import WithMathlib.DerivedExact
import WithMathlib.Horseshoe
import WithMathlib.Coefficients
import WithMathlib.Coinvariants

/-!
Compare the concrete left-derived groups with a calculus of complexes.
The inputs are explicit data. In particular the two output families cannot
be freely chosen: the rings, functors and modules determine both of them.
-/
noncomputable section
open CategoryTheory
namespace Han.Bridge

open Hochschild Coefficients Recurrence

universe u v

/-- Transport the two outer terms of a short exactness fragment. -/
def transport {L M R L' R' : Recurrence.Pointed.{u}}
    (h : Recurrence.Exact L M R) (l : Recurrence.Iso L L') (r : Recurrence.Iso R R') :
    Recurrence.Exact L' M R' where
  f a := h.f (l.g a)
  g a := r.f (h.g a)
  f_zero := by rw [← l.map_zero, l.gf, h.f_zero]
  g_zero := by rw [h.g_zero, r.map_zero]
  ker_eq_image y := by
    constructor
    · intro hy
      have h0 : h.g y = R.zero := by
        rw [← r.gf (h.g y), hy, ← r.map_zero, r.gf]
      obtain ⟨x, hx⟩ := (h.ker_eq_image y).mp h0
      exact ⟨l.f x, by rw [l.gf, hx]⟩
    · rintro ⟨x,hx⟩
      rw [(h.ker_eq_image y).mpr ⟨l.g x,hx⟩, r.map_zero]

variable (k A : Type) [Field k] [Ring A] [Algebra k A]
variable (J : Ideal A) [J.IsTwoSided]

/-- The short exact sequence of coefficients is proved in Coefficients.lean.
The homological property of the derived functor is isolated here. -/
def Homological : Prop :=
  ∀ (E : ShortComplex (ModuleCat.{0} (Env k A))), E.ShortExact → ∀ n : ℕ,
    LinearMap.range (((Hochschild.coinvariants k A).leftDerived n).map E.f).hom =
    LinearMap.ker (((Hochschild.coinvariants k A).leftDerived n).map E.g).hom

/-- The horseshoe construction supplies the exactness required in every degree. -/
theorem homological : Homological k A :=
  fun E hE n => horseshoe_range_eq_ker (Hochschild.coinvariants k A) E (horseshoe E hE) n

def coefficientExact (n : ℕ) :
    Recurrence.Exact
      (Dimension.pointed (withCoefficients k A (idealModule k A J) n))
      (Dimension.pointed (HH k A n))
      (Dimension.pointed (withCoefficients k A (Coefficients.quotientModule k A J) n)) where
  f := (((Hochschild.coinvariants k A).leftDerived n).map (inclusion k A J)).hom
  g := (((Hochschild.coinvariants k A).leftDerived n).map (projection k A J)).hom
  f_zero := map_zero (((Hochschild.coinvariants k A).leftDerived n).map (inclusion k A J)).hom
  g_zero := map_zero (((Hochschild.coinvariants k A).leftDerived n).map (projection k A J)).hom
  ker_eq_image y := by
    have he := homological k A (seq k A J) (shortExact k A J) n
    exact (SetLike.ext_iff.mp he y).symm

/-- Vanishing for the two outside coefficients kills ordinary HH. -/
theorem vanish_of_outer (n : ℕ)
    (hi : Subsingleton (withCoefficients k A (idealModule k A J) n))
    (hq : Subsingleton (withCoefficients k A (Coefficients.quotientModule k A J) n)) :
    Subsingleton (HH k A n) := by
  have hz := (coefficientExact k A J n).middle_zero
    (fun x => hi.elim x 0) (fun x => hq.elim x 0)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- The missing comparison theorems for a particular quotient A → A/J. -/
structure Comparison where
  C : Recurrence.Tensor.{0}
  h : Recurrence.Homology C
  tr : Recurrence.Homology C
  m : C.Obj
  Y : C.Obj
  split : Y = C.sum C.one (C.shift (C.mul Y m))
  directed : VanishesAboveZero (tr.H C.one)
  cyclic : ∀ x y d, Recurrence.Iso (tr.H (C.mul x y) d) (tr.H (C.mul y x) d)
  torIso : ∀ d, Recurrence.Iso (Dimension.pointed (Coinvariants.derived J d)) (h.H Y d)
  idealChange : ∀ d, Recurrence.Iso
    (Dimension.pointed (withCoefficients k A (idealModule k A J) d)) (tr.H (C.mul m Y) d)
  quotientChange : ∀ d, Recurrence.Iso
    (Dimension.pointed (withCoefficients k A (Coefficients.quotientModule k A J) d))
    (tr.H (C.mul C.one Y) d)

variable {k A J}
def Comparison.setup (p : Comparison k A J) : Recurrence.Setup where
  C := p.C
  h := p.h
  tr := p.tr
  m := p.m
  Y := p.Y
  tor d := Dimension.pointed (Coinvariants.derived J d)
  hh d := Dimension.pointed (HH k A d)
  coeff x := p.tr.H (p.C.mul x p.Y)
  split := p.split
  directed := p.directed
  cyclic := p.cyclic
  torIso := p.torIso
  change _ _ := Recurrence.Iso.refl _
  coefficientExact d := transport (coefficientExact k A J d)
    (p.idealChange d) (p.quotientChange d)

theorem criterion {K : Projection.Calculus.{v}} {w : Projection.Witness K}
    (p : Comparison k A J) (I : Interpretation w p.setup) :
    projectiveDimension (Coinvariants.quotientModule J) = ⊤ ∧
    Dimension.leftGlobalDimension A = ⊤ ∧
    ∀ n : ℕ, 0 < n → Subsingleton (HH k A n) := by
  obtain ⟨hd, hg, hh⟩ := Coinvariants.reduceHan_quotient I J
    (fun _ => Recurrence.Iso.refl _)
  exact ⟨hd, hg, Hochschild.transfer k A (fun _ => Recurrence.Iso.refl _) hh⟩

end Han.Bridge
