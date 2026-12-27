import Std

/-!
The projector computation in the calculus of isomorphism classes.
The variables are *typed* by their two endpoints. A morphism B → S stands
for a left B, right S bimodule complex. Composition is written left-to-right.
This module does not assert that a phantom exists or implement dg categories.
-/
namespace Han.Projection

inductive Site where
  | phantom | base | layers
open Site

universe u
structure Calculus where
  Hom : Site → Site → Type u
  ident : (a : Site) → Hom a a
  comp : {a b c : Site} → Hom a b → Hom b c → Hom a c
  nil : {a b : Site} → Hom a b
  /-- A fixed shift [s], not necessarily the shift by one. -/
  sh : {a b : Site} → Hom a b → Hom a b
  invisible : {a : Site} → Hom a a → Prop
  unitL : ∀ {a b} (x : Hom a b), comp (ident a) x = x
  unitR : ∀ {a b} (x : Hom a b), comp x (ident b) = x
  assoc : ∀ {a b c d} (x : Hom a b) (y : Hom b c) (z : Hom c d),
    comp (comp x y) z = comp x (comp y z)
  nilL : ∀ {a b c} (x : Hom b c), comp (nil (a := a)) x = nil
  nilR : ∀ {a b c} (x : Hom a b), comp x (nil (b := c)) = nil
  shiftL : ∀ {a b c} (x : Hom a b) (y : Hom b c), comp (sh x) y = sh (comp x y)
  shiftR : ∀ {a b c} (x : Hom a b) (y : Hom b c), comp x (sh y) = sh (comp x y)
  shiftReflects : ∀ {a b} (x : Hom a b), sh x = nil → x = nil
  shiftTrace : ∀ {a} (x : Hom a a), invisible x → invisible (sh x)
  cyclic : ∀ {a b} (x : Hom a b) (y : Hom b a), invisible (comp x y) ↔ invisible (comp y x)

variable {K : Calculus.{u}}

/-- Geometric input and the single chain-realisation identity. -/
structure Witness (K : Calculus) where
  inclusion : K.Hom phantom base
  adjoint : K.Hom base phantom
  retract : K.comp inclusion adjoint = K.ident phantom
  live : K.ident phantom ≠ K.nil
  acyclic : K.invisible (K.ident phantom)
  U : K.Hom base layers
  V : K.Hom layers base
  realise : K.comp U V = K.sh (K.comp adjoint inclusion)

def Calculus.pow (K : Calculus) {a : Site} (x : K.Hom a a) : Nat → K.Hom a a
  | 0 => K.ident a
  | n+1 => K.comp x (K.pow x n)

def Calculus.iterShift (K : Calculus) {a : Site} (x : K.Hom a a) : Nat → K.Hom a a
  | 0 => x
  | n+1 => K.sh (K.iterShift x n)

namespace Witness
variable (w : Witness K)
def P := K.comp w.adjoint w.inclusion
def M := K.comp w.V w.U

theorem retract_on_inclusion : K.comp w.inclusion w.P = w.inclusion := by
  unfold P
  rw [← K.assoc, w.retract, K.unitL]

theorem idempotent : K.comp w.P w.P = w.P := by
  change K.comp (K.comp w.adjoint w.inclusion) w.P = w.P
  rw [K.assoc, w.retract_on_inclusion]
  rfl

theorem P_ne_zero : w.P ≠ K.nil := by
  intro h
  have eq := w.retract_on_inclusion
  rw [h, K.nilR] at eq
  apply w.live
  rw [← w.retract, ← eq, K.nilL]

theorem P_invisible : K.invisible w.P := by
  apply (K.cyclic _ _).mpr
  rw [w.retract]
  exact w.acyclic

theorem shifts_live (n : Nat) : K.iterShift w.P n ≠ K.nil := by
  induction n with
  | zero => exact w.P_ne_zero
  | succ n ih => exact fun h => ih (K.shiftReflects _ h)

theorem shifts_invisible (n : Nat) : K.invisible (K.iterShift w.P n) := by
  induction n with
  | zero => exact w.P_invisible
  | succ n ih => exact K.shiftTrace _ ih

theorem absorb (n : Nat) : K.comp w.P (K.iterShift w.P n) = K.iterShift w.P n := by
  induction n with
  | zero => exact w.idempotent
  | succ n ih => rw [Calculus.iterShift, K.shiftR, ih]

/-- Pulling X_n back between U and V gives P[(n+1)s]. -/
theorem sandwich (n : Nat) :
    K.comp w.U (K.comp (K.pow w.M n) w.V) = K.iterShift w.P (n+1) := by
  have eq : K.comp w.U w.V = K.sh w.P := w.realise
  induction n with
  | zero => rw [Calculus.pow, K.unitL, eq]; rfl
  | succ n ih =>
    rw [Calculus.pow, K.assoc]
    change K.comp w.U (K.comp (K.comp w.V w.U) _) = _
    rw [K.assoc, ← K.assoc w.U w.V, eq, K.shiftL, ih, w.absorb]
    rfl

theorem powers_live (n : Nat) : K.pow w.M n ≠ K.nil := by
  intro h
  have eq := w.sandwich n
  rw [h, K.nilL, K.nilR] at eq
  exact w.shifts_live _ eq.symm

theorem powers_invisible (n : Nat) : K.invisible (K.pow w.M (n+1)) := by
  rw [Calculus.pow]
  change K.invisible (K.comp (K.comp w.V w.U) _)
  rw [K.assoc, K.cyclic w.V, K.assoc, w.sandwich]
  exact w.shifts_invisible _
end Witness
end Han.Projection
