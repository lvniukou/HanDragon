import WithMathlib.BaseChange
import WithMathlib.DirectedHH
import WithMathlib.Restrictions

/-!
# Conditional conclusion for the specific square-zero extension, version 2

All derived categories here are Mathlib's standard localizations. Both
restriction functors are fixed by the algebra maps of the construction.
The applications to J, A, A/J, the horseshoe argument, the tower splitting
and the directed vanishing theorem are performed in this project.

The missing input includes a geometric projector, the derived left adjoint,
the tensor and trace functors, and the comparisons listed in Input.
-/
open CategoryTheory
namespace Han
open Line Encoding Realisation

attribute [local instance] HasDerivedCategory.standard

universe z
variable (k : Type) [Field k] {B : Type} [Ring B] [Algebra k B]
    {d : ℕ} {Q : Fin (d+1) → Type} [∀ i, AddCommGroup (Q i)]
    [∀ i, Module B (Q i)] [∀ i, Module Bᵐᵒᵖ (Q i)]
    [∀ i, SMulCommClass B Bᵐᵒᵖ (Q i)] [∀ i, Module k (Q i)]
    [∀ i, IsScalarTower k B (Q i)] [∀ i, IsScalarTower k Bᵐᵒᵖ (Q i)]
    (c : Encoding.Complex B Q)
    {L : DerivedCategory (Restrictions.Mixed k (A c) (S B d)) ⥤
      DerivedCategory (Bimod k (S B d))}
    [L.CommShift ℤ] [L.IsTriangulated]
    {T : DerivedCategory (Bimod k (S B d)) ⥤ DerivedCategory (Bimod k (S B d))}
    [T.Additive] [T.CommShift ℤ]
    {tr : DerivedCategory (Bimod k (S B d)) ⥤ DerivedCategory (ModuleCat.{0} k)}
    [tr.Additive] [tr.CommShift ℤ]
    {K : Projection.Calculus.{z}} {p : Projection.Witness K}

variable [FiniteDimensional k B] [∀ i, FiniteDimensional k (Q i)]

/-- A reduction with fixed bimodule categories and derived homology.
The arrow hypotheses on B imply that HH of S vanishes above zero. There is no existential assertion about Input. -/
theorem derived_counterexample_if {I : Type*} [Fintype I] {e : I → B} {rank : I → ℕ}
    (he : CompleteOrthogonalIdempotents e) (hb : Quiver.Ranked e rank)
    (bound : ∀ i, rank i < 4) (hs : ∀ i (x : B), ∃ t : k, e i * x * e i = t • e i)
    (a : Input k (A c) (S B d) (squareIdeal c)
      (Restrictions.G (Restrictions.inclusion k c))
      (Restrictions.R (Restrictions.projection k c)) L T tr p) :
    FiniteDimensional k (A c) ∧
    projectiveDimension (Coinvariants.quotientModule (squareIdeal c)) = ⊤ ∧
    Dimension.leftGlobalDimension (A c) = ⊤ ∧
    ∀ n : ℕ, 0 < n → Subsingleton (Hochschild.HH k (A c) n) :=
  ⟨inferInstance, a.conclusion (Triangular.line_HH k d he hb bound hs)⟩

end Han
