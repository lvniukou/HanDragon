import WithMathlib.Bridge
import WithMathlib.Concrete
import WithMathlib.Finiteness
import WithMathlib.Directed

/-!
# The conditional result for the actual algebra
The first theorem is purely about the concrete finite algebra. The second
also needs comparison data and the projector witness. No inhabitants of
these latter inputs are postulated in the project.
-/
namespace Han
open Line Encoding Girth CategoryTheory
universe v

variable (k : Type) [Field k] {B : Type} [Ring B] [Algebra k B]
    {d r : ℕ} {Q : Fin (d+1) → Type} [∀ i, AddCommGroup (Q i)]
    [∀ i, Module B (Q i)] [∀ i, Module Bᵐᵒᵖ (Q i)]
    [∀ i, SMulCommClass B Bᵐᵒᵖ (Q i)] [∀ i, Module k (Q i)]
    [∀ i, IsScalarTower k B (Q i)] [∀ i, IsScalarTower k Bᵐᵒᵖ (Q i)]
    [FiniteDimensional k B] [∀ i, FiniteDimensional k (Q i)]
    (c : Encoding.Complex B Q)

omit [∀ i, IsScalarTower k B (Q i)] [∀ i, IsScalarTower k Bᵐᵒᵖ (Q i)] in
theorem finite_structure {L : Type*} [Fintype L] {e : L → B} {rank : L → ℕ}
    (he : CompleteOrthogonalIdempotents e) (φ : ∀ i, (he.idem i).Corner ≃+* k)
    (hb : Quiver.Ranked e rank) (bound : ∀ i, rank i < 4)
    (hQ : ∀ i : Fin (d+1), i.val < r → Subsingleton (Q i)) (hr : 0 < r) :
    FiniteDimensional k (A c) ∧
    Module.finrank k (A c) = (2 * d + 1) * Module.finrank k B +
      ∑ i, Module.finrank k (Q i) ∧
    Ring.jacobson (A c) ^ 9 = ⊥ ∧
    CompleteOrthogonalIdempotents (Quiver.liftPoint (d := d) (Total c) e) ∧
    (∀ a : Vertex L d, Corner.Primitive (Quiver.liftPoint (Total c) e a)) ∧
    GirthAtLeast (Quiver.GabrielArrow (M := Total c) (d := d) e) (r + 1) := by
  obtain ⟨complete, primitive⟩ :=
    Quiver.complete_primitive_liftPoints he φ (supported c hQ) hr
  exact ⟨inferInstance, finrank_A k c, radical_bound c
    (Quiver.directed_radical he φ hb bound), complete, primitive,
    girth_bound c hQ hr hb he.idem φ⟩

/-- This is an implication. In particular it is not an existence theorem. -/
theorem conditional_counterexample {K : Projection.Calculus.{v}} {w : Projection.Witness K}
    (p : Bridge.Comparison k (A c) (squareIdeal c)) (I : Interpretation w p.setup) :
    FiniteDimensional k (A c) ∧
    projectiveDimension (Coinvariants.quotientModule (squareIdeal c)) = ⊤ ∧
    Dimension.leftGlobalDimension (A c) = ⊤ ∧
    ∀ n : ℕ, 0 < n → Subsingleton (Hochschild.HH k (A c) n) :=
  ⟨inferInstance, Bridge.criterion p I⟩

end Han
