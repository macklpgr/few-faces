import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

noncomputable section
open Finset Module
open scoped Classical
namespace FewFaces

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def Peak (V : Finset E) (x : E) : Prop :=
  ∃ f : E →ₗ[ℝ] ℝ, ∀ y ∈ V, y ≠ x → f y < f x

def Adj (V : Finset E) (x y : E) : Prop :=
  x ≠ y ∧ ∃ f : E →ₗ[ℝ] ℝ, f x = f y ∧ ∀ z ∈ V, z ≠ x → z ≠ y → f z < f x

def nbrs (V : Finset E) (x : E) : Finset E :=
  V.filter (Adj V x)

theorem mem_nbrs {V : Finset E} {x y : E} :
    y ∈ nbrs V x ↔ y ∈ V ∧ Adj V x y := mem_filter

def darts (V : Finset E) : Finset (E × E) :=
  (V ×ˢ V).filter fun p => Adj V p.1 p.2

theorem mem_darts {V : Finset E} {x y : E} :
    (x,y) ∈ darts V ↔ (x ∈ V ∧ y ∈ V) ∧ Adj V x y := by
  simp only [darts, mem_filter, mem_product]

end FewFaces
