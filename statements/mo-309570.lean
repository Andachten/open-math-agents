import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Card

/-!
# Reconstructing plane graphs from vertex and face degrees

Source: https://mathoverflow.net/questions/309570/reconstructing-plane-graphs-from-degree-and-face-sequences

A finite simple plane graph is represented by a rotation of its darts at each vertex.
The face cycles are those of the rotation following edge reversal. The Euler relation
specifies the sphere, and any face can be designated as the exterior face of the plane graph.
The two degree lists are treated as multisets.

The first question asks for a realization from any compatible pair of degree multisets.
For the second question, fix the number of vertices and choose uniformly among the
underlying graph isomorphism classes admitting such an embedding. Choose a sphere
representative for each class to read its degree data. The conclusion gives both the
vanishing uniqueness probability and an exponential estimate for small multiplicities.
-/

namespace Mo309570

/-- The rotation at each vertex is one cycle on the darts starting there. -/
structure RotationSystem (n : ℕ) where
  graph : SimpleGraph (Fin n)
  rotation : Equiv.Perm graph.Dart
  sameVertex : ∀ a b : graph.Dart, rotation.SameCycle a b ↔ a.fst = b.fst

namespace RotationSystem

variable {n : ℕ} (M : RotationSystem n)

def reverseDart : Equiv.Perm M.graph.Dart where
  toFun := SimpleGraph.Dart.symm
  invFun := SimpleGraph.Dart.symm
  left_inv d := by cases d; rfl
  right_inv d := by cases d; rfl

/-- First cross an edge, then take the next dart in the rotation at its endpoint. -/
def nextFaceDart : Equiv.Perm M.graph.Dart := M.reverseDart.trans M.rotation

abbrev Face := Quotient (Equiv.Perm.SameCycle.setoid M.nextFaceDart)

def ThreeConnected : Prop :=
  4 ≤ n ∧ ∀ removed : Finset (Fin n), removed.card ≤ 2 →
    (M.graph.induce ((↑removed : Set (Fin n))ᶜ)).Connected

noncomputable def faceLength (f : M.Face) : ℕ :=
  Nat.card {d : M.graph.Dart // Quotient.mk _ d = f}

noncomputable def Sphere : Prop :=
  M.ThreeConnected ∧ n + Nat.card M.Face = Nat.card M.graph.edgeSet + 2

noncomputable abbrev faceFintype : Fintype M.Face := by
  classical
  exact Fintype.ofFinite M.Face

noncomputable def vertexDegrees : Multiset ℕ := by
  classical
  exact (Finset.univ : Finset (Fin n)).val.map (fun v => M.graph.degree v)

noncomputable def faceDegrees : Multiset ℕ :=
  let _ : Fintype M.Face := M.faceFintype
  (Finset.univ : Finset M.Face).val.map M.faceLength

/-- The complete signature, represented as two finite multisets. -/
noncomputable def signature : Multiset ℕ × Multiset ℕ :=
  (M.vertexDegrees, M.faceDegrees)

end RotationSystem

abbrev SphereMap (n : ℕ) := {M : RotationSystem n // M.Sphere}

/-- Underlying graphs are compared up to graph isomorphism. -/
def graphMapSetoid (n : ℕ) : Setoid (SphereMap n) where
  r := fun M N => Nonempty (M.val.graph ≃g N.val.graph)
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨RelIso.trans e f⟩⟩

abbrev GraphClass (n : ℕ) := Quotient (graphMapSetoid n)

noncomputable def graphRepresentative {n : ℕ} (g : GraphClass n) : SphereMap n :=
  Classical.choose (Quotient.exists_rep g)

/-- Record the two degree multisets of a sphere embedding for each graph class. -/
noncomputable def graphDegreeData {n : ℕ} (g : GraphClass n) : Multiset ℕ × Multiset ℕ :=
  (graphRepresentative g).val.signature

/-- The proportion of graph classes with at most K realizations of their degree data. -/
noncomputable def graphRarityShare (n K : ℕ) : ℝ :=
  (Nat.card {g : GraphClass n //
    Nat.card {h : GraphClass n // graphDegreeData h = graphDegreeData g} ≤ K} : ℝ) /
    (Nat.card (GraphClass n) : ℝ)

abbrev Realizer := (vertices faces : Multiset ℕ) → Option (SphereMap vertices.card)

/-- A successful result has the requested degree data, and failure certifies incompatibility. -/
def IsRealizer (solve : Realizer) : Prop :=
  ∀ vertices faces : Multiset ℕ,
    (∀ M : SphereMap vertices.card, solve vertices faces = some M →
      M.val.signature = (vertices, faces)) ∧
    (solve vertices faces = none ↔
      ¬ ∃ M : SphereMap vertices.card, M.val.signature = (vertices, faces))

end Mo309570

namespace OMA.S_mo_309570

open Mo309570 Filter
open scoped Topology

theorem main :
    (∃ solve : Realizer, IsRealizer solve) ∧
    Tendsto (fun n : ℕ => graphRarityShare n 1) atTop (𝓝 0) ∧
    ∀ c : ℝ, 0 < c → c < Real.log 2 →
      ∀ᶠ n : ℕ in atTop, graphRarityShare n ⌊Real.exp (c * (n : ℝ))⌋₊ ≤
        Real.exp (-((Real.log 2 - c) / 2) * (n : ℝ)) := by
  sorry

end OMA.S_mo_309570
