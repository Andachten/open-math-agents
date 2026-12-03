import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Barycentric coordinates for Elkies points

Source: https://mathoverflow.net/questions/311013/elkies-points-in-the-plane-of-a-triangle-abc

Clark Kimberling asks for the barycentric coordinates of the interior point whose three
subtriangles have prescribed positive inradius ratios. This statement gives the coordinates
as a limit of explicit arithmetic and square-root expressions in the side lengths and ratios.
Each step uses the law of cosines to compute the subtriangle perimeters, then multiplies
each perimeter by its prescribed ratio. Normalizing the iterates recovers the coordinates
from every positive starting vector. The Cartesian formulation identifies the limit by
the actual Euclidean inradii, computed as twice the area divided by the perimeter.
-/

noncomputable section

namespace OMA.S_mo_311013

/-- A triple of real barycentric weights. -/
abbrev Coordinates := Fin 3 → ℝ

/-- The sum of the three weights. -/
def coordinateSum (u : Coordinates) : ℝ := ∑ i, u i

/-- All three weights are strictly positive. -/
def Positive (u : Coordinates) : Prop := ∀ i, 0 < u i

/-- Scale the weights to have sum one. -/
def normalize (u : Coordinates) : Coordinates := fun i => u i / coordinateSum u

/-- Positive side lengths of a nondegenerate triangle, opposite A, B and C. -/
structure TriangleSides where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hab : a < b + c
  hbc : b < c + a
  hca : c < a + b

/-- Move the first side to the end, cycling the vertex labels. -/
def TriangleSides.rotate (t : TriangleSides) : TriangleSides :=
  ⟨t.b, t.c, t.a, t.hb, t.hc, t.ha, t.hbc, t.hca, t.hab⟩

/-- The cosine of the angle opposite the first side. -/
def TriangleSides.cosAtA (t : TriangleSides) : ℝ := (t.b ^ 2 + t.c ^ 2 - t.a ^ 2) / (2*t.b*t.c)

/-- Length of a sum of two vectors of lengths p and q whose included angle has cosine h. -/
def cosineNorm (h p q : ℝ) : ℝ := Real.sqrt (p^2 + q^2 + 2*h*p*q)

/-- For weights of sum one, the perimeter of the subtriangle opposite the first vertex. -/
def subtrianglePerimeterWeight (t : TriangleSides) (u v w : ℝ) : ℝ :=
  t.a*(u+v+w) + cosineNorm t.rotate.cosAtA (t.c*u) (t.a*w) +
    cosineNorm t.rotate.rotate.cosAtA (t.b*u) (t.a*v)

/-- Order the side lengths cyclically starting at vertex i. -/
def cyclicSides (t : TriangleSides) : Fin 3 → TriangleSides := ![t,t.rotate,t.rotate.rotate]

/-- One explicit update for the requested inradius ratios x. -/
def barycentricStep (t : TriangleSides) (x u : Coordinates) : Coordinates := fun i =>
  x i * subtrianglePerimeterWeight (cyclicSides t i) (u (i+0)) (u (i+1)) (u (i+2))

/-- A point of the Euclidean coordinate plane. -/
abbrev PlanePoint := ℝ × ℝ

/-- Squared Euclidean distance. -/
def distanceSquared (P Q : PlanePoint) : ℝ :=
  (P.1-Q.1)^2 + (P.2-Q.2)^2

/-- Euclidean distance in Cartesian coordinates. -/
def planeDistance (P Q : PlanePoint) : ℝ := Real.sqrt (distanceSquared P Q)

/-- Twice the signed area of the triangle. -/
def orientedDoubleArea (A B C : PlanePoint) : ℝ :=
  (B.1-A.1)*(C.2-A.2) - (B.2-A.2)*(C.1-A.1)

/-- The Euclidean inradius, equal to twice the unsigned area divided by the perimeter. -/
def triangleInradius (A B C : PlanePoint) : ℝ :=
  |orientedDoubleArea A B C| / (planeDistance A B + planeDistance B C + planeDistance C A)

/-- The affine combination of three vertices with the given weights. -/
def affinePoint (A B C : PlanePoint) (u v w : ℝ) : PlanePoint :=
  (u*A.1+v*B.1+w*C.1, u*A.2+v*B.2+w*C.2)

/-- Cartesian point represented by normalized barycentric coordinates. -/
def baryPoint (Z : Fin 3 → PlanePoint) (u : Coordinates) : PlanePoint :=
  affinePoint (Z 0) (Z 1) (Z 2) (u 0) (u 1) (u 2)

/-- The three side lengths of the supplied Cartesian triangle agree with the input. -/
def HasSides (t : TriangleSides) (Z : Fin 3 → PlanePoint) : Prop :=
  ∀ i : Fin 3, planeDistance (Z (i+1)) (Z (i+2)) = (cyclicSides t i).a

/-- The inradius of the subtriangle formed by the barycentric point and the side opposite i. -/
def subtriangleInradius (Z : Fin 3 → PlanePoint) (u : Coordinates) (i : Fin 3) : ℝ :=
  triangleInradius (baryPoint Z u) (Z (i+1)) (Z (i+2))

/-- The normalized iterates give the unique interior point with the prescribed subtriangle inradius ratios. -/
theorem main : ∀ (t : TriangleSides) (x : Coordinates), Positive x →
    ∃ w : Coordinates, Positive w ∧ coordinateSum w = 1 ∧
      (∀ u : Coordinates, Positive u →
        Filter.Tendsto (fun n : ℕ => normalize ((barycentricStep t x)^[n] u)) Filter.atTop (nhds w)) ∧
      ∀ Z : Fin 3 → PlanePoint, HasSides t Z →
        (∃ r > 0, ∀ i, subtriangleInradius Z w i = r*x i) ∧
        ∀ z : Coordinates, Positive z → coordinateSum z = 1 →
          (∃ r > 0, ∀ i, subtriangleInradius Z z i = r*x i) → z = w := by
  sorry

end OMA.S_mo_311013
