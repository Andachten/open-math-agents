import OMAStatements.S_mo_375271
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.MvPolynomial.Degrees

-- MarkedSeries
section FileScopeMarkedSeries

open scoped BigOperators
open OMA.S_mo_375271

namespace Mo375271.MarkedSeries

/-- The power series in the marking variable with parameter in the Laurent coefficient ring. -/
noncomputable def markExp (a : Series) : PowerSeries Series :=
  PowerSeries.rescale a (PowerSeries.exp Series)

@[simp] theorem markExp_zero : markExp 0 = 1 := by
  simp [markExp, PowerSeries.rescale_zero]

theorem markExp_add (a b : Series) : markExp a * markExp b = markExp (a + b) :=
  PowerSeries.exp_mul_exp_eq_exp_add a b

theorem prod_markExp {ι : Type*} (s : Finset ι) (f : ι → Series) :
    (∏ i ∈ s, markExp (f i)) = markExp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, markExp_add]

theorem factorial_mul_markCoeff (m : Series) (k : ℕ) :
    (k.factorial : Series) * PowerSeries.coeff k (markExp m) = m ^ k := by
  rw [markExp, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hn : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hq : (k.factorial : ℚ) * (1 / (k.factorial : ℚ)) = 1 := by field_simp
  have hcancel : (k.factorial : Series) * algebraMap ℚ Series (1 / (k.factorial : ℚ)) = 1 := by
    rw [← map_natCast (algebraMap ℚ Series) k.factorial, ← map_mul, hq, map_one]
  calc
    (k.factorial : Series) * (m ^ k * algebraMap ℚ Series (1 / (k.factorial : ℚ))) =
        m ^ k * ((k.factorial : Series) * algebraMap ℚ Series (1 / (k.factorial : ℚ))) := by
          ac_rfl
    _ = m ^ k := by rw [hcancel, mul_one]

noncomputable def marker {d : ℕ} (part : Nat.Partition d) (phi : PowerSeries ℚ) : Series :=
  ∑ b ∈ cells part, scaled phi (location b)

noncomputable def weight {d : ℕ} (part : Nat.Partition d)
    (psi gamma : PowerSeries ℚ) : Series :=
  ∏ b ∈ cells part,
    scaled psi (location b) / (scaled gamma (weight1 part b) * scaled gamma (weight2 part b))

noncomputable def outerWeight {n : ℕ} (part : Nat.Partition n) : Series :=
  algebraMap ℚ Series
    (((-1 : ℚ) ^ (rows part).length * (Nat.factorial ((rows part).length - 1) : ℚ)) /
      (aut part : ℚ))

noncomputable def packed {d : ℕ} (part : Nat.Partition d)
    (phi psi gamma : PowerSeries ℚ) : PowerSeries Series :=
  PowerSeries.C (weight part psi gamma) * markExp (marker part phi)

noncomputable def localSeries (d : ℕ) (phi psi gamma : PowerSeries ℚ) :
    PowerSeries Series :=
  ∑ part : Nat.Partition d, packed part phi psi gamma

noncomputable def connectedMarkedSum (n : ℕ) (phi psi gamma : PowerSeries ℚ) :
    PowerSeries Series :=
  ∑ p : Nat.Partition n, PowerSeries.C (outerWeight p) *
    ∏ i : Fin (rows p).length, localSeries ((rows p).get i) phi psi gamma

private theorem prod_packed {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (phi psi gamma : PowerSeries ℚ) :
    (∏ i, packed (q i) phi psi gamma) =
      PowerSeries.C (∏ i, weight (q i) psi gamma) * markExp (∑ i, marker (q i) phi) := by
  simp only [packed, Finset.prod_mul_distrib, ← map_prod, prod_markExp]

private theorem packed_coefficient {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (k : ℕ) (phi psi gamma : PowerSeries ℚ) :
    (k.factorial : Series) * PowerSeries.coeff k
      (PowerSeries.C (outerWeight p) * ∏ i, packed (q i) phi psi gamma) =
        summand p q k phi psi gamma := by
  rw [prod_packed, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul]
  calc
    _ = outerWeight p * ((k.factorial : Series) * PowerSeries.coeff k
          (markExp (∑ i, marker (q i) phi))) * (∏ i, weight (q i) psi gamma) := by
        ac_rfl
    _ = summand p q k phi psi gamma := by
      rw [factorial_mul_markCoeff]
      rfl

theorem coefficient_eq_nested_sum (n k : ℕ) (phi psi gamma : PowerSeries ℚ) :
    (k.factorial : Series) * PowerSeries.coeff k (connectedMarkedSum n phi psi gamma) =
      ∑ p : Nat.Partition n, ∑ q : InnerPartitions p, summand p q k phi psi gamma := by
  unfold connectedMarkedSum
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  unfold localSeries
  rw [Fintype.prod_sum]
  simp only [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact packed_coefficient p q k phi psi gamma

theorem constantTerm_eq_marked (n k : ℕ) (phi psi gamma : PowerSeries ℚ) :
    constantTerm n k phi psi gamma =
      ((k.factorial : Series) * PowerSeries.coeff k (connectedMarkedSum n phi psi gamma)).coeff 0 := by
  rw [coefficient_eq_nested_sum]
  rfl

end Mo375271.MarkedSeries

end FileScopeMarkedSeries

-- GammaNormalization
section FileScopeGammaNormalization

open scoped BigOperators
open OMA.S_mo_375271

namespace Mo375271.GammaNormalization

/-- Remove the leading factor of the Laurent variable from a series of valuation one. -/
noncomputable def gammaTail (gamma : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + 1) gamma

theorem gamma_eq_X_tail (gamma : PowerSeries ℚ)
    (hzero : PowerSeries.coeff 0 gamma = 0) :
    gamma = PowerSeries.X * gammaTail gamma := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simpa only [PowerSeries.coeff_zero_X_mul] using hzero
  | succ n => simp only [PowerSeries.coeff_succ_X_mul, gammaTail, PowerSeries.coeff_mk]

theorem exists_inverse_tail (gamma : PowerSeries ℚ)
    (hone : PowerSeries.coeff 1 gamma ≠ 0) :
    ∃ g : PowerSeries ℚ, gammaTail gamma * g = 1 := by
  apply IsUnit.exists_right_inv
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    gammaTail, PowerSeries.coeff_mk, isUnit_iff_ne_zero]
  exact hone

noncomputable def scaleAt (w : Coeff) : PowerSeries ℚ →+* Series :=
  (HahnSeries.ofPowerSeries ℤ Coeff).comp
    ((PowerSeries.rescale w).comp (PowerSeries.map (algebraMap ℚ Coeff)))

theorem scaleAt_apply (w : Coeff) (h : PowerSeries ℚ) : scaleAt w h = scaled h w := rfl

noncomputable def liftCoeff : Coeff →+* Series :=
  (HahnSeries.ofPowerSeries ℤ Coeff).comp PowerSeries.C

noncomputable def seriesX : Series :=
  HahnSeries.ofPowerSeries ℤ Coeff PowerSeries.X

theorem scaleAt_X (w : Coeff) : scaleAt w PowerSeries.X = liftCoeff w * seriesX := by
  simp only [scaleAt, RingHom.comp_apply, PowerSeries.map_X, PowerSeries.rescale_X,
    map_mul, liftCoeff, seriesX]

theorem scaleAt_mul_gammaInverse {gamma g : PowerSeries ℚ}
    (hzero : PowerSeries.coeff 0 gamma = 0) (hinv : gammaTail gamma * g = 1)
    (w : Coeff) :
    scaleAt w gamma * scaleAt w g = liftCoeff w * seriesX := by
  have h : gamma * g = PowerSeries.X := by
    rw [gamma_eq_X_tail gamma hzero, mul_assoc, hinv, mul_one]
  rw [← map_mul, h, scaleAt_X]

theorem inverse_of_scaled_gamma {gamma g : PowerSeries ℚ}
    (hzero : PowerSeries.coeff 0 gamma = 0) (hinv : gammaTail gamma * g = 1)
    (w : Coeff) :
    (scaleAt w gamma)⁻¹ = (liftCoeff w * seriesX)⁻¹ * scaleAt w g := by
  have hunit : scaleAt w (gammaTail gamma) * scaleAt w g = 1 := by
    rw [← map_mul, hinv, map_one]
  have hne : scaleAt w g ≠ 0 := by
    intro heq
    rw [heq, mul_zero] at hunit
    exact zero_ne_one hunit
  rw [← scaleAt_mul_gammaInverse hzero hinv w, mul_inv_rev]
  symm
  calc
    _ = (scaleAt w gamma)⁻¹ * ((scaleAt w g)⁻¹ * scaleAt w g) := by ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ hne, mul_one]

private theorem cell_algebra {K : Type*} [Field K]
    (f g₁ g₂ a b x : K) :
    f * (((b * x)⁻¹ * g₂) * ((a * x)⁻¹ * g₁)) =
      (x⁻¹)^2 * (a * b)⁻¹ * (f * g₁ * g₂) := by
  simp only [mul_inv_rev, pow_two]
  ac_rfl

theorem cell_factor {gamma g : PowerSeries ℚ}
    (hzero : PowerSeries.coeff 0 gamma = 0) (hinv : gammaTail gamma * g = 1)
    (psi : PowerSeries ℚ) (loc w₁ w₂ : Coeff) :
    scaleAt loc psi / (scaleAt w₁ gamma * scaleAt w₂ gamma) =
      (seriesX⁻¹) ^ 2 * (liftCoeff (w₁ * w₂))⁻¹ *
        (scaleAt loc psi * scaleAt w₁ g * scaleAt w₂ g) := by
  rw [div_eq_mul_inv, mul_inv_rev, inverse_of_scaled_gamma hzero hinv w₁,
    inverse_of_scaled_gamma hzero hinv w₂, map_mul]
  exact cell_algebra (scaleAt loc psi) (scaleAt w₁ g) (scaleAt w₂ g)
    (liftCoeff w₁) (liftCoeff w₂) seriesX

noncomputable def tangentEuler {d : ℕ} (part : Nat.Partition d) : Coeff :=
  ∏ b ∈ cells part, weight1 part b * weight2 part b

noncomputable def normalizedWeight {d : ℕ} (part : Nat.Partition d)
    (psi g : PowerSeries ℚ) : Series :=
  ∏ b ∈ cells part, scaleAt (location b) psi *
    scaleAt (weight1 part b) g * scaleAt (weight2 part b) g

theorem weight_factorization {d : ℕ} (part : Nat.Partition d)
    {gamma g : PowerSeries ℚ} (psi : PowerSeries ℚ)
    (hzero : PowerSeries.coeff 0 gamma = 0) (hinv : gammaTail gamma * g = 1) :
    MarkedSeries.weight part psi gamma =
      (seriesX⁻¹) ^ (2 * (cells part).card) * (liftCoeff (tangentEuler part))⁻¹ *
        normalizedWeight part psi g := by
  unfold MarkedSeries.weight tangentEuler normalizedWeight
  simp_rw [← scaleAt_apply, cell_factor hzero hinv psi]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul,
    Finset.prod_inv_distrib, ← map_prod]

end Mo375271.GammaNormalization

end FileScopeGammaNormalization

-- PairFactors
section FileScopePairFactors

open MvPolynomial
open Mo375271.GammaNormalization

namespace Mo375271.PairFactors

section Scaling

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

noncomputable def scalePower (w : R) : PowerSeries ℚ →+* PowerSeries R :=
  (PowerSeries.rescale w).comp (PowerSeries.map (algebraMap ℚ R))

theorem map_scalePower (f : R →ₐ[ℚ] S) (w : R) (q : PowerSeries ℚ) :
    PowerSeries.map f.toRingHom (scalePower w q) = scalePower (f w) q := by
  ext n
  simp only [scalePower, RingHom.comp_apply, PowerSeries.coeff_map, PowerSeries.coeff_rescale,
    map_mul, map_pow]
  change f w ^ n * f (algebraMap ℚ R (PowerSeries.coeff n q)) =
    f w ^ n * algebraMap ℚ S (PowerSeries.coeff n q)
  rw [f.commutes]

/-- The factor corresponding to one directed difference of two cell locations. -/
noncomputable def tangentPair (gamma g : PowerSeries ℚ) (a b w : R) : PowerSeries R :=
  scalePower (w + a) g * scalePower (w + b) g *
    scalePower w (gammaTail gamma) * scalePower (w + a + b) (gammaTail gamma)

theorem map_tangentPair (f : R →ₐ[ℚ] S) (gamma g : PowerSeries ℚ) (a b w : R) :
    PowerSeries.map f.toRingHom (tangentPair gamma g a b w) =
      tangentPair gamma g (f a) (f b) (f w) := by
  simp only [tangentPair, map_mul, map_scalePower, map_add]

private theorem scalePower_unit {gamma g : PowerSeries ℚ}
    (hinv : gammaTail gamma * g = 1) (w : R) :
    scalePower w g * scalePower w (gammaTail gamma) = 1 := by
  rw [← map_mul, mul_comm g (gammaTail gamma), hinv, map_one]

theorem tangentPair_zero_left {gamma g : PowerSeries ℚ}
    (hinv : gammaTail gamma * g = 1) (b w : R) :
    tangentPair gamma g 0 b w = 1 := by
  unfold tangentPair
  simp only [add_zero]
  calc
    _ = (scalePower w g * scalePower w (gammaTail gamma)) *
        (scalePower (w + b) g * scalePower (w + b) (gammaTail gamma)) := by ac_rfl
    _ = 1 := by rw [scalePower_unit hinv, scalePower_unit hinv, mul_one]

theorem tangentPair_zero_right {gamma g : PowerSeries ℚ}
    (hinv : gammaTail gamma * g = 1) (a w : R) :
    tangentPair gamma g a 0 w = 1 := by
  unfold tangentPair
  simp only [add_zero]
  calc
    _ = (scalePower w g * scalePower w (gammaTail gamma)) *
        (scalePower (w + a) g * scalePower (w + a) (gammaTail gamma)) := by ac_rfl
    _ = 1 := by rw [scalePower_unit hinv, scalePower_unit hinv, mul_one]

end Scaling

section Divisibility

variable {σ : Type*} [DecidableEq σ]

noncomputable def setVariableZero (i : σ) : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial σ ℚ :=
  MvPolynomial.aeval fun j => if j = i then 0 else X j

@[simp] theorem setVariableZero_same (i : σ) :
    setVariableZero i (X i : MvPolynomial σ ℚ) = 0 := by
  simp [setVariableZero]

theorem setVariableZero_other {i j : σ} (hj : j ≠ i) :
    setVariableZero i (X j : MvPolynomial σ ℚ) = X j := by
  simp [setVariableZero, hj]

private theorem X_dvd_sub_setVariableZero (i : σ) (p : MvPolynomial σ ℚ) :
    X i ∣ p - setVariableZero i p := by
  apply MvPolynomial.induction_on p
  · intro q
    simp [setVariableZero]
  · intro p q hp hq
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  · intro p j hp
    by_cases hji : j = i
    · subst j
      rw [map_mul, setVariableZero_same, mul_zero, sub_zero]
      exact ⟨p, mul_comm _ _⟩
    · rw [map_mul, setVariableZero_other hji, ← sub_mul]
      exact dvd_mul_of_dvd_left hp _

theorem two_variables_dvd {i j : σ} (hne : i ≠ j) (p : MvPolynomial σ ℚ)
    (hi : setVariableZero i p = 0) (hj : setVariableZero j p = 0) :
    X i * X j ∣ p := by
  have hx : X i ∣ p := by simpa only [hi, sub_zero] using X_dvd_sub_setVariableZero i p
  obtain ⟨q, hq⟩ := hx
  have hqzero : setVariableZero j q = 0 := by
    have h := congrArg (setVariableZero j) hq
    rw [hj, map_mul, setVariableZero_other hne] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (X_ne_zero i)
  have hy : X j ∣ q := by simpa only [hqzero, sub_zero] using X_dvd_sub_setVariableZero j q
  obtain ⟨r, hr⟩ := hy
  exact ⟨r, by rw [hq, hr, mul_assoc]⟩

theorem tangentPair_coeff_dvd {i j : σ} (hne : i ≠ j) {gamma g : PowerSeries ℚ}
    (hinv : gammaTail gamma * g = 1) (w : MvPolynomial σ ℚ) (n : ℕ) :
    X i * X j ∣ PowerSeries.coeff n (tangentPair gamma g (X i) (X j) w - 1) := by
  apply two_variables_dvd hne
  · have hmap : PowerSeries.map (setVariableZero i).toRingHom
        (tangentPair gamma g (X i) (X j) w - 1) = 0 := by
      rw [map_sub, map_one, map_tangentPair, setVariableZero_same, tangentPair_zero_left hinv,
        sub_self]
    change (setVariableZero i).toRingHom
      (PowerSeries.coeff n (tangentPair gamma g (X i) (X j) w - 1)) = 0
    simpa only [PowerSeries.coeff_map, map_zero] using
      congrArg (fun p : PowerSeries (MvPolynomial σ ℚ) => PowerSeries.coeff n p) hmap
  · have hmap : PowerSeries.map (setVariableZero j).toRingHom
        (tangentPair gamma g (X i) (X j) w - 1) = 0 := by
      rw [map_sub, map_one, map_tangentPair, setVariableZero_same, tangentPair_zero_right hinv,
        sub_self]
    change (setVariableZero j).toRingHom
      (PowerSeries.coeff n (tangentPair gamma g (X i) (X j) w - 1)) = 0
    simpa only [PowerSeries.coeff_map, map_zero] using
      congrArg (fun p : PowerSeries (MvPolynomial σ ℚ) => PowerSeries.coeff n p) hmap

end Divisibility
end Mo375271.PairFactors

end FileScopePairFactors

-- SeriesJets
section FileScopeSeriesJets

open scoped BigOperators
open Mo375271.PairFactors

namespace Mo375271.SeriesJets

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Agreement of all coefficients of degree strictly below the cutoff. -/
def Agree (cutoff : ℕ) (f g : PowerSeries R) : Prop :=
  ∀ d < cutoff, PowerSeries.coeff d f = PowerSeries.coeff d g

theorem Agree.refl (cutoff : ℕ) (f : PowerSeries R) : Agree cutoff f f :=
  fun _ _ => rfl

theorem Agree.symm {cutoff : ℕ} {f g : PowerSeries R} (h : Agree cutoff f g) :
    Agree cutoff g f :=
  fun d hd => (h d hd).symm

theorem Agree.trans {cutoff : ℕ} {f g h : PowerSeries R}
    (hfg : Agree cutoff f g) (hgh : Agree cutoff g h) :
    Agree cutoff f h :=
  fun d hd => (hfg d hd).trans (hgh d hd)

theorem Agree.add {cutoff : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries R}
    (hf : Agree cutoff f₁ f₂) (hg : Agree cutoff g₁ g₂) :
    Agree cutoff (f₁ + g₁) (f₂ + g₂) := by
  intro d hd
  simp only [map_add, hf d hd, hg d hd]

theorem Agree.mul {cutoff : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries R}
    (hf : Agree cutoff f₁ f₂) (hg : Agree cutoff g₁ g₂) :
    Agree cutoff (f₁ * g₁) (f₂ * g₂) := by
  intro d hd
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl ?_
  intro pair hp
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf pair.1 (by omega), hg pair.2 (by omega)]

theorem Agree.pow {cutoff : ℕ} {f g : PowerSeries R}
    (h : Agree cutoff f g) (n : ℕ) : Agree cutoff (f ^ n) (g ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Agree.refl _ _
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem Agree.map {cutoff : ℕ} {f g : PowerSeries R} (c : R →+* S)
    (h : Agree cutoff f g) :
    Agree cutoff (PowerSeries.map c f) (PowerSeries.map c g) := by
  intro d hd
  simp only [PowerSeries.coeff_map, h d hd]

theorem agree_sum {ι : Type*} (s : Finset ι) {cutoff : ℕ} {f g : ι → PowerSeries R}
    (h : ∀ i ∈ s, Agree cutoff (f i) (g i)) :
    Agree cutoff (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro d hd
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i hi => h i hi d hd

/-- The degree-restricted polynomial, regarded as a power series. -/
noncomputable def jet (cutoff : ℕ) (f : PowerSeries R) : PowerSeries R :=
  (PowerSeries.trunc cutoff f : Polynomial R)

theorem agree_jet (cutoff : ℕ) (f : PowerSeries R) : Agree cutoff (jet cutoff f) f := by
  intro d hd
  simp [jet, PowerSeries.coeff_trunc, hd]

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

theorem agree_prod {ι : Type*} (s : Finset ι) {cutoff : ℕ} {f g : ι → PowerSeries R}
    (h : ∀ i ∈ s, Agree cutoff (f i) (g i)) :
    Agree cutoff (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Agree.refl _ _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Agree.rescale {cutoff : ℕ} {f g : PowerSeries R}
    (h : Agree cutoff f g) (w : R) :
    Agree cutoff (PowerSeries.rescale w f) (PowerSeries.rescale w g) := by
  intro d hd
  simp only [PowerSeries.coeff_rescale, h d hd]

end CommSemiring

theorem scalePower_jet {A : Type*} [CommRing A] [Algebra ℚ A]
    (cutoff : ℕ) (w : A) (f : PowerSeries ℚ) :
    Agree cutoff (scalePower w (jet cutoff f)) (scalePower w f) := by
  simp only [scalePower, RingHom.comp_apply]
  exact (((agree_jet cutoff f).map (algebraMap ℚ A)).rescale w)

end Mo375271.SeriesJets

end FileScopeSeriesJets

-- PositivePartition
section FileScopePositivePartition

open scoped BigOperators
open OMA.S_mo_375271
open Mo375271.GammaNormalization
open Mo375271.MarkedSeries
open Mo375271.PairFactors

namespace Mo375271.PositivePartition

abbrev FormalX := PowerSeries Coeff
abbrev MarkedPositive := PowerSeries FormalX

noncomputable def embed : FormalX →+* Series :=
  HahnSeries.ofPowerSeries ℤ Coeff

noncomputable def embedMarked : MarkedPositive →+* PowerSeries Series :=
  PowerSeries.map embed

theorem embed_scalePower (s : PowerSeries ℚ) (w : Coeff) :
    embed (scalePower w s) = scaleAt w s := rfl

theorem embed_field_constant (c : Coeff) :
    embed (PowerSeries.C c) = liftCoeff c := rfl

theorem embed_field_constant_inv (c : Coeff) :
    embed (PowerSeries.C (c⁻¹)) = (liftCoeff c)⁻¹ := by
  rw [embed_field_constant, map_inv₀]

noncomputable def positiveMarker {d : ℕ} (part : Nat.Partition d)
    (phi : PowerSeries ℚ) : FormalX :=
  ∑ b ∈ cells part, scalePower (location b) phi

noncomputable def positiveWeight {d : ℕ} (part : Nat.Partition d)
    (psi g : PowerSeries ℚ) : FormalX :=
  ∏ b ∈ cells part, scalePower (location b) psi *
    scalePower (weight1 part b) g * scalePower (weight2 part b) g

theorem embed_positiveMarker {d : ℕ} (part : Nat.Partition d) (phi : PowerSeries ℚ) :
    embed (positiveMarker part phi) = marker part phi := by
  simp only [positiveMarker, marker, map_sum, embed_scalePower, scaleAt_apply]

theorem embed_positiveWeight {d : ℕ} (part : Nat.Partition d) (psi g : PowerSeries ℚ) :
    embed (positiveWeight part psi g) = normalizedWeight part psi g := by
  simp only [positiveWeight, normalizedWeight, map_prod, map_mul, embed_scalePower]

theorem embed_rescaledExp (m : FormalX) :
    PowerSeries.map embed (PowerSeries.rescale m (PowerSeries.exp FormalX)) = markExp (embed m) := by
  unfold markExp
  rw [← PowerSeries.map_exp embed]
  apply PowerSeries.ext
  intro k
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_rescale, map_mul, map_pow]

noncomputable def positivePack {d : ℕ} (part : Nat.Partition d)
    (phi psi g : PowerSeries ℚ) : MarkedPositive :=
  PowerSeries.C (positiveWeight part psi g) *
    PowerSeries.rescale (positiveMarker part phi) (PowerSeries.exp FormalX)

noncomputable def positiveWithEuler {d : ℕ} (part : Nat.Partition d)
    (phi psi g : PowerSeries ℚ) : MarkedPositive :=
  PowerSeries.C (PowerSeries.C ((tangentEuler part)⁻¹)) * positivePack part phi psi g

theorem originalPacked_eq_positive {d : ℕ} (part : Nat.Partition d)
    (phi psi : PowerSeries ℚ) {gamma g : PowerSeries ℚ}
    (hzero : PowerSeries.coeff 0 gamma = 0) (hinv : gammaTail gamma * g = 1) :
    packed part phi psi gamma =
      PowerSeries.C ((seriesX⁻¹) ^ (2 * (cells part).card)) *
        embedMarked (positiveWithEuler part phi psi g) := by
  rw [packed, weight_factorization part psi hzero hinv]
  simp only [positiveWithEuler, positivePack, map_mul, embed_rescaledExp,
    embedMarked, PowerSeries.map_C, embed_field_constant_inv, embed_positiveMarker,
    embed_positiveWeight, mul_assoc]

noncomputable def positiveLocal (d : ℕ) (phi psi g : PowerSeries ℚ) : MarkedPositive :=
  ∑ part : Nat.Partition d, positiveWithEuler part phi psi g

theorem originalLocal_eq_positive (d : ℕ) (hcard : ∀ l : Nat.Partition d, (cells l).card = d)
    (phi psi : PowerSeries ℚ) {gamma g : PowerSeries ℚ}
    (hzero : PowerSeries.coeff 0 gamma = 0) (hinv : gammaTail gamma * g = 1) :
    localSeries d phi psi gamma =
      PowerSeries.C ((seriesX⁻¹) ^ (2 * d)) * embedMarked (positiveLocal d phi psi g) := by
  simp only [localSeries, positiveLocal, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [originalPacked_eq_positive l phi psi hzero hinv, hcard l]

noncomputable def positivePartitionSeries (phi psi g : PowerSeries ℚ) :
    PowerSeries MarkedPositive :=
  PowerSeries.mk fun d => if d = 0 then 1 else positiveLocal d phi psi g

theorem coeff_positivePartitionSeries (d : ℕ) (phi psi g : PowerSeries ℚ) :
    PowerSeries.coeff d (positivePartitionSeries phi psi g) =
      if d = 0 then 1 else positiveLocal d phi psi g := by
  simp [positivePartitionSeries]

end Mo375271.PositivePartition

end FileScopePositivePartition

-- LogNaturality
section FileScopeLogNaturality

open scoped PowerSeries
open PowerSeries

namespace Mo375271.LogNaturality

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

omit [Algebra ℚ R] in
private theorem hasSubst_sub_one (Z : R⟦X⟧) (hZ : coeff 0 Z = 1) : HasSubst (Z - 1) := by
  apply HasSubst.of_constantCoeff_zero'
  rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff, hZ, sub_self]

theorem map_logOf (f : R →+* S) (Z : R⟦X⟧) (hZ : coeff 0 Z = 1) :
    map f (logOf Z) = logOf (map f Z) := by
  have h := PowerSeries.map_subst (h := f) (hasSubst_sub_one Z hZ) (log R)
  change map f (subst (Z-1) (log R)) = subst (map f (Z-1)) (map f (log R)) at h
  rw [map_sub, map_one, map_log] at h
  exact h

theorem algHom_logOf (f : R →ₐ[ℚ] S) (Z : R⟦X⟧) (hZ : coeff 0 Z = 1) :
    map f.toRingHom (logOf Z) = logOf (map f.toRingHom Z) :=
  map_logOf f.toRingHom Z hZ

theorem rescale_logOf (a : R) (Z : R⟦X⟧) (hZ : coeff 0 Z = 1) :
    rescale a (logOf Z) = logOf (rescale a Z) := by
  rw [logOf_eq, logOf_eq, rescale_eq_subst,
    subst_comp_subst_apply (hasSubst_sub_one Z hZ) (HasSubst.smul_X' a),
    ← rescale_eq_subst, map_sub, map_one]

theorem coeff_logOf_rescale (a : R) (Z : R⟦X⟧) (hZ : coeff 0 Z = 1) (n : ℕ) :
    coeff n (logOf (rescale a Z)) = a ^ n * coeff n (logOf Z) := by
  rw [← rescale_logOf a Z hZ, coeff_rescale]

theorem coeff_logOf_map (f : R →+* S) (Z : R⟦X⟧) (hZ : coeff 0 Z = 1) (n : ℕ) :
    coeff n (logOf (map f Z)) = f (coeff n (logOf Z)) := by
  rw [← map_logOf f Z hZ, coeff_map]

theorem coeff_logOf_rescale_C (a : R) (Z : PowerSeries (PowerSeries R))
    (hZ : coeff 0 Z = 1) (n k : ℕ) :
    coeff k (coeff n (logOf (rescale (C a) Z))) = a ^ n * coeff k (coeff n (logOf Z)) := by
  rw [coeff_logOf_rescale _ Z hZ, ← map_pow, coeff_C_mul]

theorem coeff_marked_logOf_map (f : R →+* S) (Z : PowerSeries (PowerSeries R))
    (hZ : coeff 0 Z = 1) (n k : ℕ) :
    coeff k (coeff n (logOf (map (map f) Z))) = f (coeff k (coeff n (logOf Z))) := by
  rw [coeff_logOf_map _ Z hZ, coeff_map]

theorem coeff_triple_logOf_map (f : R →+* S) (Z : PowerSeries (PowerSeries (PowerSeries R)))
    (hZ : coeff 0 Z = 1) (n k d : ℕ) :
    coeff d (coeff k (coeff n (logOf (map (map (map f)) Z)))) =
      f (coeff d (coeff k (coeff n (logOf Z)))) := by
  rw [coeff_marked_logOf_map _ Z hZ, coeff_map]

end Mo375271.LogNaturality

end FileScopeLogNaturality

-- LaurentLogNaturality
section FileScopeLaurentLogNaturality

open scoped PowerSeries
open OMA.S_mo_375271 PowerSeries Mo375271.GammaNormalization

namespace Mo375271.LogNaturality

lemma inv_pow_cancel_pred {K : Type*} [Field K] {d : K} (hd : d ≠ 0)
    {n : ℕ} (hn : 0 < n) (b : K) :
    d⁻¹ ^ n * (d ^ (n-1) * b) = b/d := by
  cases n with
  | zero => omega
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ, ← mul_assoc _ _ b, div_eq_mul_inv]
    rw [mul_right_comm _ _ (d ^ k), inv_pow, inv_mul_cancel₀ (pow_ne_zero k hd)]
    simp [mul_comm]

theorem coeff_lift_pow_mul (s : Coeff) (n : ℕ) (v : Series) (j : ℤ) :
    ((liftCoeff s)^n * v).coeff j = s^n * v.coeff j := by
  rw [← map_pow, liftCoeff, RingHom.comp_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]

theorem coeff_seriesX_inv_sq (n : ℕ) (v : Series) (j : ℤ) :
    (((seriesX⁻¹)^2)^n * v).coeff j = v.coeff (j + 2 * (n : ℤ)) := by
  rw [← pow_mul, seriesX, HahnSeries.ofPowerSeries_X, HahnSeries.inv_single, inv_one,
    HahnSeries.single_pow, HahnSeries.coeff_single_mul, one_pow, one_mul]
  congr 1
  simp

theorem coeff_zero_seriesX_inv_sq (n : ℕ) (v : Series) :
    (((seriesX⁻¹)^2)^n * v).coeff 0 = v.coeff (2 * (n : ℤ)) := by
  simpa only [zero_add] using coeff_seriesX_inv_sq n v 0

theorem shift_marked_log (Z : PowerSeries (PowerSeries Series))
    (hZ : coeff 0 Z = 1) (n k : ℕ) :
    (coeff k (coeff n (logOf (rescale (C ((seriesX⁻¹)^2)) Z)))).coeff 0 =
      (coeff k (coeff n (logOf Z))).coeff (2 * (n : ℤ)) := by
  rw [coeff_logOf_rescale_C _ Z hZ, coeff_zero_seriesX_inv_sq]

theorem scale_marked_log (s : Coeff) (Z : PowerSeries (PowerSeries Series))
    (hZ : coeff 0 Z = 1) (n k : ℕ) (j : ℤ) :
    (coeff k (coeff n (logOf (rescale (C (liftCoeff s)) Z)))).coeff j =
      s^n * (coeff k (coeff n (logOf Z))).coeff j := by
  rw [coeff_logOf_rescale_C _ Z hZ, coeff_lift_pow_mul]

theorem shift_scale_marked_log {d : Coeff} (hd : d ≠ 0)
    {n : ℕ} (hn : 0 < n) (k : ℕ) (Z : PowerSeries (PowerSeries Series))
    (hZ : coeff 0 Z = 1) (b : Coeff)
    (hb : (coeff k (coeff n (logOf Z))).coeff (2 * (n : ℤ)) = d^(n-1)*b) :
    (coeff k (coeff n (logOf (rescale (C ((seriesX⁻¹)^2))
      (rescale (C (liftCoeff d⁻¹)) Z))))).coeff 0 = b / d := by
  have hscaled : coeff 0 (rescale (C (liftCoeff d⁻¹)) Z) = 1 := by
    simp only [coeff_rescale, pow_zero, one_mul, hZ]
  rw [shift_marked_log _ hscaled, scale_marked_log _ Z hZ, hb, inv_pow_cancel_pred hd hn]

theorem coeff_powerToLaurent_marked_log (Z : PowerSeries (PowerSeries (PowerSeries Coeff)))
    (hZ : coeff 0 Z = 1) (n k d : ℕ) :
    (coeff k (coeff n (logOf (map (map (HahnSeries.ofPowerSeries ℤ Coeff)) Z)))).coeff (d : ℤ) =
      coeff d (coeff k (coeff n (logOf Z))) := by
  rw [coeff_marked_logOf_map _ Z hZ, HahnSeries.ofPowerSeries_apply_coeff]

end Mo375271.LogNaturality

end FileScopeLaurentLogNaturality

-- OuterCount
section FileScopeOuterCount

open scoped BigOperators PowerSeries
open OMA.S_mo_375271

namespace Mo375271.OuterPartitions

lemma aut_mul_countPerms {n : ℕ} (p : Nat.Partition n) :
    aut p * p.parts.countPerms = p.parts.card.factorial := by
  have hf : (⇑p.parts.toFinsupp : ℕ → ℕ) = (fun a => p.parts.count a) :=
    funext (Multiset.toFinsupp_apply p.parts)
  simpa only [aut, hf, Multiset.countPerms, Finsupp.multinomial_eq,
    Multiset.toFinsupp_support, Multiset.toFinsupp_apply, Multiset.toFinset_sum_count_eq]
    using Nat.multinomial_spec p.parts.toFinset (fun a => p.parts.count a)

lemma parts_card_le {n : ℕ} (p : Nat.Partition n) : p.parts.card ≤ n := by
  have aux (m : Multiset ℕ) (hp : ∀ i ∈ m, 0 < i) : m.card ≤ m.sum := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      have ha := hp a (by simp)
      have hm := ih (fun i hi => hp i (by simp [hi]))
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  exact (aux _ (fun _ h => p.parts_pos h)).trans_eq p.parts_sum

lemma parts_card_ne_zero {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) : p.parts.card ≠ 0 := by
  intro h
  have he : p.parts = 0 := Multiset.card_eq_zero.mp h
  have hs := p.parts_sum
  simp [he] at hs
  omega

lemma rows_prod {R : Type*} [CommMonoid R] {n : ℕ} (p : Nat.Partition n) (f : ℕ → R) :
    (∏ i : Fin (rows p).length, f ((rows p).get i)) = (p.parts.map f).prod := by
  have h (l : List ℕ) : (∏ i : Fin l.length, f (l.get i)) = (l.map f).prod := by
    rw [← List.prod_ofFn]
    change (List.ofFn (f ∘ l.get)).prod = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [h, ← Multiset.prod_coe, ← Multiset.map_coe]
  unfold rows
  rw [Multiset.sort_eq]

lemma sum_sym_parts {R : Type*} [AddCommMonoid R] (n k : ℕ) (F : Multiset ℕ → R) :
    (∑ t ∈ ((Finset.Icc 1 n).sym k).filter (fun m => m.1.sum = n), F t.1) =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card = k), F p.parts := by
  classical
  symm
  apply Finset.sum_bij (fun p hp => (⟨p.parts, (Finset.mem_filter.mp hp).2⟩ : Sym ℕ k))
  · intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_sym_iff.mpr ?_, p.parts_sum⟩
    exact fun a ha => Finset.mem_Icc.mpr ⟨p.parts_pos ha, p.le_of_mem_parts ha⟩
  · intro p hp q hq he
    exact Nat.Partition.ext (congrArg Subtype.val he)
  · intro t ht
    obtain ⟨hentries, hsum⟩ := Finset.mem_filter.mp ht
    let p : Nat.Partition n := ⟨t.1, fun {i} hi =>
      (Finset.mem_Icc.mp (Finset.mem_sym_iff.mp hentries i hi)).1, hsum⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, Subtype.ext rfl⟩
  · intro p hp
    rfl

end Mo375271.OuterPartitions

end FileScopeOuterCount

-- OuterCoeffs
section FileScopeOuterCoeffs

open scoped BigOperators PowerSeries
open PowerSeries OMA.S_mo_375271

namespace Mo375271.OuterPartitions

variable {R : Type*} [CommRing R]

noncomputable def positiveTrunc (n : ℕ) (f : ℕ → R) : R⟦X⟧ :=
  ∑ j ∈ Finset.Icc 1 n, monomial j (f j)

lemma coeff_positiveTrunc (n j : ℕ) (f : ℕ → R) :
    coeff j (positiveTrunc n f) = if j ∈ Finset.Icc 1 n then f j else 0 := by
  simp only [positiveTrunc, map_sum, coeff_monomial, Finset.sum_ite_eq]

lemma positiveTrunc_eq (n : ℕ) (Z : R⟦X⟧) (hZ : coeff 0 Z = 1) :
    positiveTrunc n (fun j => coeff j Z) = (trunc (n+1) (Z-1) : R⟦X⟧) := by
  apply PowerSeries.ext
  intro j
  rw [coeff_positiveTrunc, Polynomial.coeff_coe, coeff_trunc, map_sub, coeff_one]
  by_cases hj0 : j = 0
  · subst j
    simp [hZ]
  · by_cases hj : j ≤ n
    · have hpos : 1 ≤ j := by omega
      simp [hpos, hj, Nat.lt_succ_of_le hj, hj0]
    · have hnle : ¬ j < n + 1 := by omega
      simp [hj, hnle]

lemma coeff_pow_trunc (n k : ℕ) (Z : R⟦X⟧) (hZ : coeff 0 Z = 1) :
    coeff n ((Z - 1) ^ k) = coeff n ((positiveTrunc n (fun j => coeff j Z)) ^ k) := by
  rw [positiveTrunc_eq _ _ hZ]
  exact (coeff_coe_trunc_of_lt (f := (Z-1)^k) (Nat.lt_succ_self n)).symm.trans <|
    (congrArg ((fun t : Polynomial R => coeff n (t : R⟦X⟧)))
      (trunc_trunc_pow (Z-1) (n+1) k).symm).trans
      (coeff_coe_trunc_of_lt (Nat.lt_succ_self n))

lemma prod_monomials (m : Multiset ℕ) (f : ℕ → R) :
    (m.map (fun j => monomial j (f j))).prod = monomial m.sum ((m.map f).prod) := by
  induction m using Multiset.induction_on with
  | empty => simp [monomial_zero_eq_C]
  | cons a m ih => simp [ih, monomial_mul_monomial]

lemma coeff_positiveTrunc_pow (n k : ℕ) (f : ℕ → R) :
    coeff n ((positiveTrunc n f) ^ k) =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card = k),
        (p.parts.countPerms : R) * (p.parts.map f).prod := by
  classical
  rw [← sum_sym_parts n k (fun m => (m.countPerms : R) * (m.map f).prod),
    Finset.sum_filter, positiveTrunc, Finset.sum_pow, map_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [prod_monomials, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, coeff_monomial]
  change (t.1.countPerms : R) * (if n = t.1.sum then (t.1.map f).prod else 0) =
    (if t.1.sum = n then (t.1.countPerms : R) * (t.1.map f).prod else 0)
  by_cases h : n = t.1.sum
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

theorem coeff_pow_partitions (n k : ℕ) (Z : R⟦X⟧) (hZ : coeff 0 Z = 1) :
    coeff n ((Z - 1) ^ k) =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card = k),
        (p.parts.countPerms : R) * (p.parts.map (fun j => coeff j Z)).prod :=
  (coeff_pow_trunc n k Z hZ).trans (coeff_positiveTrunc_pow _ k _)

end Mo375271.OuterPartitions

end FileScopeOuterCoeffs

-- OuterLog
section FileScopeOuterLog

open scoped BigOperators PowerSeries
open PowerSeries OMA.S_mo_375271
namespace Mo375271.OuterPartitions

variable {R : Type*} [CommRing R] [Algebra ℚ R]

lemma signed_log_multinomial {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    -(coeff p.parts.card (log R)) * (p.parts.countPerms : R) =
      algebraMap ℚ R (((-1 : ℚ) ^ (rows p).length *
        ((rows p).length - 1).factorial) / (aut p : ℚ)) := by
  have hk := parts_card_ne_zero hn p
  have ha : aut p ≠ 0 := by
    intro ha
    have hm := aut_mul_countPerms p
    rw [ha, zero_mul] at hm
    exact Nat.factorial_ne_zero _ hm.symm
  have hmul : (aut p : ℚ) * (p.parts.countPerms : ℚ) = (p.parts.card.factorial : ℚ) := by
    exact_mod_cast aut_mul_countPerms p
  rw [coeff_log, if_neg hk, rows, Multiset.length_sort]
  have e (k c a : ℕ) (hk' : k ≠ 0) (ha' : a ≠ 0)
      (h : (a : ℚ) * c = (k.factorial : ℚ)) :
      -((-1 : ℚ)^(k+1) / k) * c = ((-1 : ℚ)^k * (k-1).factorial) / a := by
    cases k with
    | zero => contradiction
    | succ k =>
      rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul] at *
      have hqk : (↑(k+1) : ℚ) ≠ 0 := by positivity
      have hqa : (a : ℚ) ≠ 0 := by exact_mod_cast ha'
      rw [pow_succ (-1 : ℚ) (k+1)]
      apply (eq_div_iff hqa).2
      calc
        _ = ((-1 : ℚ)^(k+1) / (↑(k+1) : ℚ)) * ((a : ℚ) * c) := by ring
        _ = _ := by rw [h]; field_simp
  have hm := congrArg (algebraMap ℚ R) (e _ _ _ hk ha hmul)
  simpa only [map_mul, map_neg, map_natCast] using hm

theorem neg_coeff_logOf {n : ℕ} (hn : 0 < n) (Z : R⟦X⟧) (hZ : coeff 0 Z = 1) :
    -(coeff n (logOf Z)) =
      ∑ p : Nat.Partition n,
        algebraMap ℚ R (((-1 : ℚ) ^ (rows p).length *
          ((rows p).length - 1).factorial) / (aut p : ℚ)) *
        ∏ i : Fin (rows p).length, coeff ((rows p).get i) Z := by
  classical
  let weight (p : Nat.Partition n) : R :=
    (p.parts.countPerms : R) * (p.parts.map (fun j => coeff j Z)).prod
  have hsub : HasSubst (Z - 1) := HasSubst.of_constantCoeff_zero' <| by
    rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff, hZ, sub_self]
  rw [logOf_eq, coeff_subst' hsub]
  have hfinite :
      Function.support (fun d : ℕ => coeff d (log R) • coeff n ((Z-1)^d)) ⊆
        ↑(Finset.range (n+1)) := by
    intro k hk
    by_contra h
    have hkn : n < k := by simpa [Finset.mem_range] using h
    have he : (Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card = k) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p hp eqk
      exact (Nat.not_le_of_gt hkn) (eqk ▸ parts_card_le p)
    apply hk
    change coeff k (log R) • coeff n ((Z-1)^k) = 0
    rw [coeff_pow_partitions n k Z hZ, he, Finset.sum_empty, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hfinite, ← Finset.sum_neg_distrib]
  calc
    _ = ∑ k ∈ Finset.range (n+1),
          ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card = k),
          -(coeff p.parts.card (log R)) * weight p := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [coeff_pow_partitions n k Z hZ, smul_eq_mul, ← neg_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ p : Nat.Partition n, -(coeff p.parts.card (log R)) * weight p :=
      Finset.sum_fiberwise_of_maps_to
        (fun (p : Nat.Partition n) _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (parts_card_le p))) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [rows_prod p (fun j => coeff j Z)]
      change -(coeff p.parts.card (log R)) * ((p.parts.countPerms : R) * _) = _
      rw [← mul_assoc, signed_log_multinomial hn p]

end Mo375271.OuterPartitions

end FileScopeOuterLog

-- OuterMarked
section FileScopeOuterMarked

open scoped BigOperators PowerSeries
open OMA.S_mo_375271 PowerSeries

namespace Mo375271.OuterPartitions

open Mo375271.MarkedSeries

lemma cells_zero (p : Nat.Partition 0) : cells p = ∅ := by
  simp [cells]

lemma localSeries_zero (phi psi gamma : PowerSeries ℚ) :
    localSeries 0 phi psi gamma = 1 := by
  classical
  have hz (p : Nat.Partition 0) : packed p phi psi gamma = 1 := by
    simp [packed, marker, weight, cells_zero]
  simp [localSeries, hz]

/-- Marked partition generating function with size as its outer variable. -/
noncomputable def markedPartitionSeries (phi psi gamma : PowerSeries ℚ) :
    PowerSeries (PowerSeries Series) := PowerSeries.mk (fun d => localSeries d phi psi gamma)

@[simp] theorem coeff_markedPartitionSeries (phi psi gamma : PowerSeries ℚ) (d : ℕ) :
    coeff d (markedPartitionSeries phi psi gamma) = localSeries d phi psi gamma := by
  simp [markedPartitionSeries]

theorem connectedMarkedSum_eq_neg_coeff_log {n : ℕ} (hn : 0 < n)
    (phi psi gamma : PowerSeries ℚ) :
    connectedMarkedSum n phi psi gamma =
      -(coeff n (logOf (markedPartitionSeries phi psi gamma))) := by
  rw [neg_coeff_logOf hn _ (by simp [localSeries_zero])]
  unfold connectedMarkedSum MarkedSeries.outerWeight
  simp only [coeff_markedPartitionSeries]
  congr 1
  funext p
  congr 1
  exact (IsScalarTower.algebraMap_apply ℚ Series (PowerSeries Series) _).symm

theorem constantTerm_eq_log_marked {n : ℕ} (hn : 0 < n) (k : ℕ)
    (phi psi gamma : PowerSeries ℚ) :
    constantTerm n k phi psi gamma =
      ((k.factorial : Series) * coeff k (-(coeff n
        (logOf (markedPartitionSeries phi psi gamma))))).coeff 0 := by
  rw [constantTerm_eq_marked, connectedMarkedSum_eq_neg_coeff_log hn]

end Mo375271.OuterPartitions

end FileScopeOuterMarked

-- MarkedLogDenominator
section FileScopeMarkedLogDenominator

open scoped PowerSeries
open OMA.S_mo_375271 PowerSeries Mo375271.GammaNormalization
open Mo375271.OuterPartitions

namespace Mo375271.LogNaturality

theorem constantTerm_of_scaled_log {n : ℕ} (hn : 0 < n) (k : ℕ)
    (phi psi gamma : PowerSeries ℚ)
    {d : Coeff} (hd : d ≠ 0) (Z : PowerSeries (PowerSeries Series))
    (hZ : coeff 0 Z = 1)
    (hnormalized : markedPartitionSeries phi psi gamma =
        rescale (C ((seriesX⁻¹)^2)) (rescale (C (liftCoeff d⁻¹)) Z))
    (b : Coeff)
    (hb : (coeff k (coeff n (logOf Z))).coeff (2 * (n : ℤ)) = d^(n-1)*b) :
    constantTerm n k phi psi gamma = -((k.factorial : Coeff) * b) / d := by
  rw [constantTerm_eq_log_marked hn k, hnormalized, map_neg,
    ← nsmul_eq_mul, HahnSeries.coeff_nsmul, Pi.smul_apply, HahnSeries.coeff_neg, nsmul_eq_mul,
    shift_scale_marked_log hd hn k Z hZ b hb]
  ring

end Mo375271.LogNaturality

end FileScopeMarkedLogDenominator

-- QuadraticNumerator
section FileScopeQuadraticNumerator

open MvPolynomial

namespace Mo375271.QuadraticNumerator

abbrev Exponents := Fin 2 →₀ ℕ
abbrev TwoVariables := MvPolynomial (Fin 2) ℚ

private noncomputable def e20 : Exponents := Finsupp.single 0 2
private noncomputable def e02 : Exponents := Finsupp.single 1 2
private noncomputable def e11 : Exponents := Finsupp.single 0 1 + Finsupp.single 1 1

def swapVariables : Fin 2 → Fin 2 := Equiv.swap 0 1

@[simp] private theorem swap_zero : swapVariables 0 = 1 := by decide
@[simp] private theorem swap_one : swapVariables 1 = 0 := by decide

private theorem exp_expand (d : Exponents) :
    Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) = d := by
  apply Finsupp.ext
  intro i
  fin_cases i
  · change (Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) : Exponents) 0 = d 0
    simp
  · change (Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) : Exponents) 1 = d 1
    simp

private theorem degree_fin2 (d : Exponents) : d.degree = d 0 + d 1 := by
  calc
    d.degree = (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) : Exponents).degree :=
      congrArg (fun e : Exponents => e.degree) (exp_expand d).symm
    _ = _ := by rw [map_add, Finsupp.degree_single, Finsupp.degree_single]

private theorem exponent_cases (d : Exponents) (hd : d.degree = 2) :
    d = e20 ∨ d = e11 ∨ d = e02 := by
  rw [degree_fin2] at hd
  have h : (d 0 = 2 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 1) ∨ (d 0 = 0 ∧ d 1 = 2) := by
    omega
  rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · left
    have hsum := exp_expand d
    simpa [h₀, h₁, e20] using hsum.symm
  · right
    left
    have hsum := exp_expand d
    simpa [h₀, h₁, e11] using hsum.symm
  · right
    right
    have hsum := exp_expand d
    simpa [h₀, h₁, e02] using hsum.symm

private theorem e20_ne_e11 : e20 ≠ e11 := by
  intro h
  have h' := congrArg (fun d : Exponents => d 0) h
  norm_num [e20, e11] at h'

private theorem e20_ne_e02 : e20 ≠ e02 := by
  intro h
  have h' := congrArg (fun d : Exponents => d 0) h
  norm_num [e20, e02] at h'

private theorem e11_ne_e02 : e11 ≠ e02 := by
  intro h
  have h' := congrArg (fun d : Exponents => d 0) h
  norm_num [e11, e02] at h'

private theorem degree_e20 : e20.degree = 2 := by simp [e20, Finsupp.degree_single]
private theorem degree_e02 : e02.degree = 2 := by simp [e02, Finsupp.degree_single]
private theorem degree_e11 : e11.degree = 2 := by
  simp [e11, Finsupp.degree_single, map_add]

private theorem support_degree_two {p : TwoVariables}
    (hp : p.IsHomogeneous 2) :
    p = monomial e20 (coeff e20 p) + monomial e11 (coeff e11 p) + monomial e02 (coeff e02 p) := by
  classical
  apply MvPolynomial.ext
  intro d
  by_cases hd : d.degree = 2
  · rcases exponent_cases d hd with rfl | rfl | rfl
    · simp [coeff_monomial, e20_ne_e11.symm, e20_ne_e02.symm]
    · simp [coeff_monomial, e20_ne_e11, e11_ne_e02.symm]
    · simp [coeff_monomial, e20_ne_e02, e11_ne_e02]
  · have ha : d ≠ e20 := by rintro rfl; exact hd degree_e20
    have hb : d ≠ e11 := by rintro rfl; exact hd degree_e11
    have hc : d ≠ e02 := by rintro rfl; exact hd degree_e02
    rw [hp.coeff_eq_zero hd]
    simp [coeff_monomial, ha.symm, hb.symm, hc.symm]

private theorem swap_square_first : Finsupp.mapDomain swapVariables e20 = e02 := by
  simp [e20, e02, Finsupp.mapDomain_single]

private theorem swap_square_second : Finsupp.mapDomain swapVariables e02 = e20 := by
  simp [e20, e02, Finsupp.mapDomain_single]

private theorem swap_mixed : Finsupp.mapDomain swapVariables e11 = e11 := by
  simp [e11, Finsupp.mapDomain_add, Finsupp.mapDomain_single, add_comm]

private theorem square_form (i : Fin 2) (a : ℚ) :
    monomial (Finsupp.single i 2) a = C a * X i ^ 2 := by
  rw [X_pow_eq_monomial, C_mul_monomial, mul_one]

private theorem mixed_form (b : ℚ) : monomial e11 b = C b * X 0 * X 1 := by
  change monomial e11 b =
    C b * monomial (Finsupp.single (0 : Fin 2) 1) 1 *
      monomial (Finsupp.single 1 1) 1
  simp [e11, C_mul_monomial, monomial_mul]

theorem symmetric_degree_two {p : TwoVariables} (hp : p.IsHomogeneous 2)
    (hs : rename swapVariables p = p) :
    ∃ a b : ℚ, p = C a * X 0 ^ 2 + C b * X 0 * X 1 + C a * X 1 ^ 2 := by
  obtain hp' := support_degree_two hp
  set a := coeff e20 p
  set b := coeff e11 p
  set c := coeff e02 p
  have hswap :
      rename swapVariables (monomial e20 a + monomial e11 b + monomial e02 c) =
        monomial e02 a + monomial e11 b + monomial e20 c := by
    simp only [map_add, rename_monomial, swap_square_first, swap_square_second, swap_mixed]
  have hre :
      monomial e02 a + monomial e11 b + monomial e20 c =
        monomial e20 a + monomial e11 b + monomial e02 c := by
    rw [← hswap, ← hp', hs]
  have hca : c = a := by
    have h := congrArg (coeff e20) hre
    simpa [coeff_monomial, e20_ne_e11.symm, e20_ne_e02.symm] using h
  refine ⟨a, b, ?_⟩
  rw [hp', hca, mixed_form]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (square_form 0 a) rfl) (square_form 1 a)

open OMA.S_mo_375271

theorem denominator_form (f : Coeff) (p : TwoVariables) (hp : p.IsHomogeneous 2)
    (hs : rename swapVariables p = p)
    (hmul : t1 * t2 * f = algebraMap TwoVariables Coeff p) :
    ∃ a b : ℚ, f =
      ((a : Coeff) * t1 ^ 2 + (b : Coeff) * t1 * t2 + (a : Coeff) * t2 ^ 2) / (t1 * t2) := by
  obtain ⟨a, b, heq⟩ := symmetric_degree_two hp hs
  have hnonzero (i : Fin 2) : algebraMap TwoVariables Coeff (X i) ≠ 0 := by
    intro h
    apply X_ne_zero (R := ℚ) i
    apply IsFractionRing.injective TwoVariables Coeff
    simpa only [map_zero] using h
  have hC (q : ℚ) : algebraMap TwoVariables Coeff (C q) = (q : Coeff) := by
    change algebraMap TwoVariables Coeff (algebraMap ℚ TwoVariables q) = algebraMap ℚ Coeff q
    exact (IsScalarTower.algebraMap_apply ℚ TwoVariables Coeff q).symm
  refine ⟨a, b, (eq_div_iff (mul_ne_zero (hnonzero 0) (hnonzero 1))).mpr ?_⟩
  change f * (t1 * t2) = (a : Coeff) * t1 ^ 2 + (b : Coeff) * t1 * t2 + (a : Coeff) * t2 ^ 2
  rw [mul_comm f (t1 * t2), hmul, heq]
  simp only [map_add, map_mul, map_pow, hC, t1, t2]

end Mo375271.QuadraticNumerator

end FileScopeQuadraticNumerator

-- CoefficientCriterion
section FileScopeCoefficientCriterion

open MvPolynomial Finsupp
open OMA.S_mo_375271

namespace Mo375271.CoefficientCriterion

abbrev P := QuadraticNumerator.TwoVariables

noncomputable def doubleWeight : P := X 0 * X 1

private noncomputable def diagonalExponent (r : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 r + Finsupp.single 1 r

private theorem doubleWeight_pow (r : ℕ) :
    doubleWeight ^ r = monomial (diagonalExponent r) 1 := by
  rw [doubleWeight, mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, mul_one]
  rfl

private theorem degree_diagonalExponent (r : ℕ) : (diagonalExponent r).degree = r + r := by
  rw [diagonalExponent, map_add, Finsupp.degree_single, Finsupp.degree_single]

private theorem divided_homogeneous (n : ℕ) (hn : 0 < n) (p : P)
    (hp : (doubleWeight ^ (n - 1) * p).IsHomogeneous (2 * n)) :
    p.IsHomogeneous 2 := by
  intro d hd
  change weight (fun _ : Fin 2 => (1 : ℕ)) d = 2
  rw [← degree_eq_weight_one]
  by_contra hdegree
  have hshift : (diagonalExponent (n - 1) + d).degree ≠ 2 * n := by
    rw [map_add, degree_diagonalExponent]
    omega
  have hz := hp.coeff_eq_zero hshift
  rw [doubleWeight_pow, coeff_monomial_mul, one_mul] at hz
  exact hd hz

private theorem doubleWeight_swap : rename QuadraticNumerator.swapVariables doubleWeight = doubleWeight := by
  have h₀ : QuadraticNumerator.swapVariables 0 = 1 := by decide
  have h₁ : QuadraticNumerator.swapVariables 1 = 0 := by decide
  simp [doubleWeight, h₀, h₁, mul_comm]

private theorem doubleWeight_ne_zero : doubleWeight ≠ 0 :=
  mul_ne_zero (X_ne_zero (R := ℚ) 0) (X_ne_zero (R := ℚ) 1)

private theorem doubleWeight_coeff : algebraMap P Coeff doubleWeight = t1 * t2 := by
  rw [doubleWeight, map_mul]
  rfl

theorem original_denominator_of_polynomial (n : ℕ) (hn : 0 < n) (f : Coeff) (c : P)
    (hdiv : doubleWeight ^ (n - 1) ∣ c)
    (hhom : c.IsHomogeneous (2 * n))
    (hsym : rename QuadraticNumerator.swapVariables c = c)
    (hf : f = algebraMap P Coeff c / (t1 * t2) ^ n) :
    ∃ a b : ℚ, f =
      ((a : Coeff) * t1 ^ 2 + (b : Coeff) * t1 * t2 + (a : Coeff) * t2 ^ 2) / (t1 * t2) := by
  obtain ⟨p, rfl⟩ := hdiv
  have hp := divided_homogeneous n hn p hhom
  have hsymp : rename QuadraticNumerator.swapVariables p = p := by
    simp only [map_mul, map_pow, doubleWeight_swap] at hsym
    exact mul_left_cancel₀ (pow_ne_zero _ doubleWeight_ne_zero) hsym
  have hnonzero : t1 * t2 ≠ 0 := by
    rw [← doubleWeight_coeff]
    intro e
    apply doubleWeight_ne_zero
    apply IsFractionRing.injective P Coeff
    simpa only [map_zero] using e
  apply QuadraticNumerator.denominator_form f p hp hsymp
  rw [hf, map_mul, map_pow, doubleWeight_coeff]
  have hpow : (t1 * t2) ^ n = (t1 * t2) ^ (n - 1) * (t1 * t2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [hpow]
  set D := t1 * t2
  have hD : D ≠ 0 := hnonzero
  field_simp [hD]

end Mo375271.CoefficientCriterion

end FileScopeCoefficientCriterion

-- NormalizedLog
section FileScopeNormalizedLog

open OMA.S_mo_375271 Mo375271.GammaNormalization Mo375271.PositivePartition
open Mo375271.MarkedSeries Mo375271.OuterPartitions Mo375271.LogNaturality
open Mo375271.CoefficientCriterion

namespace Mo375271.NormalizedLog

theorem originalSeries_eq_positiveRescale
    (hcard : ∀ d (part : Nat.Partition d), (cells part).card = d)
    (phi psi : PowerSeries ℚ) {gamma g : PowerSeries ℚ}
    (hzero : PowerSeries.coeff 0 gamma = 0) (hinv : gammaTail gamma * g = 1) :
    markedPartitionSeries phi psi gamma =
      PowerSeries.rescale (PowerSeries.C ((seriesX⁻¹)^2))
        (PowerSeries.map embedMarked (positivePartitionSeries phi psi g)) := by
  apply PowerSeries.ext
  intro d
  rw [coeff_markedPartitionSeries, PowerSeries.coeff_rescale,
    PowerSeries.coeff_map, coeff_positivePartitionSeries]
  by_cases hz : d = 0
  · rw [if_pos hz, hz, pow_zero, map_one, one_mul, localSeries_zero]
  · rw [if_neg hz, originalLocal_eq_positive d (hcard d) phi psi hzero hinv,
      ← map_pow, ← pow_mul]

noncomputable def positiveMass (D : Coeff) (phi psi g : PowerSeries ℚ) :
    PowerSeries MarkedPositive :=
  PowerSeries.rescale (PowerSeries.C (PowerSeries.C D)) (positivePartitionSeries phi psi g)

@[simp] theorem coeff_zero_positiveMass (D : Coeff) (phi psi g : PowerSeries ℚ) :
    PowerSeries.coeff 0 (positiveMass D phi psi g) = 1 := by
  simp [positiveMass, PowerSeries.coeff_rescale, coeff_positivePartitionSeries]

theorem embedMarked_doubleConstant (D : Coeff) :
    embedMarked (PowerSeries.C (PowerSeries.C D)) = PowerSeries.C (liftCoeff D) := by
  rw [embedMarked, PowerSeries.map_C, embed_field_constant]

theorem map_positiveMass_rescale {D : Coeff} (hD : D ≠ 0) (phi psi g : PowerSeries ℚ) :
    PowerSeries.rescale (PowerSeries.C (liftCoeff D⁻¹))
      (PowerSeries.map embedMarked (positiveMass D phi psi g)) =
      PowerSeries.map embedMarked (positivePartitionSeries phi psi g) := by
  have hc : PowerSeries.C (liftCoeff D⁻¹) * PowerSeries.C (liftCoeff D) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel₀ hD, map_one, map_one]
  apply PowerSeries.ext
  intro d
  simp only [positiveMass, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
    map_mul, map_pow, embedMarked_doubleConstant]
  rw [← mul_assoc, ← mul_pow, hc, one_pow, one_mul]

theorem originalSeries_eq_massRescale
    (hcard : ∀ d (part : Nat.Partition d), (cells part).card = d)
    (phi psi : PowerSeries ℚ) {gamma g : PowerSeries ℚ}
    (hzero : PowerSeries.coeff 0 gamma = 0) (hinv : gammaTail gamma * g = 1)
    {D : Coeff} (hD : D ≠ 0) :
    markedPartitionSeries phi psi gamma =
      PowerSeries.rescale (PowerSeries.C ((seriesX⁻¹)^2))
        (PowerSeries.rescale (PowerSeries.C (liftCoeff D⁻¹))
          (PowerSeries.map embedMarked (positiveMass D phi psi g))) := by
  rw [map_positiveMass_rescale hD, originalSeries_eq_positiveRescale hcard phi psi hzero hinv]

noncomputable def massCoefficient (n k : ℕ) (phi psi g : PowerSeries ℚ) : Coeff :=
  PowerSeries.coeff (2 * n) (PowerSeries.coeff k
    (PowerSeries.coeff n (PowerSeries.logOf (positiveMass (t1 * t2) phi psi g))))

theorem doubleWeight_map : algebraMap P Coeff doubleWeight = t1 * t2 := by
  rw [doubleWeight, map_mul]
  rfl

theorem product_nonzero : t1 * t2 ≠ 0 := by
  rw [← doubleWeight_map]
  exact (map_ne_zero_iff (algebraMap P Coeff) (IsFractionRing.injective P Coeff)).mpr
    (mul_ne_zero (MvPolynomial.X_ne_zero (R := ℚ) 0) (MvPolynomial.X_ne_zero (R := ℚ) 1))

theorem constantTerm_eq_massCoefficient
    (hcard : ∀ d (part : Nat.Partition d), (cells part).card = d)
    {n : ℕ} (hn : 0 < n) (k : ℕ) (phi psi : PowerSeries ℚ) {gamma g : PowerSeries ℚ}
    (hzero : PowerSeries.coeff 0 gamma = 0) (hinv : gammaTail gamma * g = 1)
    (b : Coeff) (hb : massCoefficient n k phi psi g = (t1 * t2)^(n-1)*b) :
    constantTerm n k phi psi gamma = -((k.factorial : Coeff) * b) / (t1 * t2) := by
  let Z := PowerSeries.map embedMarked (positiveMass (t1 * t2) phi psi g)
  have hZ : PowerSeries.coeff 0 Z = 1 := by
    simp only [Z, PowerSeries.coeff_map, coeff_zero_positiveMass, map_one]
  have heq := originalSeries_eq_massRescale hcard phi psi hzero hinv product_nonzero
  apply constantTerm_of_scaled_log hn k phi psi gamma product_nonzero Z hZ heq b
  have hcast : 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) := by norm_cast
  rw [hcast]
  rw [show Z = PowerSeries.map (PowerSeries.map (HahnSeries.ofPowerSeries ℤ Coeff))
    (positiveMass (t1 * t2) phi psi g) from rfl,
    coeff_powerToLaurent_marked_log _ (coeff_zero_positiveMass _ _ _ _)]
  exact hb

theorem denominator_of_massCoefficient
    (hcard : ∀ d (part : Nat.Partition d), (cells part).card = d)
    {n : ℕ} (hn : 0 < n) (k : ℕ) (phi psi : PowerSeries ℚ) {gamma g : PowerSeries ℚ}
    (hzero : PowerSeries.coeff 0 gamma = 0) (hinv : gammaTail gamma * g = 1)
    (c : P) (hc : massCoefficient n k phi psi g = algebraMap P Coeff c)
    (hdiv : doubleWeight ^ (n - 1) ∣ c)
    (hhom : c.IsHomogeneous (2 * n))
    (hsym : MvPolynomial.rename Mo375271.QuadraticNumerator.swapVariables c = c) :
    ∃ a b : ℚ, constantTerm n k phi psi gamma =
      ((a : Coeff) * t1 ^ 2 + (b : Coeff) * t1 * t2 + (a : Coeff) * t2 ^ 2) / (t1 * t2) := by
  let r : ℚ := -(k.factorial : ℚ)
  let c' := MvPolynomial.C r * c
  have hdiv' : doubleWeight ^ (n - 1) ∣ c' := by
    simpa only [c', mul_comm (MvPolynomial.C r) c] using dvd_mul_of_dvd_left hdiv (MvPolynomial.C r)
  have hhom' : c'.IsHomogeneous (2 * n) := by
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (σ := Fin 2) r).mul hhom
  have hsym' : MvPolynomial.rename Mo375271.QuadraticNumerator.swapVariables c' = c' := by
    simp only [c', map_mul, MvPolynomial.rename_C, hsym]
  apply original_denominator_of_polynomial n hn _ c' hdiv' hhom' hsym'
  obtain ⟨p, rfl⟩ := hdiv
  have hb : massCoefficient n k phi psi g = (t1 * t2)^(n-1) * algebraMap P Coeff p := by
    rw [hc, map_mul, map_pow, doubleWeight_map]
  rw [constantTerm_eq_massCoefficient hcard hn k phi psi hzero hinv _ hb]
  simp only [c', map_mul, map_pow, doubleWeight_map]
  change -((k.factorial : Coeff) * (algebraMap P Coeff p)) / (t1 * t2) =
    (algebraMap P Coeff (MvPolynomial.C r) * ((t1 * t2) ^ (n - 1) * algebraMap P Coeff p)) /
      (t1 * t2) ^ n
  have hr : algebraMap P Coeff (MvPolynomial.C r) = -(k.factorial : Coeff) := by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simp [r]
  have hpow : (t1 * t2) ^ n = (t1 * t2) ^ (n - 1) * (t1 * t2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [hr, hpow]
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ product_nonzero) product_nonzero)).mpr
  rw [mul_comm ((t1 * t2) ^ (n - 1)) (t1 * t2), ← mul_assoc,
    div_mul_cancel₀ _ product_nonzero]
  ring

end Mo375271.NormalizedLog

end FileScopeNormalizedLog

-- LaurentConstantTerm
section FileScopeLaurentConstantTerm

open scoped BigOperators
noncomputable section
namespace Mo375271.LaurentCT

abbrev Exponent (ι : Type*) := ι →₀ ℤ
abbrev LaurentPoly (R ι : Type*) [Semiring R] := AddMonoidAlgebra R (Exponent ι)

variable {R ι κ η : Type*} [Semiring R]

def constantTerm (F : LaurentPoly R ι) : R := F.coeff 0

/-- Every monomial with nonzero coefficient has zero exponent outside S. -/
def SupportedOn (S : Set ι) (F : LaurentPoly R ι) : Prop :=
  ∀ d, F.coeff d ≠ 0 → ∀ j, j ∉ S → d j = 0

lemma SupportedOn.mono {F : LaurentPoly R ι} {S T : Set ι}
    (hF : SupportedOn S F) (h : S ⊆ T) : SupportedOn T F :=
  fun d hd j hj ↦ hF d hd j fun hS ↦ hj (h hS)

lemma supportedOn_zero (S : Set ι) : SupportedOn S (0 : LaurentPoly R ι) := by
  intro d hd
  simp at hd

lemma supportedOn_single {S : Set ι} {d : Exponent ι} (r : R) (h : ∀ j, j ∉ S → d j = 0) :
    SupportedOn S (AddMonoidAlgebra.single d r) := by
  classical
  intro k hk
  have hkd : k = d := by
    by_contra hn
    exact hk (by simp [AddMonoidAlgebra.coeff_single, Ne.symm hn])
  simpa only [hkd] using h

lemma supportedOn_one (S : Set ι) : SupportedOn S (1 : LaurentPoly R ι) := by
  rw [AddMonoidAlgebra.one_def]
  exact supportedOn_single _ (by simp)

lemma SupportedOn.add {S : Set ι} {F G : LaurentPoly R ι} (hF : SupportedOn S F)
    (hG : SupportedOn S G) : SupportedOn S (F+G) := by
  intro d hd j hj
  by_cases hf : F.coeff d = 0
  · apply hG d _ j hj
    intro hg
    exact hd (by simp [AddMonoidAlgebra.coeff_add,hf,hg])
  · exact hF d hf j hj

lemma SupportedOn.mul {S : Set ι} {F G : LaurentPoly R ι} (hF : SupportedOn S F)
    (hG : SupportedOn S G) : SupportedOn S (F*G) := by
  classical
  intro d hd j hj
  by_contra h
  apply hd
  rw [AddMonoidAlgebra.coeff_mul_apply_left,Finsupp.sum]
  apply Finset.sum_eq_zero
  intro k hk
  have hkj : k j = 0 := hF k (Finsupp.mem_support_iff.mp hk) j hj
  have hg : G.coeff (-k + d) = 0 := by
    by_contra hg
    have hneg := hG (-k + d) hg j hj
    exact h (by simpa only [Finsupp.add_apply,Finsupp.neg_apply,hkj,neg_zero,zero_add] using hneg)
  rw [hg,mul_zero]

lemma supportedOn_prod {I A : Type*} [CommSemiring A] (S : Set ι)
    (s : Finset I) (F : I → LaurentPoly A ι) (hs : ∀ i ∈ s, SupportedOn S (F i)) :
    SupportedOn S (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportedOn_one (R := A) S
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hs i (Finset.mem_insert_self ..)).mul (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))

/-- In the coefficient at zero, nonzero exponents cannot cancel across disjoint variable sets. -/
theorem constantTerm_mul_of_disjoint {S T : Set ι} {F G : LaurentPoly R ι}
    (hST : Disjoint S T) (hF : SupportedOn S F) (hG : SupportedOn T G) :
    constantTerm (F*G) = constantTerm F * constantTerm G := by
  classical
  rw [constantTerm,AddMonoidAlgebra.coeff_mul_apply_left,Finsupp.sum]
  simp only [add_zero]
  calc
    (∑ d ∈ F.coeff.support, F.coeff d * G.coeff (-d)) =
        F.coeff 0 * G.coeff (-(0 : Exponent ι)) := by
      apply Finset.sum_eq_single 0
      · intro d hd hd0
        by_cases hg : G.coeff (-d) = 0
        · rw [hg,mul_zero]
        · exfalso
          apply hd0
          ext j
          by_cases hj : j ∈ S
          · have h := hG (-d) hg j (Set.disjoint_left.mp hST hj)
            simpa only [Finsupp.neg_apply,neg_eq_zero,Finsupp.zero_apply] using h
          · exact hF d (Finsupp.mem_support_iff.mp hd) j hj
      · intro h
        rw [Finsupp.notMem_support_iff.mp h,zero_mul]
    _ = _ := by rw [neg_zero]; rfl

/-- Extend exponents by zero along an injective map of variables. -/
def rename (e : ι ↪ κ) : LaurentPoly R ι →+* LaurentPoly R κ :=
  AddMonoidAlgebra.mapDomainRingHom R (Finsupp.mapDomain.addMonoidHom e)

lemma rename_coeff_at (e : ι ↪ κ) (F : LaurentPoly R ι) (d : Exponent ι) :
    ((rename e) F).coeff (Finsupp.mapDomain e d) = F.coeff d := by
  change (Finsupp.mapDomain (Finsupp.mapDomain e) F.coeff) (Finsupp.mapDomain e d) = _
  exact Finsupp.mapDomain_apply (Finsupp.mapDomain_injective e.injective) F.coeff d

@[simp] theorem constantTerm_rename (e : ι ↪ κ) (F : LaurentPoly R ι) :
    constantTerm (rename e F) = constantTerm F := by
  simpa only [constantTerm,Finsupp.mapDomain_zero] using rename_coeff_at e F 0

lemma supportedOn_rename (e : ι ↪ κ) (F : LaurentPoly R ι) :
    SupportedOn (Set.range e) (rename e F) := by
  intro d hd j hj
  have he : d ∈ Set.range (Finsupp.mapDomain e : Exponent ι → Exponent κ) := by
    by_contra h
    exact hd (Finsupp.mapDomain_of_notMem_range F.coeff d h)
  obtain ⟨k,rfl⟩ := he
  exact Finsupp.mapDomain_of_notMem_range k j hj

theorem constantTerm_rename_mul (e : ι ↪ η) (f : κ ↪ η)
    (h : Disjoint (Set.range e) (Set.range f)) (F : LaurentPoly R ι) (G : LaurentPoly R κ) :
    constantTerm (rename e F * rename f G) = constantTerm F * constantTerm G := by
  rw [constantTerm_mul_of_disjoint h (supportedOn_rename e F) (supportedOn_rename f G),
    constantTerm_rename,constantTerm_rename]

theorem constantTerm_split (S : Set ι) (F : LaurentPoly R S) (G : LaurentPoly R (Sᶜ : Set ι)) :
    constantTerm (rename (Function.Embedding.subtype S) F *
      rename (Function.Embedding.subtype (Sᶜ : Set ι)) G) = constantTerm F * constantTerm G := by
  apply constantTerm_rename_mul
  apply Set.disjoint_left.mpr
  rintro j ⟨u,rfl⟩ ⟨v,hv⟩
  apply v.property
  change v.val = u.val at hv
  rw [hv]
  exact u.property

end Mo375271.LaurentCT

end

end FileScopeLaurentConstantTerm

-- ClusterGraphs
section FileScopeClusterGraphs

open scoped BigOperators
open SimpleGraph
namespace ClusterGraphs
noncomputable section
variable {V R : Type*} [CommSemiring R]

noncomputable def edges [Fintype V] (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical exact G.edgeFinset

theorem connected_product_dvd [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (d : R) (w : Sym2 V → R) (hw : ∀ e ∈ edges G, d ∣ w e) :
    d ^ (Fintype.card V - 1) ∣ ∏ e ∈ edges G, w e := by
  classical
  have hb := hG.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at hb
  have hle : Fintype.card V - 1 ≤ (edges G).card := by
    change Fintype.card V - 1 ≤ G.edgeFinset.card
    omega
  refine (pow_dvd_pow d hle).trans ?_
  simpa using (Finset.prod_dvd_prod_of_dvd (s := edges G) (f := fun _ => d) (g := w) hw)

def paste (s : Set V) (A : SimpleGraph s) (B : SimpleGraph ↥(sᶜ : Set V)) : SimpleGraph V := by
  classical exact (A ⊕g B).comap (Equiv.Set.sumCompl s).symm

theorem paste_adj_inside {s : Set V} {A : SimpleGraph s} {B : SimpleGraph ↥(sᶜ : Set V)}
    {x y : V} (hx : x ∈ s) (hy : y ∈ s) :
    (paste s A B).Adj x y ↔ A.Adj ⟨x,hx⟩ ⟨y,hy⟩ := by
  classical
  simp [paste, Equiv.Set.sumCompl_symm_apply_of_mem hx, Equiv.Set.sumCompl_symm_apply_of_mem hy]

theorem paste_adj_outside {s : Set V} {A : SimpleGraph s} {B : SimpleGraph ↥(sᶜ : Set V)}
    {x y : V} (hx : x ∉ s) (hy : y ∉ s) :
    (paste s A B).Adj x y ↔ B.Adj ⟨x,hx⟩ ⟨y,hy⟩ := by
  classical
  simp [paste, Equiv.Set.sumCompl_symm_apply_of_notMem hx, Equiv.Set.sumCompl_symm_apply_of_notMem hy]

theorem paste_no_cross {s : Set V} {A : SimpleGraph s} {B : SimpleGraph ↥(sᶜ : Set V)}
    {x y : V} (hx : x ∈ s) (hy : y ∉ s) : ¬(paste s A B).Adj x y := by
  classical
  simp [paste, Equiv.Set.sumCompl_symm_apply_of_mem hx, Equiv.Set.sumCompl_symm_apply_of_notMem hy]

theorem paste_induce_left (s : Set V) (A : SimpleGraph s) (B : SimpleGraph ↥(sᶜ : Set V)) :
    (paste s A B).induce s = A := by
  ext x y
  exact paste_adj_inside x.property y.property

theorem paste_induce_right (s : Set V) (A : SimpleGraph s) (B : SimpleGraph ↥(sᶜ : Set V)) :
    (paste s A B).induce sᶜ = B := by
  ext x y
  exact paste_adj_outside x.property y.property

theorem reachable_closed {G : SimpleGraph V} {s : Set V}
    (hs : ∀ {u v}, G.Adj u v → (u ∈ s ↔ v ∈ s)) {u v : V}
    (h : G.Reachable u v) : u ∈ s ↔ v ∈ s := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hs h).trans ih

theorem rootBlock_paste {s : Set V} {r : V} (hr : r ∈ s)
    (A : SimpleGraph s) (B : SimpleGraph ↥(sᶜ : Set V)) (hc : A.Connected) :
    ((paste s A B).connectedComponentMk r).supp = s := by
  classical
  ext x
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  constructor
  · intro hx
    apply (reachable_closed (s:=s) (G:=paste s A B) (u:=x) (v:=r) ?_ hx).mpr hr
    intro u v h
    constructor
    · intro hu
      by_contra hv
      exact paste_no_cross hu hv h
    · intro hv
      by_contra hu
      exact paste_no_cross hv hu h.symm
  · intro hx
    let f : A →g paste s A B := ⟨Subtype.val, fun {u v} h => (paste_adj_inside u.2 v.2).mpr h⟩
    exact (hc.preconnected ⟨x,hx⟩ ⟨r,hr⟩).map f

theorem paste_of_component (G : SimpleGraph V) (C : G.ConnectedComponent) :
    paste C.supp (G.induce C.supp) (G.induce C.suppᶜ) = G := by
  classical
  ext x y
  by_cases hx : x ∈ C.supp <;> by_cases hy : y ∈ C.supp
  · exact paste_adj_inside hx hy
  · exact iff_of_false (paste_no_cross hx hy) (fun h => hy ((C.mem_supp_congr_adj h).mp hx))
  · exact iff_of_false (fun h => paste_no_cross hy hx h.symm) (fun h => hx ((C.mem_supp_congr_adj h).mpr hy))
  · exact paste_adj_outside hx hy

end
end ClusterGraphs

end FileScopeClusterGraphs

-- ClusterComponents
section FileScopeClusterComponents

open scoped BigOperators
open SimpleGraph
namespace ClusterGraphs
noncomputable section
variable {V R : Type*} [CommSemiring R]

abbrev Split (r : V) := Σ s : {s : Set V // r ∈ s},
  {A : SimpleGraph s.1 // A.Connected} × SimpleGraph ↥(s.1ᶜ : Set V)

def glue (r : V) (p : Split r) : SimpleGraph V :=
  paste p.1.1 p.2.1.1 p.2.2

def componentEquiv (r : V) : Split r ≃ SimpleGraph V := by
  apply Equiv.ofBijective (glue r)
  constructor
  · rintro ⟨⟨s,hr⟩, ⟨A,hA⟩, B⟩ ⟨⟨t,ht⟩, ⟨C,hC⟩, D⟩ he
    change paste s A B = paste t C D at he
    have hs : s = t := (rootBlock_paste hr A B hA).symm.trans <|
      (congrArg (fun G : SimpleGraph V => (G.connectedComponentMk r).supp) he).trans <|
        rootBlock_paste ht C D hC
    subst t
    have hac : A = C := (paste_induce_left s A B).symm.trans <|
      (congrArg (fun G : SimpleGraph V => G.induce s) he).trans <| paste_induce_left s C D
    have hbd : B = D := (paste_induce_right s A B).symm.trans <|
      (congrArg (fun G : SimpleGraph V => G.induce sᶜ) he).trans <| paste_induce_right s C D
    subst C
    subst D
    rfl
  · intro G
    let C := G.connectedComponentMk r
    exact ⟨⟨⟨C.supp, ConnectedComponent.connectedComponentMk_mem⟩,
      ⟨C.toSimpleGraph, C.connected_toSimpleGraph⟩, G.induce C.suppᶜ⟩,
      paste_of_component G C⟩

theorem edges_from_subset [Fintype V] (t : Finset (Sym2 V))
    (h : t ⊆ edges (⊤ : SimpleGraph V)) :
    edges (fromEdgeSet (t : Set (Sym2 V))) = t := by
  classical
  ext e
  simp only [edges, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
    Finset.mem_coe]
  refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
  have ht := h he
  simpa [edges, SimpleGraph.edgeSet_top] using ht

theorem graphExpansion [Fintype V] [DecidableEq V] (w : Sym2 V → R) :
    ∏ e ∈ edges (⊤ : SimpleGraph V), (1 + w e) =
      ∑ G : SimpleGraph V, ∏ e ∈ edges G, w e := by
  classical
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_bij (fun G _ => edges G)
  · intro G _
    apply Finset.mem_powerset.mpr
    intro e he
    simp only [edges, SimpleGraph.mem_edgeFinset] at he ⊢
    exact (SimpleGraph.edgeSet_mono (G₁ := G) le_top) he
  · intro G _ H _ h
    exact SimpleGraph.edgeFinset_inj.mp h
  · intro t ht
    exact ⟨fromEdgeSet (t : Set (Sym2 V)), Finset.mem_univ _, edges_from_subset t (Finset.mem_powerset.mp ht)⟩
  · intro G _
    rfl

def allSum [Fintype V] (w : SimpleGraph V → R) : R := by
  classical exact ∑ G, w G

def connectedSum [Fintype V] (w : SimpleGraph V → R) : R := by
  classical exact ∑ G : {G : SimpleGraph V // G.Connected}, w G.1

def rootSum [Fintype V] (r : V) (f : {s : Set V // r ∈ s} → R) : R := by
  classical exact ∑ s, f s

open Classical in
theorem sum_by_component [Fintype V] (r : V) (w : SimpleGraph V → R)
    (a : (s : {s : Set V // r ∈ s}) → SimpleGraph s.1 → R)
    (b : (s : {s : Set V // r ∈ s}) → SimpleGraph ↥(s.1ᶜ : Set V) → R)
    (hf : ∀ (s : {s : Set V // r ∈ s}) (A : SimpleGraph s.1) (_hA : A.Connected) (B : SimpleGraph ↥(s.1ᶜ : Set V)), w (paste s.1 A B) = a s A * b s B) :
    allSum w = rootSum r (fun s => connectedSum (a s) * allSum (b s)) := by
  classical
  unfold allSum connectedSum rootSum
  rw [← (componentEquiv r).sum_comp w, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hw (A : {A : SimpleGraph s.1 // A.Connected}) (B : SimpleGraph ↥(s.1ᶜ : Set V)) :
      w ((componentEquiv r) ⟨s,(A,B)⟩) = a s A.1 * b s B := hf s A.1 A.2 B
  simp only [hw]
  apply Finset.sum_congr (by ext; simp)
  intro A _
  apply Finset.sum_congr (by ext; simp)
  intro B _
  rfl

theorem connectedSum_dvd [Fintype V] (w : SimpleGraph V → R) (d : R)
    (h : ∀ (G : SimpleGraph V), G.Connected → d ∣ w G) : d ∣ connectedSum w := by
  classical
  exact Finset.dvd_sum fun g _ => h g.1 g.2

end
end ClusterGraphs

end FileScopeClusterComponents

-- ClusterCount
section FileScopeClusterCount

open scoped BigOperators
open SimpleGraph
namespace ClusterGraphs
noncomputable section
variable {R : Type*} [CommSemiring R]

theorem subset_card_sum {V : Type*} (t : Finset V) (f : ℕ → R) :
    ∑ z ∈ t.powerset, f z.card =
      ∑ k ∈ Finset.range (t.card+1), (t.card.choose k : R) * f k := by
  classical
  have hmap : ∀ z ∈ t.powerset, z.card ∈ Finset.range (t.card+1) := fun z hz =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hz)))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : t.powerset.filter (fun z => z.card = k) = t.powersetCard k := by
    ext x
    simp
  rw [he]
  have hk : ∀ z ∈ t.powersetCard k, f z.card = f k := fun z hz =>
    congrArg f (Finset.mem_powersetCard.mp hz).2
  rw [Finset.sum_congr rfl hk]
  simp [nsmul_eq_mul]

open Classical in
theorem rooted_card_sum (n : ℕ) (f : ℕ → ℕ → R) :
    (∑ s : {s : Set (Fin (n+1)) // (0 : Fin (n+1)) ∈ s},
        f (Nat.card s.1) (Nat.card ↥(s.1ᶜ : Set (Fin (n+1))))) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : R) * f (k+1) (n-k) := by
  classical
  let t := (Finset.univ : Finset (Fin (n+1))).erase 0
  have hc : t.card = n := by simp [t]
  have hc' : Fintype.card (Fin (n + 1)) = n + 1 := Fintype.card_fin _
  calc
    _ = ∑ z ∈ t.powerset, f (z.card+1) (t.card-z.card) := by
      symm
      let toS (z : Finset (Fin (n+1))) : {s : Set (Fin (n+1)) // (0 : Fin (n+1)) ∈ s} :=
        ⟨↑(insert 0 z : Finset (Fin (n+1))), by simp⟩
      have hz0 {z : Finset (Fin (n+1))} (hz : z ∈ t.powerset) : (0 : Fin (n+1)) ∉ z := by
        intro h
        exact Finset.notMem_erase 0 _ ((Finset.mem_powerset.mp hz) h)
      apply Finset.sum_bij (fun z _ => toS z)
      · simp
      · intro a ha b hb h
        have he : insert (0 : Fin (n+1)) a = insert 0 b := Finset.coe_injective (congrArg Subtype.val h)
        have hf := congrArg (fun z : Finset (Fin (n+1)) => z.erase 0) he
        simpa [Finset.erase_insert, hz0 ha, hz0 hb] using hf
      · intro s _
        refine ⟨s.1.toFinset.erase 0, ?_, ?_⟩
        · apply Finset.mem_powerset.mpr
          exact Finset.erase_subset_erase _ (Finset.subset_univ _)
        · apply Subtype.ext
          change ↑(insert 0 (s.1.toFinset.erase 0)) = s.1
          rw [Finset.insert_erase (by simpa using s.2)]
          simp
      · intro z hz
        have he : Nat.card (toS z).1 = z.card + 1 := by
          simp [toS, Nat.card_eq_fintype_card, hz0 hz]
        have hco : Nat.card ↥((toS z).1ᶜ : Set (Fin (n+1))) = t.card-z.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_compl_set]
          have he' : Fintype.card (toS z).1 = z.card + 1 := by simpa only [Nat.card_eq_fintype_card] using he
          rw [he', hc', hc]
          omega
        rw [hco, he]
    _ = _ := by simpa only [hc] using subset_card_sum t (fun k => f (k+1) (t.card-k))

end
end ClusterGraphs

end FileScopeClusterCount

-- ClusterRecurrence
section FileScopeClusterRecurrence

open scoped BigOperators
open SimpleGraph
namespace ClusterGraphs
noncomputable section
variable {V U R : Type*} [CommSemiring R]

def relabel (e : V ≃ U) : SimpleGraph U ≃ SimpleGraph V where
  toFun G := G.comap e
  invFun G := G.comap e.symm
  left_inv G := by ext x y; simp
  right_inv G := by ext x y; simp

def relabelConnected (e : V ≃ U) :
    {G : SimpleGraph U // G.Connected} ≃ {G : SimpleGraph V // G.Connected} where
  toFun G := ⟨(relabel e) G, (SimpleGraph.Iso.comap e G.1).connected_iff.mpr G.2⟩
  invFun G := ⟨(relabel e).symm G, (SimpleGraph.Iso.comap e.symm G.1).connected_iff.mpr G.2⟩
  left_inv G := Subtype.ext ((relabel e).left_inv G)
  right_inv G := Subtype.ext ((relabel e).right_inv G)

abbrev Weight (R : Type*) := (n : ℕ) → SimpleGraph (Fin n) → R

def increasingLabels (V : Type*) [Fintype V] [LinearOrder V] : Fin (Nat.card V) ≃o V :=
  Fintype.orderIsoFinOfCardEq V Nat.card_eq_fintype_card.symm

def indexed [Fintype V] [LinearOrder V] (w : Weight R) (G : SimpleGraph V) : R :=
  w (Nat.card V) (G.comap (increasingLabels V))

private abbrev graphsFintype (V : Type*) [Fintype V] : Fintype (SimpleGraph V) := by
  classical exact inferInstance

private abbrev connectedGraphsFintype (V : Type*) [Fintype V] : Fintype {G : SimpleGraph V // G.Connected} := by
  classical exact inferInstance

theorem allSum_indexed [Fintype V] [LinearOrder V] (w : Weight R) :
    allSum (V:=V) (indexed w) = allSum (w (Nat.card V)) := by
  classical
  let : Fintype (SimpleGraph V) := graphsFintype V
  let : Fintype (SimpleGraph (Fin (Nat.card V))) := graphsFintype _
  exact (relabel (increasingLabels V).toEquiv).sum_comp (w (Nat.card V))

theorem connectedSum_indexed [Fintype V] [LinearOrder V] (w : Weight R) :
    connectedSum (V:=V) (indexed w) = connectedSum (w (Nat.card V)) := by
  classical
  let : Fintype {G : SimpleGraph V // G.Connected} := connectedGraphsFintype V
  let : Fintype {G : SimpleGraph (Fin (Nat.card V)) // G.Connected} := connectedGraphsFintype _
  exact (relabelConnected (increasingLabels V).toEquiv).sum_comp (fun G => w _ G.1)

open Classical in
theorem recurrence (w : Weight R)
    (hf : ∀ (n : ℕ) (s : {s : Set (Fin (n+1)) // (0 : Fin (n+1)) ∈ s})
      (A : SimpleGraph s.1), A.Connected → ∀ B : SimpleGraph ↥(s.1ᶜ : Set (Fin (n+1))),
      w (n+1) (paste s.1 A B) = indexed w A * indexed w B)
    (n : ℕ) :
    allSum (w (n+1)) = ∑ k ∈ Finset.range (n+1),
      (n.choose k : R) * (connectedSum (w (k+1)) * allSum (w (n-k))) := by
  classical
  rw [sum_by_component (r := (0 : Fin (n+1))) (a := fun _ => indexed w)
    (b := fun _ => indexed w) (hf := hf n)]
  unfold rootSum
  simp only [connectedSum_indexed, allSum_indexed]
  exact rooted_card_sum n (fun k j => connectedSum (w k) * allSum (w j))

end
end ClusterGraphs

end FileScopeClusterRecurrence

-- ClusterEGF
section FileScopeClusterEGF

open scoped PowerSeries
open PowerSeries
namespace ClusterGraphs
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]

def normalization (n : ℕ) : R := algebraMap ℚ R (1 / (n.factorial : ℚ))
def egf (a : ℕ → R) : PowerSeries R := PowerSeries.mk fun n => a n * normalization n

@[simp] theorem coeff_egf (a : ℕ → R) (n : ℕ) : coeff n (egf a) = a n * normalization n :=
  coeff_mk _ _

@[simp] theorem constantCoeff_egf (a : ℕ → R) : constantCoeff (egf a) = a 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf]
  simp [normalization]

theorem normalization_succ (n : ℕ) :
    (normalization (R:=R) (n+1)) * (n + 1) = normalization n := by
  have hn : (n + 1 : R) = algebraMap ℚ R (n + 1) := by simp
  rw [hn, normalization, normalization, ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem normalization_choose (n k : ℕ) (h : k ≤ n) :
    (n.choose k : R) * normalization (R:=R) n = normalization k * normalization (n-k) := by
  have hn : (n.choose k : R) = algebraMap ℚ R (n.choose k : ℚ) := by simp
  rw [hn, normalization, normalization, normalization, ← map_mul, ← map_mul]
  congr 1
  have hq : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n-k).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  field_simp
  nlinarith

theorem derivative_egf (a : ℕ → R) :
    derivative R (egf a) = egf (fun k => a (k+1)) := by
  ext n
  rw [coeff_derivative, coeff_egf, coeff_egf, mul_assoc, normalization_succ]

theorem egf_binomial (a b : ℕ → R) :
    egf (fun n => ∑ k ∈ Finset.range (n+1), (n.choose k : R) * (a k * b (n-k))) =
      egf a * egf b := by
  ext n
  rw [coeff_egf, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (egf a) * coeff j (egf b)) n, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coeff_egf, coeff_egf]
  have h := normalization_choose (R:=R) n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  calc
    _ = (a k * b (n-k)) * ((n.choose k : R) * normalization n) := by ring
    _ = _ := by rw [h]; ring

theorem derivLog_mul_one_add :
    derivative R (PowerSeries.log R) * (1 + X) = 1 := by
  rw [mul_add, mul_one, deriv_log]
  ext n
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_mul_X, pow_succ]

theorem logOf_egf_of_recurrence [IsAddTorsionFree R] (a c : ℕ → R)
    (ha : a 0 = 1) (hc : c 0 = 0)
    (h : ∀ n, a (n+1) = ∑ k ∈ Finset.range (n+1),
      (n.choose k : R) * (c (k+1) * a (n-k))) :
    PowerSeries.logOf (egf a) = egf c := by
  have hrec : derivative R (egf a) = derivative R (egf c) * egf a := by
    rw [derivative_egf, derivative_egf, ← egf_binomial]
    exact congrArg egf (funext h)
  have ha0 : constantCoeff (egf a) = 1 := by simpa
  have hs : HasSubst (egf a - 1) := HasSubst.of_constantCoeff_zero' (by simp [ha])
  have hinv : (derivative R (PowerSeries.log R)).subst (egf a - 1) * egf a = 1 := by
    have hx := congrArg (subst (egf a - 1)) (derivLog_mul_one_add (R:=R))
    have hu : subst (egf a - 1) (1 : PowerSeries R) = 1 := by
      rw [← coe_substAlgHom hs, map_one]
    simpa [subst_mul hs, subst_add hs, hu, subst_X hs, add_comm] using hx
  apply derivative.ext
  · rw [logOf_eq, derivative_subst hs, map_sub, PowerSeries.derivative_one, sub_zero, hrec]
    calc
      _ = derivative R (egf c) *
          ((derivative R (PowerSeries.log R)).subst (egf a - 1) * egf a) := by ring
      _ = _ := by rw [hinv, mul_one]
  · rw [constantCoeff_logOf ha0, constantCoeff_egf, hc]

end
end ClusterGraphs

end FileScopeClusterEGF

-- ClusterExponential
section FileScopeClusterExponential

open scoped BigOperators PowerSeries
open SimpleGraph
namespace ClusterGraphs
noncomputable section
variable {V R : Type*}

def orderedWeight [LinearOrder V] (w : V → V → R) : Sym2 V → R :=
  Sym2.lift ⟨fun x y => w (min x y) (max x y), fun x y => by
    change w (min x y) (max x y) = w (min y x) (max y x)
    rw [min_comm x y, max_comm x y]⟩

section
variable [CommSemiring R]

open Classical in
theorem prod_ordered_edges [Fintype V] [LinearOrder V] (G : SimpleGraph V) (w : V → V → R) :
    ∏ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2),
      w p.1 p.2 = ∏ e ∈ edges G, orderedWeight w e := by
  classical
  apply Finset.prod_bij (fun p _ => s(p.1,p.2))
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2.2
    simpa [edges] using h
  · intro p hp q hq he
    have hlp := (Finset.mem_filter.mp hp).2.1
    have hlq := (Finset.mem_filter.mp hq).2.1
    rcases Sym2.mk_eq_mk_iff.mp he with h|h
    · exact h
    · subst p
      exact (not_lt_of_ge hlq.le hlp).elim
  · rintro ⟨a,b⟩ he
    have ha : G.Adj a b := by simpa [edges] using he
    rcases lt_or_gt_of_ne ha.ne with hl|hl
    · exact ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl,ha⟩,rfl⟩
    · exact ⟨(b,a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl,ha.symm⟩,Sym2.eq_swap⟩
  · intro p hp
    have hl := (Finset.mem_filter.mp hp).2.1.le
    simp [orderedWeight, min_eq_left hl, max_eq_right hl]

theorem ordered_expansion [Fintype V] [LinearOrder V] (w : V → V → R) :
    ∏ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => p.1 < p.2), (1 + w p.1 p.2) =
      allSum (fun G : SimpleGraph V => ∏ e ∈ edges G, orderedWeight w e) := by
  classical
  have hh := prod_ordered_edges (⊤ : SimpleGraph V) (fun x y => 1 + w x y)
  have ha (e : Sym2 V) : orderedWeight (fun x y => 1 + w x y) e = 1 + orderedWeight w e := by
    induction e using Sym2.inductionOn
    rfl
  have ht : ∏ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => p.1 < p.2), (1 + w p.1 p.2) =
      ∏ e ∈ edges (⊤ : SimpleGraph V), (1 + orderedWeight w e) := by
    refine Eq.trans ?_ (hh.trans (Finset.prod_congr rfl (fun e _ => ha e)))
    apply Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, top_adj]
    exact ⟨fun h => ⟨h, h.ne⟩, And.left⟩
  rw [ht, graphExpansion]
  unfold allSum
  apply Finset.sum_congr (by ext; simp)
  intro G _
  rfl

theorem connectedSum_zero (w : Weight R) : connectedSum (w 0) = 0 := by
  classical
  let : IsEmpty {G : SimpleGraph (Fin 0) // G.Connected} :=
    ⟨fun G => isEmptyElim G.2.nonempty.some⟩
  simp [connectedSum]

theorem allSum_zero (w : Weight R) : allSum (w 0) = w 0 ⊥ := by
  classical
  unfold allSum
  exact Fintype.sum_unique _

end

open Classical in
theorem graphLog [CommRing R] [Algebra ℚ R] [IsAddTorsionFree R] (w : Weight R)
    (h0 : w 0 ⊥ = 1)
    (hf : ∀ (n : ℕ) (s : {s : Set (Fin (n+1)) // (0 : Fin (n+1)) ∈ s})
      (A : SimpleGraph s.1), A.Connected → ∀ B : SimpleGraph ↥(s.1ᶜ : Set (Fin (n+1))),
      w (n+1) (paste s.1 A B) = indexed w A * indexed w B) :
    PowerSeries.logOf (egf (fun n => allSum (w n))) = egf (fun n => connectedSum (w n)) :=
  logOf_egf_of_recurrence _ _ ((allSum_zero w).trans h0) (connectedSum_zero w) (recurrence w hf)
end
end ClusterGraphs

end FileScopeClusterExponential

-- ClusterDivisibility
section FileScopeClusterDivisibility

open scoped BigOperators PowerSeries
open SimpleGraph
namespace ClusterGraphs
noncomputable section
variable {V I R S : Type*}
variable [CommSemiring R] [CommSemiring S] [Algebra R S]

theorem linear_weight_dvd {u : R} {z : S} (h : algebraMap R S u ∣ z)
    (F : S →ₗ[R] R) : u ∣ F z := by
  obtain ⟨y, rfl⟩ := h
  use F y
  rw [← Algebra.smul_def, F.map_smul, smul_eq_mul]

theorem connected_decorated_dvd [Fintype V] [Fintype I]
    (d : R) (unitWeight : I → S) (pairWeight : I → Sym2 V → S) (extract : I → S →ₗ[R] R)
    (hp : ∀ i, ∀ e ∈ edges (⊤ : SimpleGraph V), algebraMap R S d ∣ pairWeight i e) :
    d ^ (Fintype.card V - 1) ∣ connectedSum (fun G : SimpleGraph V =>
      ∑ i, extract i (unitWeight i * ∏ e ∈ edges G, pairWeight i e)) := by
  classical
  apply connectedSum_dvd
  intro G hG
  apply Finset.dvd_sum
  intro i _
  apply linear_weight_dvd
  rw [map_pow]
  apply dvd_mul_of_dvd_right
  apply connected_product_dvd G hG
  intro e he
  apply hp
  simp only [edges, SimpleGraph.mem_edgeFinset] at he ⊢
  exact (SimpleGraph.edgeSet_mono (G₁:=G) le_top) he

section
variable {A : Type*} [CommRing A] [Algebra ℚ A] [IsAddTorsionFree A]

open Classical in
theorem coeff_graphLog_dvd (w : Weight A) (d : A)
    (h0 : w 0 ⊥ = 1)
    (hf : ∀ (n : ℕ) (s : {s : Set (Fin (n+1)) // (0 : Fin (n+1)) ∈ s})
      (G : SimpleGraph s.1), G.Connected → ∀ H : SimpleGraph ↥(s.1ᶜ : Set (Fin (n+1))),
      w (n+1) (paste s.1 G H) = indexed w G * indexed w H)
    (hd : ∀ n (G : SimpleGraph (Fin n)), G.Connected → d ^ (n-1) ∣ w n G)
    (n : ℕ) :
    d ^ (n-1) ∣ PowerSeries.coeff n (PowerSeries.logOf (egf (fun j => allSum (w j)))) := by
  rw [graphLog w h0 hf, coeff_egf]
  exact dvd_mul_of_dvd_left (connectedSum_dvd (w n) _ (hd n)) _

end
end
end ClusterGraphs

end FileScopeClusterDivisibility

-- LaurentGraphWeight
section FileScopeLaurentGraphWeight

open scoped BigOperators
open Mo375271.LaurentCT
open Classical

noncomputable section
namespace Mo375271.LaurentGraph

variable {R U V W : Type*} [CommSemiring R]

/-- Substitute each Laurent variable by the variable bearing its new label. -/
def place (f : U → V) : LaurentPoly R U →+* LaurentPoly R V :=
  AddMonoidAlgebra.mapDomainRingHom R (Finsupp.mapDomain.addMonoidHom f)

lemma place_comp (f : U → V) (g : V → W) (P : LaurentPoly R U) :
    place g (place f P) = place (g ∘ f) P := by
  apply AddMonoidAlgebra.coeff_injective
  change Finsupp.mapDomain (Finsupp.mapDomain g) (Finsupp.mapDomain (Finsupp.mapDomain f) P.coeff) =
    Finsupp.mapDomain (Finsupp.mapDomain (g ∘ f)) P.coeff
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext d
  exact Finsupp.mapDomain_comp.symm

def vertexFactor (H : LaurentPoly R (Fin 1)) (i : V) : LaurentPoly R V :=
  place (fun _ ↦ i) H

def lower [LinearOrder V] : Sym2 V → V := Sym2.lift ⟨min,fun _ _ ↦ min_comm ..⟩
def upper [LinearOrder V] : Sym2 V → V := Sym2.lift ⟨max,fun _ _ ↦ max_comm ..⟩

def edgeFactor [LinearOrder V] (E : LaurentPoly R (Fin 2)) (q : Sym2 V) : LaurentPoly R V :=
  place (fun j ↦ if j = 0 then lower q else upper q) E

@[simp] lemma rename_vertexFactor (e : U ↪ V) (H : LaurentPoly R (Fin 1)) (i : U) :
    rename e (vertexFactor H i) = vertexFactor H (e i) := by
  change place e (place (fun _ ↦ i) H) = _
  rw [place_comp]
  rfl

@[simp] lemma lower_map [LinearOrder U] [LinearOrder V] (e : U ↪o V) (q : Sym2 U) :
    lower (e.toEmbedding.sym2Map q) = e (lower q) := by
  induction q using Sym2.inductionOn with
  | _ i j => exact e.monotone.map_min.symm

@[simp] lemma upper_map [LinearOrder U] [LinearOrder V] (e : U ↪o V) (q : Sym2 U) :
    upper (e.toEmbedding.sym2Map q) = e (upper q) := by
  induction q using Sym2.inductionOn with
  | _ i j => exact e.monotone.map_max.symm

@[simp] lemma rename_edgeFactor [LinearOrder U] [LinearOrder V] (e : U ↪o V)
    (E : LaurentPoly R (Fin 2)) (q : Sym2 U) :
    rename e.toEmbedding (edgeFactor E q) = edgeFactor E (e.toEmbedding.sym2Map q) := by
  change place e (place (fun j ↦ if j = 0 then lower q else upper q) E) = _
  rw [place_comp,edgeFactor,lower_map,upper_map]
  congr 2
  funext j
  by_cases h : j = 0 <;> simp [h]

def vertexProduct [Fintype V] (H : LaurentPoly R (Fin 1)) : LaurentPoly R V :=
  ∏ i : V, vertexFactor H i

def edgeProduct [Fintype V] [LinearOrder V] (E : LaurentPoly R (Fin 2)) (G : SimpleGraph V) :
    LaurentPoly R V := ∏ q ∈ ClusterGraphs.edges G, edgeFactor E q

def integrand [Fintype V] [LinearOrder V] (H : LaurentPoly R (Fin 1))
    (E : LaurentPoly R (Fin 2)) (G : SimpleGraph V) : LaurentPoly R V :=
  vertexProduct H * edgeProduct E G

lemma edges_map [Fintype U] [Fintype V] (e : U ↪ V) (G : SimpleGraph U) :
    ClusterGraphs.edges (G.map e) = (ClusterGraphs.edges G).map e.sym2Map := by
  classical
  ext q
  simp only [ClusterGraphs.edges,SimpleGraph.mem_edgeFinset,SimpleGraph.edgeSet_map,
    Set.mem_image,Finset.mem_map]

lemma edgeProduct_map [Fintype U] [Fintype V] [LinearOrder U] [LinearOrder V] (e : U ↪o V)
    (E : LaurentPoly R (Fin 2)) (G : SimpleGraph U) :
    edgeProduct E (G.map e.toEmbedding) = rename e.toEmbedding (edgeProduct E G) := by
  rw [edgeProduct,edgeProduct,map_prod,edges_map e.toEmbedding,Finset.prod_map]
  exact Finset.prod_congr rfl fun _ _ ↦ (rename_edgeFactor ..).symm

lemma mapped_comap [LinearOrder U] [LinearOrder V] (e : U ≃o V) (G : SimpleGraph V) :
    (G.comap e).map e.toOrderEmbedding.toEmbedding = G := by
  ext i j
  rw [SimpleGraph.map_adj e.toOrderEmbedding.toEmbedding]
  constructor
  · rintro ⟨x,y,h,rfl,rfl⟩
    exact h
  · intro h
    exact ⟨e.symm i,e.symm j,by simpa using h,e.apply_symm_apply _,e.apply_symm_apply _⟩

lemma rename_integrand [Fintype U] [Fintype V] [LinearOrder U] [LinearOrder V] (e : U ≃o V)
    (H : LaurentPoly R (Fin 1)) (E : LaurentPoly R (Fin 2)) (G : SimpleGraph V) :
    rename e.toEquiv.toEmbedding (integrand H E (G.comap e)) = integrand H E G := by
  simp only [integrand,map_mul]
  congr 1
  · simp only [vertexProduct,map_prod,rename_vertexFactor]
    exact e.toEquiv.prod_comp (vertexFactor H)
  · calc
      _ = edgeProduct E ((G.comap e).map e.toOrderEmbedding.toEmbedding) :=
        (edgeProduct_map e.toOrderEmbedding E (G.comap e)).symm
      _ = _ := congrArg (edgeProduct E) (mapped_comap e G)

lemma subtype_map_adj (S : Set V) (G : SimpleGraph S) (x y : V) :
    (G.map (Function.Embedding.subtype (fun x ↦ x ∈ S))).Adj x y ↔
      ∃ hx : x ∈ S, ∃ hy : y ∈ S, G.Adj ⟨x,hx⟩ ⟨y,hy⟩ := by
  rw [SimpleGraph.map_adj (Function.Embedding.subtype (fun x ↦ x ∈ S))]
  constructor
  · rintro ⟨u,v,h,rfl,rfl⟩
    exact ⟨u.property,v.property,h⟩
  · rintro ⟨hx,hy,h⟩
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,h,rfl,rfl⟩

lemma paste_as_sup (S : Set V) (A : SimpleGraph S) (B : SimpleGraph (Sᶜ : Set V)) :
    ClusterGraphs.paste S A B =
      A.map (Function.Embedding.subtype (fun x ↦ x ∈ S)) ⊔ B.map (Function.Embedding.subtype (fun x ↦ x ∈ (Sᶜ : Set V))) := by
  classical
  ext x y
  rw [SimpleGraph.sup_adj,subtype_map_adj,subtype_map_adj]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simpa [hx,hy] using ClusterGraphs.paste_adj_inside (A:=A) (B:=B) hx hy
  · simp [hx,hy,ClusterGraphs.paste_no_cross (A:=A) (B:=B) hx hy]
  · have h : ¬ (ClusterGraphs.paste S A B).Adj x y :=
      fun ha ↦ ClusterGraphs.paste_no_cross hy hx ha.symm
    simp [hx,hy,h]
  · simpa [hx,hy] using ClusterGraphs.paste_adj_outside (A:=A) (B:=B) hx hy

lemma edges_subtype_disjoint [Fintype V] (S : Set V)
    (A : SimpleGraph S) (B : SimpleGraph (Sᶜ : Set V)) :
    Disjoint (ClusterGraphs.edges (A.map (Function.Embedding.subtype (fun x ↦ x ∈ S))))
      (ClusterGraphs.edges (B.map (Function.Embedding.subtype (fun x ↦ x ∈ (Sᶜ : Set V))))) := by
  classical
  apply Finset.disjoint_left.mpr
  intro q
  induction q using Sym2.inductionOn with
  | _ x y =>
    simp only [ClusterGraphs.edges,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,subtype_map_adj]
    rintro ⟨hx,hy,ha⟩ ⟨hn,hm,hb⟩
    exact hn hx

lemma vertexProduct_split [Fintype V] (S : Set V)
    (H : LaurentPoly R (Fin 1)) :
    vertexProduct H =
      rename (Function.Embedding.subtype (fun x ↦ x ∈ S)) (vertexProduct H) *
      rename (Function.Embedding.subtype (fun x ↦ x ∈ (Sᶜ : Set V))) (vertexProduct H) := by
  classical
  simp only [vertexProduct,map_prod,rename_vertexFactor]
  exact (Fintype.prod_subtype_mul_prod_subtype (fun x ↦ x ∈ S) (vertexFactor H)).symm

lemma edges_sup [Fintype V] [DecidableEq V] (G H : SimpleGraph V) :
    ClusterGraphs.edges (G ⊔ H) = ClusterGraphs.edges G ∪ ClusterGraphs.edges H := by
  classical
  ext q
  simp only [ClusterGraphs.edges,SimpleGraph.mem_edgeFinset,SimpleGraph.edgeSet_sup,
    Set.mem_union,Finset.mem_union]

lemma edgeProduct_paste [Fintype V] [LinearOrder V] (S : Set V)
    (E : LaurentPoly R (Fin 2))
    (A : SimpleGraph S) (B : SimpleGraph (Sᶜ : Set V)) :
    edgeProduct E (ClusterGraphs.paste S A B) =
      rename (Function.Embedding.subtype (fun x ↦ x ∈ S)) (edgeProduct E A) *
      rename (Function.Embedding.subtype (fun x ↦ x ∈ (Sᶜ : Set V))) (edgeProduct E B) := by
  classical
  rw [paste_as_sup]
  calc
    _ = edgeProduct E (A.map (Function.Embedding.subtype (fun x ↦ x ∈ S))) *
        edgeProduct E (B.map (Function.Embedding.subtype (fun x ↦ x ∈ (Sᶜ : Set V)))) := by
      simp only [edgeProduct,edges_sup]
      exact Finset.prod_union (edges_subtype_disjoint S A B)
    _ = _ := by
      congr 1
      · exact edgeProduct_map (OrderEmbedding.subtype (fun x ↦ x ∈ S)) E A
      · exact edgeProduct_map (OrderEmbedding.subtype (fun x ↦ x ∈ (Sᶜ : Set V))) E B

theorem constantTerm_paste [Fintype V] [LinearOrder V] (S : Set V)
    (H : LaurentPoly R (Fin 1)) (E : LaurentPoly R (Fin 2))
    (A : SimpleGraph S) (B : SimpleGraph (Sᶜ : Set V)) :
    constantTerm (integrand H E (ClusterGraphs.paste S A B)) =
      constantTerm (integrand H E A) * constantTerm (integrand H E B) := by
  rw [integrand,vertexProduct_split S,edgeProduct_paste]
  rw [mul_mul_mul_comm]
  change constantTerm (rename (Function.Embedding.subtype (fun x ↦ x ∈ S)) (vertexProduct H) *
    rename (Function.Embedding.subtype (fun x ↦ x ∈ S)) (edgeProduct E A) *
    (rename (Function.Embedding.subtype (fun x ↦ x ∈ (Sᶜ : Set V))) (vertexProduct H) *
    rename (Function.Embedding.subtype (fun x ↦ x ∈ (Sᶜ : Set V))) (edgeProduct E B))) = _
  rw [← map_mul,← map_mul]
  exact constantTerm_split S _ _

def graphWeight (H : LaurentPoly R (Fin 1)) (E : LaurentPoly R (Fin 2)) : ClusterGraphs.Weight R :=
  fun _ G ↦ constantTerm (integrand H E G)

lemma indexed_graphWeight [Fintype V] [LinearOrder V] (H : LaurentPoly R (Fin 1))
    (E : LaurentPoly R (Fin 2)) (G : SimpleGraph V) :
    ClusterGraphs.indexed (graphWeight H E) G = constantTerm (integrand H E G) := by
  let e := ClusterGraphs.increasingLabels V
  change constantTerm (integrand H E (G.comap e)) = _
  rw [← constantTerm_rename e.toEquiv.toEmbedding,rename_integrand]

theorem graphWeight_paste (H : LaurentPoly R (Fin 1)) (E : LaurentPoly R (Fin 2)) (n : ℕ)
    (s : {s : Set (Fin (n+1)) // (0 : Fin (n+1)) ∈ s}) (A : SimpleGraph s.1) (_ : A.Connected)
    (B : SimpleGraph (s.1ᶜ : Set (Fin (n+1)))) :
    graphWeight H E (n+1) (ClusterGraphs.paste s.1 A B) =
      ClusterGraphs.indexed (graphWeight H E) A * ClusterGraphs.indexed (graphWeight H E) B := by
  classical
  rw [indexed_graphWeight,indexed_graphWeight]
  exact constantTerm_paste _ _ _ _ _

@[simp] theorem graphWeight_zero (H : LaurentPoly R (Fin 1)) (E : LaurentPoly R (Fin 2)) :
    graphWeight H E 0 ⊥ = 1 := by
  classical
  have he : ClusterGraphs.edges (⊥ : SimpleGraph (Fin 0)) = ∅ := by
    ext q
    induction q using Sym2.inductionOn with
    | _ i j => exact Fin.elim0 i
  simp [graphWeight,integrand,vertexProduct,edgeProduct,he,
    constantTerm,AddMonoidAlgebra.one_def]

def constantTermLinear : LaurentPoly R V →ₗ[R] R where
  toFun := constantTerm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma place_algebraMap (f : U → V) (d : R) :
    place f (algebraMap R (LaurentPoly R U) d) = algebraMap R (LaurentPoly R V) d :=
  (AddMonoidAlgebra.mapDomainAlgHom R R (Finsupp.mapDomain.addMonoidHom f)).commutes d

theorem graphWeight_connected_dvd (H : LaurentPoly R (Fin 1)) (E : LaurentPoly R (Fin 2))
    (d : R) (hE : algebraMap R (LaurentPoly R (Fin 2)) d ∣ E)
    (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.Connected) : d ^ (n-1) ∣ graphWeight H E n G := by
  let d' := algebraMap R (LaurentPoly R (Fin n)) d
  have he (q : Sym2 (Fin n)) : d' ∣ edgeFactor E q := by
    unfold edgeFactor
    simpa only [place_algebraMap] using
      map_dvd (place (fun j : Fin 2 ↦ if j = 0 then lower q else upper q)) hE
  have hp : d' ^ (n-1) ∣ edgeProduct E G := by
    simpa only [Fintype.card_fin,edgeProduct] using
      ClusterGraphs.connected_product_dvd G hG d' (edgeFactor E) (fun q _ ↦ he q)
  have hi : (algebraMap R (LaurentPoly R (Fin n))) (d ^ (n-1)) ∣ integrand H E G := by
    rw [map_pow,integrand]
    exact dvd_mul_of_dvd_right hp _
  exact ClusterGraphs.linear_weight_dvd hi constantTermLinear

/-- The all-graphs weight is the ordered product over all pairs, prior to picking its edges. -/
def allPairs (H : LaurentPoly R (Fin 1)) (E : LaurentPoly R (Fin 2)) (n : ℕ) : R :=
  constantTerm (vertexProduct H * ∏ q ∈ ClusterGraphs.edges (⊤ : SimpleGraph (Fin n)), (1 + edgeFactor E q))

theorem allPairs_eq_allSum (H : LaurentPoly R (Fin 1)) (E : LaurentPoly R (Fin 2)) (n : ℕ) :
    allPairs H E n = ClusterGraphs.allSum (graphWeight H E n) := by
  classical
  rw [allPairs,ClusterGraphs.graphExpansion,Finset.mul_sum]
  change constantTermLinear (∑ G : SimpleGraph (Fin n), _) = _
  rw [map_sum]
  unfold ClusterGraphs.allSum
  apply Finset.sum_congr (by ext G; simp only [Finset.mem_univ])
  intro G _
  rfl

theorem graphLog {A : Type*} [CommRing A] [Algebra ℚ A] [IsAddTorsionFree A]
    (H : LaurentPoly A (Fin 1)) (E : LaurentPoly A (Fin 2)) :
    PowerSeries.logOf (ClusterGraphs.egf (allPairs H E)) =
      ClusterGraphs.egf (fun j ↦ ClusterGraphs.connectedSum (graphWeight H E j)) := by
  rw [show allPairs H E = _ from funext (allPairs_eq_allSum H E)]
  exact ClusterGraphs.graphLog _ (graphWeight_zero H E) (graphWeight_paste H E)

theorem coeff_graphLog_dvd {A : Type*} [CommRing A] [Algebra ℚ A] [IsAddTorsionFree A]
    (H : LaurentPoly A (Fin 1)) (E : LaurentPoly A (Fin 2))
    (d : A) (hE : algebraMap A (LaurentPoly A (Fin 2)) d ∣ E) (n : ℕ) :
    d ^ (n-1) ∣ PowerSeries.coeff n (PowerSeries.logOf (ClusterGraphs.egf (allPairs H E))) := by
  rw [show allPairs H E = _ from funext (allPairs_eq_allSum H E)]
  exact ClusterGraphs.coeff_graphLog_dvd _ d (graphWeight_zero H E) (graphWeight_paste H E)
    (graphWeight_connected_dvd H E d hE) n


end Mo375271.LaurentGraph


end

end FileScopeLaurentGraphWeight

-- NestedCoefficients
section FileScopeNestedCoefficients

open scoped BigOperators
open PowerSeries
open OMA.S_mo_375271
open Mo375271.SeriesJets Mo375271.OuterPartitions Mo375271.LogNaturality

namespace Mo375271.NestedCoefficients

variable {R : Type*} [CommRing R]

/-- Compare the marked coefficients in a rectangular range, in marker and series degree. -/
def Agree₂ (K M : ℕ) (f g : PowerSeries (PowerSeries R)) : Prop :=
  ∀ j < K, Agree M (coeff j f) (coeff j g)

theorem Agree₂.refl (K M : ℕ) (f : PowerSeries (PowerSeries R)) : Agree₂ K M f f :=
  fun _ _ => Agree.refl _ _

theorem Agree₂.trans {K M : ℕ} {f g h : PowerSeries (PowerSeries R)}
    (hfg : Agree₂ K M f g) (hgh : Agree₂ K M g h) : Agree₂ K M f h :=
  fun j hj => (hfg j hj).trans (hgh j hj)

theorem Agree₂.symm {K M : ℕ} {f g : PowerSeries (PowerSeries R)}
    (h : Agree₂ K M f g) : Agree₂ K M g f :=
  fun j hj => (h j hj).symm

theorem Agree₂.neg {K M : ℕ} {f g : PowerSeries (PowerSeries R)}
    (h : Agree₂ K M f g) : Agree₂ K M (-f) (-g) := by
  intro j hj d hd
  simp only [map_neg, h j hj d hd]

theorem Agree₂.mul {K M : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries (PowerSeries R)}
    (hf : Agree₂ K M f₁ g₁) (hg : Agree₂ K M f₂ g₂) : Agree₂ K M (f₁ * f₂) (g₁ * g₂) := by
  intro j hj
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply agree_sum
  intro p hp
  have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  exact (hf p.1 (by omega)).mul (hg p.2 (by omega))

theorem agree₂_sum {ι : Type*} (s : Finset ι) {K M : ℕ}
    {f g : ι → PowerSeries (PowerSeries R)}
    (h : ∀ i ∈ s, Agree₂ K M (f i) (g i)) :
    Agree₂ K M (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro j hj
  simp only [map_sum]
  exact agree_sum s (fun i hi => h i hi j hj)

theorem agree₂_prod {ι : Type*} (s : Finset ι) {K M : ℕ}
    {f g : ι → PowerSeries (PowerSeries R)}
    (h : ∀ i ∈ s, Agree₂ K M (f i) (g i)) :
    Agree₂ K M (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Agree₂.refl _ _ _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem agree₂_log_coeff [Algebra ℚ R] {K M n : ℕ} (hn : 0 < n)
    {f g : PowerSeries (PowerSeries (PowerSeries R))} (hf0 : coeff 0 f = 1)
    (hg0 : coeff 0 g = 1) (h : ∀ d ≤ n, Agree₂ K M (coeff d f) (coeff d g)) :
    Agree₂ K M (coeff n (logOf f)) (coeff n (logOf g)) := by
  classical
  have hh : Agree₂ K M (-coeff n (logOf f)) (-coeff n (logOf g)) := by
    rw [neg_coeff_logOf hn f hf0, neg_coeff_logOf hn g hg0]
    apply agree₂_sum
    intro part _
    apply (Agree₂.refl _ _ _).mul
    apply agree₂_prod
    intro i _
    apply h
    apply part.le_of_mem_parts
    simpa [rows] using List.get_mem (rows part) i
  simpa only [neg_neg] using hh.neg

end Mo375271.NestedCoefficients

namespace Mo375271.GraphToNumerator

open Mo375271.CoefficientCriterion Mo375271.NormalizedLog Mo375271.NestedCoefficients
open Mo375271.LaurentCT Mo375271.LaurentGraph

abbrev BaseSeries := PowerSeries (PowerSeries P)

noncomputable def parameter : BaseSeries := PowerSeries.C (PowerSeries.C doubleWeight)

noncomputable def mappedEgF (H : LaurentPoly BaseSeries (Fin 1))
    (E : LaurentPoly BaseSeries (Fin 2)) :
    PowerSeries (PowerSeries (PowerSeries Coeff)) :=
  PowerSeries.map (PowerSeries.map (PowerSeries.map (algebraMap P Coeff)))
    (ClusterGraphs.egf (allPairs H E))

theorem allPairs_zero (H : LaurentPoly BaseSeries (Fin 1)) (E : LaurentPoly BaseSeries (Fin 2)) :
    allPairs H E 0 = 1 := by
  classical
  have he : ClusterGraphs.edges (⊤ : SimpleGraph (Fin 0)) = ∅ := by
    ext q
    induction q using Sym2.inductionOn with
    | _ i j => exact Fin.elim0 i
  simp [allPairs, vertexProduct, he, Mo375271.LaurentCT.constantTerm, AddMonoidAlgebra.one_def]

private theorem seriesTorsionFree {A : Type*} [CommRing A] [IsAddTorsionFree A] :
    IsAddTorsionFree (PowerSeries A) := by
  constructor
  intro n hn f g h
  apply PowerSeries.ext
  intro r
  exact nsmul_right_injective hn
    (by simpa only [map_nsmul] using congrArg (PowerSeries.coeff r) h)

theorem graphCoefficient_represents_mass {n k : ℕ} (hn : 0 < n)
    (phi psi g : PowerSeries ℚ)
    (H : LaurentPoly BaseSeries (Fin 1)) (E : LaurentPoly BaseSeries (Fin 2))
    (hE : algebraMap BaseSeries (LaurentPoly BaseSeries (Fin 2)) parameter ∣ E)
    (hprefix : ∀ j ≤ n, Agree₂ (k + 1) (2 * n + 1) (coeff j (mappedEgF H E))
      (coeff j (positiveMass (t1 * t2) phi psi g))) :
    ∃ c : P, massCoefficient n k phi psi g = algebraMap P Coeff c ∧
      doubleWeight ^ (n - 1) ∣ c := by
  let Z := ClusterGraphs.egf (allPairs H E)
  have hZ : coeff 0 Z = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, ClusterGraphs.constantCoeff_egf, allPairs_zero]
  have hw : coeff 0 (mappedEgF H E) = 1 := by
    simp only [mappedEgF, PowerSeries.coeff_map, ← show Z = ClusterGraphs.egf (allPairs H E) from rfl,
      hZ, map_one]
  have hcong := agree₂_log_coeff hn hw (coeff_zero_positiveMass _ _ _ _) hprefix
    k (Nat.lt_succ_self _) (2 * n) (Nat.lt_succ_self _)
  change coeff (2 * n) (coeff k (coeff n (logOf (mappedEgF H E)))) =
    massCoefficient n k phi psi g at hcong
  rw [mappedEgF, coeff_triple_logOf_map (algebraMap P Coeff) _ hZ] at hcong
  let c := coeff (2 * n) (coeff k (coeff n (logOf Z)))
  refine ⟨c, hcong.symm, ?_⟩
  let : IsAddTorsionFree (PowerSeries P) := seriesTorsionFree
  let : IsAddTorsionFree BaseSeries := seriesTorsionFree
  obtain ⟨r, hr⟩ := coeff_graphLog_dvd H E parameter hE n
  change coeff n (logOf Z) = parameter ^ (n - 1) * r at hr
  use coeff (2 * n) (coeff k r)
  simp only [c, hr, parameter, ← map_pow, PowerSeries.coeff_C_mul]

end Mo375271.GraphToNumerator

end FileScopeNestedCoefficients

-- Corners
section FileScopeCorners

open scoped BigOperators
open OMA.S_mo_375271

namespace Mo375271.Corners

def partitionDiagram {n : ℕ} (l : Nat.Partition n) : YoungDiagram :=
  YoungDiagram.ofRowLens (rows l) ((l.parts.pairwise_sort (· ≥ ·)).sortedGE)

theorem partitionDiagram_cells {n : ℕ} (l : Nat.Partition n) :
    (partitionDiagram l).cells = cells l := by
  ext ⟨i, j⟩
  change (i, j) ∈ YoungDiagram.cellsOfRowLens (rows l) ↔ _
  rw [YoungDiagram.mem_cellsOfRowLens]
  simp only [cells, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨hi, hj⟩
    have hm : (rows l)[i] ∈ l.parts := by
      exact (Multiset.mem_sort _).mp (List.getElem_mem hi)
    exact ⟨⟨hi, hj.trans_le (Nat.Partition.le_of_mem_parts hm)⟩, by simpa [hi] using hj⟩
  · rintro ⟨⟨hi, _⟩, hj⟩
    exact ⟨hi, by simpa [hi] using hj⟩

theorem partitionDiagram_rows {n : ℕ} (l : Nat.Partition n) :
    (partitionDiagram l).rowLens = rows l :=
  YoungDiagram.rowLens_ofRowLens_eq_self (fun _i hi =>
    l.parts_pos ((Multiset.mem_sort _).mp hi))

def height : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: w, j => if j < c then height w j + 1 else height w j

theorem height_zero_of_bound {c j : ℕ} (hc : c ≤ j) (w : List ℕ)
    (hw : ∀ r ∈ w, r ≤ c) : height w j = 0 := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    have hr : r ≤ j := (hw r (by simp)).trans hc
    simp [height, Nat.not_lt.mpr hr, ih (fun t ht => hw t (by simp [ht]))]

theorem height_eq_sum (w : List ℕ) (j : ℕ) :
    height w j = ∑ i ∈ Finset.range w.length, if j < w[i]?.getD 0 then 1 else 0 := by
  induction w with
  | nil => simp [height]
  | cons c w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ← ih]
    by_cases h : j < c <;> simp [height, h]

def rowLeg (w : List ℕ) (i j : ℕ) : ℕ :=
  ((Finset.range w.length).filter (fun t => i < t ∧ j < w[t]?.getD 0)).card

def rowArm (w : List ℕ) (i j : ℕ) : ℕ := w[i]?.getD 0 - j - 1

theorem rowLeg_zero (c : ℕ) (w : List ℕ) (j : ℕ) : rowLeg (c :: w) 0 j = height w j := by
  rw [rowLeg, Finset.card_filter, List.length_cons, Finset.sum_range_succ', height_eq_sum]
  simp

theorem rowLeg_succ (c : ℕ) (w : List ℕ) (i j : ℕ) :
    rowLeg (c :: w) (i+1) j = rowLeg w i j := by
  simp only [rowLeg, Finset.card_filter, List.length_cons, Finset.sum_range_succ']
  simp

theorem sum_cellsOfRowLens_cons {M : Type*} [AddCommMonoid M]
    (c : ℕ) (w : List ℕ) (f : ℕ × ℕ → M) :
    ∑ b ∈ YoungDiagram.cellsOfRowLens (c :: w), f b =
    (∑ j ∈ Finset.range c, f (0, j)) +
      ∑ b ∈ YoungDiagram.cellsOfRowLens w, f (b.1 + 1, b.2) := by
  rw [YoungDiagram.cellsOfRowLens, Finset.sum_union, Finset.sum_product, Finset.sum_map,
    Finset.sum_singleton]
  · rfl
  apply Finset.disjoint_left.mpr
  rintro b hb hc
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hc
  have h : x.1 + 1 = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp hb).1
  omega

section Ring

variable {K : Type*} [CommRing K]

def geom (p : K) (n : ℕ) : K := ∑ i ∈ Finset.range n, p ^ i

theorem geom_succ (p : K) (n : ℕ) : geom p (n+1) = 1 + p * geom p n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    have hs (m : ℕ) : geom p (m+1) = geom p m + p^m :=
      Finset.sum_range_succ _ _
    rw [hs (n+1), pow_succ]
    nth_rw 1 [ih]
    rw [hs n]
    ring

theorem geom_mul (p : K) (n : ℕ) : (1-p) * geom p n = 1-p^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom_succ, pow_succ]
    linear_combination p * ih

theorem geom_cutoff (q : K) {r c : ℕ} (h : r ≤ c) :
    (∑ j ∈ Finset.range c, if j < r then q^j else 0) = geom q r := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp
  omega

def boxCharacter (p q : K) : List ℕ → K
  | [] => 0
  | c :: w => geom q c + p * boxCharacter p q w

theorem boxCharacter_cells (p q : K) (w : List ℕ) :
    (∑ b ∈ YoungDiagram.cellsOfRowLens w, p^b.1*q^b.2) = boxCharacter p q w := by
  induction w with
  | nil => simp [YoungDiagram.cellsOfRowLens, boxCharacter]
  | cons c w ih =>
    rw [sum_cellsOfRowLens_cons, boxCharacter, ← ih, Finset.mul_sum]
    simp only [pow_zero, one_mul]
    apply congrArg (geom q c + ·)
    apply Finset.sum_congr rfl
    intro b _
    rw [pow_succ]
    ring

def changedRows (w : List ℕ) : Finset ℕ := (Finset.range w.length).filter
  (fun i => w[i]?.getD 0 ≠ w[i+1]?.getD 0)

theorem signed_corners (p q : K) (w : List ℕ) :
    1-(1-p)*(1-q)*boxCharacter p q w = q^(w[0]?.getD 0) +
    ∑ i ∈ changedRows w, p^(i+1)*(q^(w[i+1]?.getD 0)-q^(w[i]?.getD 0)) := by
  have all_rows (u : List ℕ) :
      (∑ i ∈ changedRows u, p^(i+1)*(q^(u[i+1]?.getD 0)-q^(u[i]?.getD 0))) =
      ∑ i ∈ Finset.range u.length, p^(i+1)*(q^(u[i+1]?.getD 0)-q^(u[i]?.getD 0)) := by
    rw [changedRows, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : u[i]?.getD 0 = u[i+1]?.getD 0 <;> simp [h]
  rw [all_rows]
  induction w with
  | nil => simp [boxCharacter]
  | cons c w ih =>
    rw [List.length_cons, Finset.sum_range_succ', boxCharacter]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      zero_add, pow_one]
    have hs : (∑ i ∈ Finset.range w.length,
        p^(i+1+1)*(q^(w[i+1]?.getD 0)-q^(w[i]?.getD 0))) =
        p * (∑ i ∈ Finset.range w.length,
          p^(i+1)*(q^(w[i+1]?.getD 0)-q^(w[i]?.getD 0))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [hs]
    linear_combination p * ih - (1-p) * geom_mul q c

theorem boxCharacter_columns (p q : K) (w : List ℕ) (hs : w.SortedGE)
    (c : ℕ) (hc : ∀ r ∈ w, r ≤ c) :
    ∑ j ∈ Finset.range c, q^j * geom p (height w j) = boxCharacter p q w := by
  induction w with
  | nil => simp [height, geom, boxCharacter]
  | cons r w ih =>
    have hw : ∀ t ∈ w, t ≤ r := (List.pairwise_cons.mp hs.pairwise).1
    have hws : w.SortedGE := (List.pairwise_cons.mp hs.pairwise).2.sortedGE
    have hr : r ≤ c := hc _ (by simp)
    have step (j : ℕ) : geom p (height (r :: w) j) =
        (if j < r then 1 else 0) + p * geom p (height w j) := by
      by_cases hj : j < r
      · simp [height, hj, geom_succ]
      · simp [height, hj, height_zero_of_bound (Nat.le_of_not_gt hj) w hw, geom]
    simp_rw [step, mul_add]
    rw [Finset.sum_add_distrib]
    have head : (∑ j ∈ Finset.range c, q^j * (if j < r then 1 else 0)) = geom q r := by
      simpa [mul_ite] using geom_cutoff q hr
    rw [head, boxCharacter, ← ih hws (fun t ht => hc t (by simp [ht])), Finset.mul_sum]
    apply congrArg (geom q r + ·)
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem height_moment (p q : K) (w : List ℕ) (hs : w.SortedGE)
    (c : ℕ) (hc : ∀ r ∈ w, r ≤ c) :
    ∑ j ∈ Finset.range c, q^j*p^(height w j) =
      geom q c - (1-p)*boxCharacter p q w := by
  rw [← boxCharacter_columns p q w hs c hc, Finset.mul_sum]
  conv_rhs => lhs; unfold geom
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  linear_combination q^j * geom_mul p (height w j)

end Ring

section Field

variable {K : Type*} [Field K]

def topHooks (p q : K) (c : ℕ) (w : List ℕ) : K :=
  ∑ j ∈ Finset.range c,
    (p^(height w j + 1) * (q⁻¹)^(c-j-1) + (p⁻¹)^(height w j) * q^(c-j))

def tangentCharacter (p q : K) : List ℕ → K
  | [] => 0
  | c :: w => tangentCharacter p q w + topHooks p q c w

def virtualTangent (p q box dual : K) : K :=
  dual + p*q*box - (1-p)*(1-q)*box*dual

def hookTerm (p q : K) (w : List ℕ) (b : ℕ × ℕ) : K :=
  p^(rowLeg w b.1 b.2+1) * (q⁻¹)^(rowArm w b.1 b.2) +
    (p⁻¹)^(rowLeg w b.1 b.2) * q^(rowArm w b.1 b.2+1)

theorem tangentCharacter_cells (p q : K) (w : List ℕ) :
    (∑ b ∈ YoungDiagram.cellsOfRowLens w, hookTerm p q w b) = tangentCharacter p q w := by
  induction w with
  | nil => simp [YoungDiagram.cellsOfRowLens, tangentCharacter]
  | cons c w ih =>
    rw [sum_cellsOfRowLens_cons, tangentCharacter, add_comm (tangentCharacter p q w), ← ih]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have h : c-j-1+1 = c-j := by
        have := Finset.mem_range.mp hj
        omega
      simp [hookTerm, rowArm, rowLeg_zero, h]
    · apply Finset.sum_congr rfl
      rintro ⟨i, j⟩ _
      simp [hookTerm, rowArm, rowLeg_succ]

theorem topHooks_moment (p q : K) (hq : q ≠ 0) (c : ℕ) (w : List ℕ)
    (hs : w.SortedGE) (hw : ∀ r ∈ w, r ≤ c) :
    topHooks p q c w =
      p*q/q^c * (geom q c - (1-p)*boxCharacter p q w) +
      q^c * (geom q⁻¹ c - (1-p⁻¹)*boxCharacter p⁻¹ q⁻¹ w) := by
  rw [← height_moment p q w hs c hw, ← height_moment p⁻¹ q⁻¹ w hs c hw,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold topHooks
  apply Finset.sum_congr rfl
  intro j hj
  have hc := Finset.mem_range.mp hj
  have ha : q^c = q^(c-j-1)*q^j*q := by
    rw [← pow_add, ← pow_succ]
    congr 1
    omega
  have hb : q^c = q^(c-j)*q^j := by
    rw [← pow_add]
    congr 1
    omega
  have h₁ : (q⁻¹)^(c-j-1) = q*q^j/q^c := by
    rw [inv_pow, ha]
    field_simp
  have h₂ : q^(c-j) = q^c*(q⁻¹)^j := by
    rw [hb, inv_pow]
    field_simp
  rw [pow_succ, h₁, h₂]
  ring

theorem geom_reverse (q : K) (hq : q ≠ 0) (c : ℕ) :
    q^c * geom q⁻¹ c = q * geom q c := by
  induction c with
  | zero => simp [geom]
  | succ c ih =>
    calc
      q^(c+1)*geom q⁻¹ (c+1) = q*q^c + q^c*geom q⁻¹ c := by
        rw [pow_succ, geom_succ]
        field_simp
      _ = q*geom q (c+1) := by
        rw [ih, show geom q (c+1) = geom q c + q^c from Finset.sum_range_succ _ _]
        ring

theorem inverse_geom_mul (q : K) (hq : q ≠ 0) (c : ℕ) :
    (1-q)*geom q⁻¹ c = q/q^c-q := by
  have h := geom_mul q⁻¹ c
  rw [inv_pow] at h
  linear_combination (norm := (field_simp [hq]; ring)) -q * h

private theorem virtualTangent_cons (p q z A B v vi : K) (hp : p ≠ 0) (hz : z ≠ 0)
    (hA : (1-q)*A = 1-z) (hB : (1-q)*B = q/z-q) (hR : z*B = q*A) :
    virtualTangent p q v vi +
      (p*q/z * (A-(1-p)*v) + z * (B-(1-p⁻¹)*vi)) =
    virtualTangent p q (A+p*v) (B+p⁻¹*vi) := by
  unfold virtualTangent
  linear_combination (norm := (field_simp [hp, hz]; ring))
    (1-p)*(B+vi/p)*hA + p*(1-p)*v*hB - p*(1-z)/z*hR

theorem tangent_character (p q : K) (hp : p ≠ 0) (hq : q ≠ 0)
    (w : List ℕ) (hs : w.SortedGE) :
    tangentCharacter p q w =
      virtualTangent p q (boxCharacter p q w) (boxCharacter p⁻¹ q⁻¹ w) := by
  induction w with
  | nil => simp [tangentCharacter, boxCharacter, virtualTangent]
  | cons c w ih =>
    have hw := List.pairwise_cons.mp hs.pairwise
    rw [tangentCharacter, ih hw.2.sortedGE, topHooks_moment p q hq c w hw.2.sortedGE hw.1,
      boxCharacter, boxCharacter]
    exact virtualTangent_cons _ _ _ _ _ _ _ hp (pow_ne_zero _ hq) (geom_mul q c)
      (inverse_geom_mul q hq c) (geom_reverse q hq c)

theorem registered_tangent {n : ℕ} (l : Nat.Partition n) (p q : K) (hp : p ≠ 0) (hq : q ≠ 0) :
    (∑ b ∈ cells l, (p^(leg l b+1) * (q⁻¹)^(arm l b) +
      (p⁻¹)^(leg l b) * q^(arm l b+1))) =
    virtualTangent p q (∑ b ∈ cells l, p^b.1*q^b.2)
      (∑ b ∈ cells l, (p⁻¹)^b.1*(q⁻¹)^b.2) := by
  have hcells : cells l = YoungDiagram.cellsOfRowLens (rows l) := (partitionDiagram_cells l).symm
  rw [hcells, boxCharacter_cells, boxCharacter_cells]
  change (∑ b ∈ YoungDiagram.cellsOfRowLens (rows l), hookTerm p q (rows l) b) = _
  rw [tangentCharacter_cells]
  exact tangent_character p q hp hq _ (l.parts.pairwise_sort (· ≥ ·)).sortedGE

theorem registered_corners {n : ℕ} (l : Nat.Partition n) (p q : K) :
    1-(1-p)*(1-q)*(∑ b ∈ cells l, p^b.1*q^b.2) = q^((rows l)[0]?.getD 0) +
    ∑ i ∈ changedRows (rows l),
      p^(i+1)*(q^((rows l)[i+1]?.getD 0)-q^((rows l)[i]?.getD 0)) := by
  have hcells : cells l = YoungDiagram.cellsOfRowLens (rows l) := (partitionDiagram_cells l).symm
  rw [hcells, boxCharacter_cells, signed_corners]

end Field

end Mo375271.Corners

end FileScopeCorners

-- CornerResidue
section FileScopeCornerResidue

open Finset
open scoped BigOperators

noncomputable section
namespace Mo375271.CornerResidues

variable {K : Type*} [Field K]

/-- The exponent of the Laurent series counts powers of y = 1/z. -/
def z : LaurentSeries K := HahnSeries.single (-1 : ℤ) 1
def y : LaurentSeries K := HahnSeries.single (1 : ℤ) 1
abbrev scalar : K →+* LaurentSeries K := HahnSeries.C
abbrev regular : PowerSeries K →+* LaurentSeries K := HahnSeries.ofPowerSeries ℤ K

def residue (F : LaurentSeries K) : K := F.coeff 1

def polyAtInfinity : Polynomial K →+* LaurentSeries K := Polynomial.eval₂RingHom scalar z

@[simp] lemma polyAtInfinity_X : polyAtInfinity (Polynomial.X : Polynomial K) = z :=
  Polynomial.eval₂_X ..
@[simp] lemma polyAtInfinity_C (a : K) : polyAtInfinity (Polynomial.C a) = scalar a :=
  Polynomial.eval₂_C ..

@[simp] lemma z_mul_y : (z : LaurentSeries K) * y = 1 := by
  unfold z y
  simp [HahnSeries.single_mul_single]

@[simp] lemma y_mul_z : (y : LaurentSeries K) * z = 1 := mul_comm _ _ |>.trans z_mul_y

lemma residue_scalar_mul (c : K) (F : LaurentSeries K) : residue (scalar c * F) = c * residue F := by
  change ((HahnSeries.single (0 : ℤ) c) * F).coeff 1 = _
  rw [HahnSeries.coeff_single_mul,sub_zero]
  rfl

lemma residue_poly (P : Polynomial K) : residue (polyAtInfinity P) = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact (HahnSeries.coeff_add).trans (by change residue (polyAtInfinity p) + residue (polyAtInfinity q) = 0; rw [hp,hq,add_zero])
  | monomial n c =>
    change residue (Polynomial.eval₂ scalar z (Polynomial.monomial n c)) = 0
    rw [Polynomial.eval₂_monomial,residue_scalar_mul]
    change c * ((HahnSeries.single (-1 : ℤ) (1:K)) ^ n).coeff 1 = 0
    rw [HahnSeries.single_pow,HahnSeries.coeff_single_of_ne]
    · simp
    · simp; omega

def linear (x : K) : PowerSeries K := 1 - PowerSeries.C x * PowerSeries.X

@[simp] lemma linear_constant (x : K) : PowerSeries.constantCoeff (linear x) = 1 := by simp [linear]

lemma linear_unit (x : K) : linear x * (linear x)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

lemma regular_linear (x : K) : regular (linear x) = 1 - scalar x * y := by
  simp only [linear,map_sub,map_one,map_mul,HahnSeries.ofPowerSeries_C,HahnSeries.ofPowerSeries_X]
  rfl

lemma pole_unit (x : K) :
    (z - scalar x) * (y * regular ((linear x)⁻¹)) = 1 := by
  rw [←mul_assoc]
  have hh : (z - scalar x) * y = regular (linear x) := by
    rw [sub_mul,z_mul_y,regular_linear]
  rw [hh,←map_mul,linear_unit,map_one]

lemma z_sub_ne_zero (x : K) : z - scalar x ≠ 0 :=
  left_ne_zero_of_mul_eq_one (pole_unit x)

lemma inv_z_sub (x : K) : (z - scalar x)⁻¹ = y * regular ((linear x)⁻¹) :=
  inv_eq_of_mul_eq_one_right (pole_unit x)

lemma residue_inv_z_sub (x : K) : residue ((z - scalar x)⁻¹) = 1 := by
  rw [inv_z_sub,residue,y,HahnSeries.coeff_single_mul]
  simp only [sub_self,one_mul]
  change (regular ((linear x)⁻¹)).coeff (↑(0 : ℕ)) = 1
  rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_inv,linear_constant,inv_one]

theorem simple_pole_polynomial (P : Polynomial K) (x : K) :
    residue ((z - scalar x)⁻¹ * polyAtInfinity P) = P.eval x := by
  obtain ⟨D,hD⟩ := (Polynomial.X_sub_C_dvd_sub_C_eval (p := P) (a := x))
  have he := congrArg (polyAtInfinity (K := K)) hD
  simp only [map_sub,map_mul,polyAtInfinity_X,polyAtInfinity_C] at he
  have hh : (z - scalar x)⁻¹ * polyAtInfinity P =
      polyAtInfinity D + scalar (P.eval x) * (z - scalar x)⁻¹ := by
    rw [sub_eq_iff_eq_add.mp he]
    rw [mul_add,←mul_assoc,inv_mul_cancel₀ (z_sub_ne_zero x),one_mul,
      mul_comm _ (scalar (P.eval x))]
  rw [hh,residue,HahnSeries.coeff_add]
  change residue (polyAtInfinity D) + residue (scalar (P.eval x) * (z - scalar x)⁻¹) = _
  rw [residue_poly,residue_scalar_mul,residue_inv_z_sub,zero_add,mul_one]

theorem partial_fraction_residue {ι : Type*} (s : Finset ι) (x p : ι → K) (R : LaurentSeries K)
    (hR : R = ∑ i ∈ s, scalar (p i) / (z - scalar (x i))) (P : Polynomial K) :
    residue (R * polyAtInfinity P) = ∑ i ∈ s, p i * P.eval (x i) := by
  rw [hR,Finset.sum_mul,residue,HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  change residue (scalar (p i) / (z - scalar (x i)) * polyAtInfinity P) = _
  rw [div_eq_mul_inv,mul_assoc,residue_scalar_mul,simple_pole_polynomial]

end Mo375271.CornerResidues

end

end FileScopeCornerResidue

-- CornerKernel
section FileScopeCornerKernel

open Finset
open scoped BigOperators
noncomputable section
namespace Mo375271.CornerResidues

variable {K : Type*} [Field K]

def kernel (a b c : K) : LaurentSeries K :=
  1 - scalar (a * b) / ((z - scalar (c + a)) * (z - scalar (c + b)))

def kernelTail (a b c : K) : PowerSeries K :=
  PowerSeries.C (a*b) * (linear c)⁻¹ * (linear (c+a+b))⁻¹

def cornerR {ι : Type*} (s : Finset ι) (a b : K) (c : ι → K) : LaurentSeries K :=
  y * ∏ i ∈ s, kernel a b (c i)

@[simp] lemma kernelTail_constant (a b c : K) :
    PowerSeries.constantCoeff (kernelTail a b c) = a*b := by
  simp [kernelTail,PowerSeries.constantCoeff_inv]

lemma inverse_kernel (a b c : K) :
    (kernel a b c)⁻¹ = regular (1 + PowerSeries.X ^ 2 * kernelTail a b c) := by
  let U := (z - scalar (c+a)) * (z - scalar (c+b))
  let V := (z - scalar c) * (z - scalar (c+a+b))
  have hu : U ≠ 0 := mul_ne_zero (z_sub_ne_zero _) (z_sub_ne_zero _)
  have hv : V ≠ 0 := mul_ne_zero (z_sub_ne_zero _) (z_sub_ne_zero _)
  have hprod : U = V + scalar (a*b) := by
    dsimp [U,V]
    simp only [map_add,map_mul]
    ring
  have hker : kernel a b c = V / U := by
    apply (eq_div_iff hu).2
    change (1 - scalar (a*b)/U)*U = V
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hu,hprod]
    ring
  calc
    (kernel a b c)⁻¹ = U/V := by rw [hker,inv_div]
    _ = 1 + scalar (a*b) / V := by rw [hprod,add_div,div_self hv]
    _ = 1 + scalar (a*b) * (z - scalar c)⁻¹ * (z - scalar (c+a+b))⁻¹ := by
      dsimp [V]
      rw [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = regular (1 + PowerSeries.X ^ 2 * kernelTail a b c) := by
      rw [inv_z_sub c,inv_z_sub (c+a+b)]
      simp only [kernelTail,map_add,map_one,map_mul,map_pow,HahnSeries.ofPowerSeries_X,
        HahnSeries.ofPowerSeries_C,y]
      ring

theorem reciprocal_regular {ι : Type*} (s : Finset ι) (a b : K) (c : ι → K) :
    (cornerR s a b c)⁻¹ =
      z * regular (∏ i ∈ s, (1 + PowerSeries.X ^ 2 * kernelTail a b (c i))) := by
  rw [cornerR,mul_inv_rev,←Finset.prod_inv_distrib,inv_eq_of_mul_eq_one_right y_mul_z]
  simp only [inverse_kernel,map_prod]
  ac_rfl

theorem product_quadratic_coeff {ι : Type*} (s : Finset ι) (g : ι → PowerSeries K) :
    PowerSeries.coeff 2 (∏ i ∈ s, (1 + PowerSeries.X ^ 2 * g i)) =
      ∑ i ∈ s, PowerSeries.constantCoeff (g i) := by
  classical
  have h (t : Finset ι) : ∃ D : PowerSeries K,
      (∏ i ∈ t, (1 + PowerSeries.X ^ 2 * g i)) = 1 + PowerSeries.X ^ 2 * D ∧
        PowerSeries.constantCoeff D = ∑ i ∈ t, PowerSeries.constantCoeff (g i) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0,by simp,by simp⟩
    | @insert j t hj ih =>
      obtain ⟨D,he,hc⟩ := ih
      refine ⟨g j + D + PowerSeries.X ^ 2 * (g j * D),?_,?_⟩
      · rw [Finset.prod_insert hj,he]
        ring
      · simp [hj,hc]
  obtain ⟨D,he,hc⟩ := h s
  rw [he,map_add]
  have h2 : PowerSeries.coeff 2 ((PowerSeries.X : PowerSeries K)^2 * D) =
      PowerSeries.coeff 0 D := PowerSeries.coeff_X_pow_mul D 2 0
  simpa [h2,PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc

lemma residue_z_regular (P : PowerSeries K) :
    residue (z * regular P) = PowerSeries.coeff 2 P := by
  rw [residue,z,HahnSeries.coeff_single_mul,one_mul]
  exact HahnSeries.ofPowerSeries_apply_coeff P 2

theorem reciprocal_residue {ι : Type*} (s : Finset ι) (a b : K) (c : ι → K) :
    residue ((cornerR s a b c)⁻¹) = (s.card : K) * a * b := by
  rw [reciprocal_regular,residue_z_regular,product_quadratic_coeff]
  simp [mul_assoc]

end Mo375271.CornerResidues

end

end FileScopeCornerKernel

-- CornerRatFunc
section FileScopeCornerRatFunc

open scoped BigOperators
noncomputable section
namespace Mo375271.CornerResidues

variable {K : Type*} [Field K]

theorem coeff_poly_atInfinity (P : Polynomial K) (n : ℕ) :
    (polyAtInfinity P).coeff (-(n : ℤ)) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,HahnSeries.coeff_add,Polynomial.coeff_add,hp,hq]
  | monomial d c =>
    change (Polynomial.eval₂ scalar z (Polynomial.monomial d c)).coeff _ = _
    rw [Polynomial.eval₂_monomial]
    change (HahnSeries.single (0:ℤ) c * ((HahnSeries.single (-1:ℤ) (1:K)) ^ d)).coeff _ = _
    simp only [HahnSeries.single_pow,HahnSeries.single_mul_single,zero_add,one_pow,mul_one,
      HahnSeries.coeff_single,Polynomial.coeff_monomial]
    by_cases h : n = d
    · simp [h]
    · simp [h, Ne.symm h]

theorem polyAtInfinity_injective : Function.Injective (polyAtInfinity (K := K)) := by
  intro P Q h
  ext n
  simpa only [coeff_poly_atInfinity] using congrArg (fun v : LaurentSeries K ↦ v.coeff (-(n:ℤ))) h

/-- Rational functions in z are expanded by sending z to y⁻¹. -/
def ratAtInfinity : RatFunc K →+* LaurentSeries K := IsFractionRing.lift polyAtInfinity_injective

@[simp] lemma ratAtInfinity_poly (P : Polynomial K) :
    ratAtInfinity (algebraMap (Polynomial K) (RatFunc K) P) = polyAtInfinity P :=
  IsFractionRing.lift_algebraMap polyAtInfinity_injective P

@[simp] lemma ratAtInfinity_X : ratAtInfinity (RatFunc.X : RatFunc K) = z := by
  rw [←RatFunc.algebraMap_X,ratAtInfinity_poly,polyAtInfinity_X]

@[simp] lemma ratAtInfinity_C (a : K) : ratAtInfinity (RatFunc.C a) = scalar a := by
  rw [←RatFunc.algebraMap_C,ratAtInfinity_poly,polyAtInfinity_C]

def ratResidue (F : RatFunc K) : K := residue (ratAtInfinity F)

theorem rat_partial_fraction_residue {ι : Type*} (s : Finset ι) (x p : ι → K)
    (R : RatFunc K) (hR : R = ∑ i ∈ s, RatFunc.C (p i) / (RatFunc.X - RatFunc.C (x i)))
    (P : Polynomial K) :
    ratResidue (R * algebraMap (Polynomial K) (RatFunc K) P) = ∑ i ∈ s, p i * P.eval (x i) := by
  rw [ratResidue,map_mul,ratAtInfinity_poly]
  apply partial_fraction_residue
  rw [hR]
  simp

def rationalKernel (a b c : K) : RatFunc K :=
  1 - RatFunc.C (a*b) / ((RatFunc.X - RatFunc.C (c+a)) * (RatFunc.X - RatFunc.C (c+b)))

def rationalCornerR {ι : Type*} (s : Finset ι) (a b : K) (c : ι → K) : RatFunc K :=
  RatFunc.X⁻¹ * ∏ i ∈ s, rationalKernel a b (c i)

@[simp] lemma expand_rational_kernel (a b c : K) :
    ratAtInfinity (rationalKernel a b c) = kernel a b c := by
  simp only [rationalKernel,kernel,map_sub,map_one,map_div₀,map_mul,ratAtInfinity_C,ratAtInfinity_X]

@[simp] lemma expand_rational_cornerR {ι : Type*} (s : Finset ι) (a b : K) (c : ι → K) :
    ratAtInfinity (rationalCornerR s a b c) = cornerR s a b c := by
  simp only [rationalCornerR,cornerR,map_mul,map_inv₀,ratAtInfinity_X,map_prod,
    expand_rational_kernel,inv_eq_of_mul_eq_one_right z_mul_y]

theorem rat_reciprocal_residue {ι : Type*} (s : Finset ι) (a b : K) (c : ι → K) :
    ratResidue ((rationalCornerR s a b c)⁻¹) = (s.card : K) * a*b := by
  simp only [ratResidue,map_inv₀,expand_rational_cornerR,reciprocal_residue]

theorem simple_pole_moment (x : K) (n : ℕ) :
    ((z - scalar x)⁻¹).coeff ((n : ℤ)+1) = x ^ n := by
  have h := simple_pole_polynomial ((Polynomial.X : Polynomial K) ^ n) x
  rw [map_pow,polyAtInfinity_X,residue,z,HahnSeries.single_pow,HahnSeries.coeff_mul_single] at h
  simpa [z,add_comm] using h

end Mo375271.CornerResidues

end

end FileScopeCornerRatFunc

-- CornerPartialFractions
section FileScopeCornerPartialFractions

open scoped BigOperators
noncomputable section
namespace Mo375271.CornerResidues

variable {K ι : Type*} [Field K] [DecidableEq ι]

abbrev ratPoly : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)

/-- Residue at a root of a product of distinct monic linear factors. -/
def nodalResidue (s : Finset ι) (x : ι → K) (N : Polynomial K) (i : ι) : K :=
  N.eval (x i) / ∏ j ∈ s.erase i, (x i - x j)

theorem polynomial_nodal_decomposition {s : Finset ι} {x : ι → K} (hx : Set.InjOn x s)
    {N : Polynomial K} (hN : N.degree < s.card) :
    N = ∑ i ∈ s, Polynomial.C (nodalResidue s x N i) * Lagrange.nodal (s.erase i) x := by
  calc
    N = Lagrange.interpolate s x (fun i ↦ N.eval (x i)) := Lagrange.eq_interpolate hx hN
    _ = _ := by
      rw [Lagrange.interpolate_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi, ← Lagrange.nodal_erase_eq_nodal_div hi,
        ← mul_assoc, ← map_mul]
      simp only [nodalResidue, Lagrange.nodalWeight, Finset.prod_inv_distrib, div_eq_mul_inv]

omit [DecidableEq ι] in
lemma ratPoly_nodal_ne_zero (s : Finset ι) (x : ι → K) : ratPoly (Lagrange.nodal s x) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).2 Lagrange.nodal_ne_zero

lemma rat_X_sub_C_ne_zero (c : K) : (RatFunc.X : RatFunc K) - RatFunc.C c ≠ 0 := by
  have h : ratPoly (Polynomial.X - Polynomial.C c) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).2 (Polynomial.X_sub_C_ne_zero c)
  simpa only [ratPoly, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h

/-- Partial fractions at a finite set of distinct simple roots, for a proper numerator. -/
theorem proper_nodal_partial_fractions {s : Finset ι} {x : ι → K} (hx : Set.InjOn x s)
    {N : Polynomial K} (hN : N.degree < s.card) :
    ratPoly N / ratPoly (Lagrange.nodal s x) =
      ∑ i ∈ s, RatFunc.C (nodalResidue s x N i) / (RatFunc.X - RatFunc.C (x i)) := by
  apply (div_eq_iff (ratPoly_nodal_ne_zero s x)).2
  calc
    ratPoly N = ratPoly (∑ i ∈ s, Polynomial.C (nodalResidue s x N i) *
      Lagrange.nodal (s.erase i) x) := congrArg ratPoly (polynomial_nodal_decomposition hx hN)
    _ = _ := by
      rw [map_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hf := congrArg (ratPoly (K := K)) (Lagrange.nodal_eq_mul_nodal_erase (v := x) hi)
      simp only [ratPoly,map_mul,map_sub,RatFunc.algebraMap_C,RatFunc.algebraMap_X] at hf ⊢
      rw [hf, ← mul_assoc, div_mul_cancel₀ _ (rat_X_sub_C_ne_zero _)]

/-- Euclidean division supplies the polynomial part, while the pole residues only depend on the
values of the original numerator at the nodes. -/
theorem nodal_partial_fractions {s : Finset ι} {x : ι → K} (hx : Set.InjOn x s)
    (N : Polynomial K) :
    ratPoly N / ratPoly (Lagrange.nodal s x) = ratPoly (N / Lagrange.nodal s x) +
      ∑ i ∈ s, RatFunc.C (nodalResidue s x N i) / (RatFunc.X - RatFunc.C (x i)) := by
  let D := Lagrange.nodal s x
  have hD : ratPoly D ≠ 0 := ratPoly_nodal_ne_zero s x
  have hdec := EuclideanDomain.mod_add_div N D
  have hrem : (N % D).degree < s.card := by
    rw [← Lagrange.degree_nodal (v := x)]
    exact Polynomial.degree_mod_lt N Lagrange.nodal_ne_zero
  have heval (i : ι) (hi : i ∈ s) : (N % D).eval (x i) = N.eval (x i) := by
    have hn : D.eval (x i) = 0 := Lagrange.eval_nodal_at_node hi
    have h := congrArg (Polynomial.eval (x i)) hdec
    simpa only [Polynomial.eval_add,Polynomial.eval_mul,hn,zero_mul,add_zero] using h
  change ratPoly N / ratPoly D = ratPoly (N / D) + _
  calc
    ratPoly N / ratPoly D = ratPoly (N / D) + ratPoly (N % D) / ratPoly D := by
      apply (div_eq_iff hD).2
      calc
        ratPoly N = ratPoly (N % D + D * (N / D)) := congrArg ratPoly hdec.symm
        _ = _ := by rw [map_add,map_mul,add_mul,div_mul_cancel₀ _ hD]; ring
    _ = _ := by
      rw [proper_nodal_partial_fractions hx hrem]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      simp only [nodalResidue,heval i hi]

@[simp] lemma ratResidue_add (F G : RatFunc K) : ratResidue (F + G) = ratResidue F + ratResidue G := by
  simp only [ratResidue,residue,map_add,HahnSeries.coeff_add]

@[simp] lemma ratResidue_ratPoly (P : Polynomial K) : ratResidue (ratPoly P) = 0 := by
  rw [ratResidue,ratPoly,ratAtInfinity_poly,residue_poly]

/-- Polynomial insertions in an arbitrary rational function with distinct simple finite poles. -/
theorem nodal_residue_moment {s : Finset ι} {x : ι → K} (hx : Set.InjOn x s)
    (N P : Polynomial K) :
    ratResidue (ratPoly N / ratPoly (Lagrange.nodal s x) * ratPoly P) =
      ∑ i ∈ s, nodalResidue s x N i * P.eval (x i) := by
  rw [nodal_partial_fractions hx N, add_mul, ratResidue_add, ← map_mul, ratResidue_ratPoly, zero_add]
  exact rat_partial_fraction_residue _ _ _ _ rfl P

theorem nodal_residue_sum {s : Finset ι} {x : ι → K} (hx : Set.InjOn x s)
    (N : Polynomial K) :
    ratResidue (ratPoly N / ratPoly (Lagrange.nodal s x)) = ∑ i ∈ s, nodalResidue s x N i := by
  simpa only [map_one,mul_one,Polynomial.eval_one] using nodal_residue_moment hx N 1

/-- Once its numerator and removable-corner poles are identified, their residues sum to |μ|ab. -/
theorem removable_sum_of_reciprocal_eq {σ : Type*} (cells : Finset σ) (a b : K) (c : σ → K)
    {s : Finset ι} {x : ι → K} (hx : Set.InjOn x s) (N : Polynomial K)
    (h : (rationalCornerR cells a b c)⁻¹ = ratPoly N / ratPoly (Lagrange.nodal s x)) :
    ∑ i ∈ s, nodalResidue s x N i = (cells.card : K) * a * b := by
  rw [← nodal_residue_sum hx N, ← h, rat_reciprocal_residue]

omit [DecidableEq ι] in
lemma ratPoly_nodal (s : Finset ι) (x : ι → K) :
    ratPoly (Lagrange.nodal s x) = ∏ i ∈ s, (RatFunc.X - RatFunc.C (x i)) := by
  simp only [Lagrange.nodal,ratPoly,map_prod,map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C]

lemma nodalResidue_nodal {κ : Type*} (s : Finset ι) (x : ι → K) (t : Finset κ) (y : κ → K)
    (i : ι) : nodalResidue s x (Lagrange.nodal t y) i =
      (∏ j ∈ t, (x i - y j)) / ∏ j ∈ s.erase i, (x i - x j) := by
  simp only [nodalResidue,Lagrange.eval_nodal]

theorem product_quotient_residue_moment {κ : Type*} (zeros : Finset κ) (y : κ → K)
    {poles : Finset ι} {x : ι → K} (hx : Set.InjOn x poles) (P : Polynomial K) :
    ratResidue (((∏ j ∈ zeros, (RatFunc.X - RatFunc.C (y j))) /
      (∏ i ∈ poles, (RatFunc.X - RatFunc.C (x i)))) * ratPoly P) =
      ∑ i ∈ poles, ((∏ j ∈ zeros, (x i - y j)) / ∏ j ∈ poles.erase i, (x i - x j)) *
        P.eval (x i) := by
  simpa only [ratPoly_nodal,nodalResidue_nodal] using
    nodal_residue_moment hx (Lagrange.nodal zeros y) P

/-- An identification of the corner function, in finite-product form, suffices for the
removable-corner identity. No degree assumption is needed for its reciprocal. -/
theorem removable_sum_of_corner_product {σ κ : Type*} (cells : Finset σ) (a b : K) (c : σ → K)
    (addable : Finset κ) (x : κ → K) {removable : Finset ι} {y : ι → K}
    (hy : Set.InjOn y removable) (h : rationalCornerR cells a b c =
      (∏ i ∈ removable, (RatFunc.X - RatFunc.C (y i))) /
      (∏ i ∈ addable, (RatFunc.X - RatFunc.C (x i)))) :
    ∑ i ∈ removable, ((∏ j ∈ addable, (y i - x j)) /
      ∏ j ∈ removable.erase i, (y i - y j)) = (cells.card : K) * a * b := by
  have hinv : (rationalCornerR cells a b c)⁻¹ =
      ratPoly (Lagrange.nodal addable x) / ratPoly (Lagrange.nodal removable y) := by
    rw [h,inv_div,ratPoly_nodal,ratPoly_nodal]
  simpa only [nodalResidue_nodal] using
    removable_sum_of_reciprocal_eq cells a b c hy (Lagrange.nodal addable x) hinv

end Mo375271.CornerResidues

end

end FileScopeCornerPartialFractions

-- PartitionCornerProduct
section FileScopePartitionCornerProduct

open scoped BigOperators
open OMA.S_mo_375271
open Mo375271.CornerResidues

namespace Mo375271.Corners

variable {K : Type*} [Field K]

def rowSize (w : List ℕ) (i : ℕ) : ℕ := w[i]?.getD 0

def addedRows (w : List ℕ) : Finset ℕ :=
  insert 0 ((changedRows w).map ⟨Nat.succ, Nat.succ_injective⟩)

theorem prod_cellsOfRowLens_cons {M : Type*} [CommMonoid M]
    (c : ℕ) (w : List ℕ) (f : ℕ × ℕ → M) :
    ∏ b ∈ YoungDiagram.cellsOfRowLens (c :: w), f b =
    (∏ j ∈ Finset.range c, f (0, j)) *
      ∏ b ∈ YoungDiagram.cellsOfRowLens w, f (b.1 + 1, b.2) := by
  rw [YoungDiagram.cellsOfRowLens, Finset.prod_union, Finset.prod_product, Finset.prod_map,
    Finset.prod_singleton]
  · rfl
  apply Finset.disjoint_left.mpr
  rintro b hb hc
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hc
  have h : x.1 + 1 = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp hb).1
  omega

def cellQuotient (F : ℕ → ℕ → K) (b : ℕ × ℕ) : K :=
  F b.1 b.2 * F (b.1+1) (b.2+1) / (F (b.1+1) b.2 * F b.1 (b.2+1))

theorem cellQuotient_row (F : ℕ → ℕ → K) (hF : ∀ i j, F i j ≠ 0) (i c : ℕ) :
    (∏ j ∈ Finset.range c, cellQuotient F (i,j)) =
      F i 0 * F (i+1) c / (F (i+1) 0 * F i c) := by
  induction c with
  | zero => simp [hF, mul_comm]
  | succ c ih =>
    rw [Finset.prod_range_succ, ih, cellQuotient]
    dsimp
    field_simp [hF]

theorem corner_product_all (F : ℕ → ℕ → K) (hF : ∀ i j, F i j ≠ 0) (w : List ℕ) :
    (F 0 0)⁻¹ * (∏ b ∈ YoungDiagram.cellsOfRowLens w, cellQuotient F b) =
      (F 0 (rowSize w 0))⁻¹ *
      ∏ i ∈ Finset.range w.length, F (i+1) (rowSize w i) / F (i+1) (rowSize w (i+1)) := by
  induction w generalizing F with
  | nil => simp [rowSize, YoungDiagram.cellsOfRowLens]
  | cons c w ih =>
    let shifted : ℕ → ℕ → K := fun i j => F (i+1) j
    have hs := ih shifted (fun i j => hF (i+1) j)
    have hs' :
        (F 1 0)⁻¹ * (∏ b ∈ YoungDiagram.cellsOfRowLens w, cellQuotient F (b.1+1,b.2)) =
        (F 1 (rowSize w 0))⁻¹ *
          ∏ i ∈ Finset.range w.length,
            F (i+1+1) (rowSize w i) / F (i+1+1) (rowSize w (i+1)) := hs
    rw [prod_cellsOfRowLens_cons, cellQuotient_row F hF, List.length_cons, Finset.prod_range_succ']
    simp only [rowSize, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      zero_add] at hs' ⊢
    calc
      _ = (F 1 c / F 0 c) * ((F 1 0)⁻¹ *
            (∏ b ∈ YoungDiagram.cellsOfRowLens w, cellQuotient F (b.1+1,b.2))) := by
        field_simp [hF]
      _ = _ := by
        rw [hs']
        ring

theorem corner_product (F : ℕ → ℕ → K) (hF : ∀ i j, F i j ≠ 0) (w : List ℕ) :
    (F 0 0)⁻¹ * (∏ b ∈ YoungDiagram.cellsOfRowLens w, cellQuotient F b) =
      (∏ i ∈ changedRows w, F (i+1) (rowSize w i)) /
        (∏ i ∈ addedRows w, F i (rowSize w i)) := by
  have hn : 0 ∉ (changedRows w).map ⟨Nat.succ, Nat.succ_injective⟩ := by simp
  rw [corner_product_all F hF, addedRows, Finset.prod_insert hn, Finset.prod_map]
  have hmask : (∏ i ∈ Finset.range w.length,
      F (i+1) (rowSize w i) / F (i+1) (rowSize w (i+1))) =
      ∏ i ∈ changedRows w, F (i+1) (rowSize w i) / F (i+1) (rowSize w (i+1)) := by
    rw [changedRows, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : w[i]?.getD 0 = w[i+1]?.getD 0 <;> simp [rowSize, h, hF]
  rw [hmask, Finset.prod_div_distrib]
  change _ = _ / (F 0 (rowSize w 0) * ∏ i ∈ changedRows w, F (i+1) (rowSize w (i+1)))
  ring

def content (a b : K) (x : ℕ × ℕ) : K := (x.1 : K)*a+(x.2 : K)*b

noncomputable def contentFactor (a b : K) (i j : ℕ) : RatFunc K :=
  RatFunc.X - RatFunc.C (content a b (i,j))

theorem contentFactor_ne_zero (a b : K) (i j : ℕ) : contentFactor a b i j ≠ 0 :=
  rat_X_sub_C_ne_zero _

theorem kernel_eq_cellQuotient (a b : K) (x : ℕ × ℕ) :
    rationalKernel a b (content a b x) = cellQuotient (contentFactor a b) x := by
  obtain ⟨i, j⟩ := x
  have ha : content a b (i+1,j) = content a b (i,j)+a := by simp [content]; ring
  have hb : content a b (i,j+1) = content a b (i,j)+b := by simp [content]; ring
  have hab : content a b (i+1,j+1) = content a b (i,j)+a+b := by simp [content]; ring
  unfold rationalKernel cellQuotient contentFactor
  dsimp only
  rw [ha, hb, hab]
  have hd := mul_ne_zero (rat_X_sub_C_ne_zero (content a b (i,j)+a))
    (rat_X_sub_C_ne_zero (content a b (i,j)+b))
  apply (eq_div_iff hd).2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hd]
  simp only [map_add, map_mul]
  ring

theorem registered_corner_product {n : ℕ} (l : Nat.Partition n) (a b : K) :
    rationalCornerR (cells l) a b (content a b) =
      (∏ i ∈ changedRows (rows l),
        (RatFunc.X - RatFunc.C (content a b (i+1,rowSize (rows l) i)))) /
      (∏ i ∈ addedRows (rows l),
        (RatFunc.X - RatFunc.C (content a b (i,rowSize (rows l) i)))) := by
  have hcells : cells l = YoungDiagram.cellsOfRowLens (rows l) := (partitionDiagram_cells l).symm
  have hzero : contentFactor a b 0 0 = RatFunc.X := by simp [contentFactor, content]
  rw [rationalCornerR, hcells]
  simp_rw [kernel_eq_cellQuotient]
  nth_rw 1 [← hzero]
  rw [corner_product _ (contentFactor_ne_zero a b)]
  rfl

theorem registered_location_injective : Function.Injective location := by
  rintro ⟨i,j⟩ ⟨k,m⟩ h
  let V := MvPolynomial (Fin 2) ℚ
  let f (s t : ℕ) : V := (s : V)*MvPolynomial.X 0 + (t : V)*MvPolynomial.X 1
  have hm : algebraMap V Coeff (f i j) = algebraMap V Coeff (f k m) := by
    simpa [f, V, location, t1, t2] using h
  have hpol := (IsFractionRing.injective V Coeff) hm
  have h₁ := congrArg (MvPolynomial.eval (fun x : Fin 2 => if x = 0 then (1:ℚ) else 0)) hpol
  have h₂ := congrArg (MvPolynomial.eval (fun x : Fin 2 => if x = 1 then (1:ℚ) else 0)) hpol
  simp [f, V] at h₁ h₂
  exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)

noncomputable def addNode (w : List ℕ) (i : ℕ) : Coeff := location (i,rowSize w i)

noncomputable def remNode (w : List ℕ) (i : ℕ) : Coeff := location (i+1,rowSize w i)

theorem addNode_injective (w : List ℕ) : Function.Injective (addNode w) := by
  intro i j h
  exact congrArg Prod.fst (registered_location_injective h)

theorem remNode_injective (w : List ℕ) : Function.Injective (remNode w) := by
  intro i j h
  have hp : i+1 = j+1 := congrArg Prod.fst (registered_location_injective h)
  omega

theorem card_cellsOfRowLens (w : List ℕ) : (YoungDiagram.cellsOfRowLens w).card = w.sum := by
  induction w with
  | nil => simp [YoungDiagram.cellsOfRowLens]
  | cons c w ih =>
    have h := sum_cellsOfRowLens_cons c w (fun _ => (1 : ℕ))
    simpa [ih] using h

theorem registered_cells_card {n : ℕ} (l : Nat.Partition n) : (cells l).card = n := by
  have hcells : cells l = YoungDiagram.cellsOfRowLens (rows l) := (partitionDiagram_cells l).symm
  rw [hcells, card_cellsOfRowLens]
  rw [rows, ← Multiset.sum_coe, Multiset.sort_eq, l.parts_sum]

theorem registered_up_moment {n : ℕ} (l : Nat.Partition n) (P : Polynomial Coeff) :
    ratResidue (rationalCornerR (cells l) t1 t2 location * ratPoly P) =
      ∑ i ∈ addedRows (rows l),
      ((∏ j ∈ changedRows (rows l), (addNode (rows l) i - remNode (rows l) j)) /
        ∏ j ∈ (addedRows (rows l)).erase i, (addNode (rows l) i - addNode (rows l) j)) *
          P.eval (addNode (rows l) i) := by
  rw [show location = content t1 t2 from rfl, registered_corner_product]
  exact product_quotient_residue_moment _ (remNode _) (addNode_injective _).injOn P

theorem registered_down_sum {n : ℕ} (l : Nat.Partition n) :
    ∑ i ∈ changedRows (rows l),
      ((∏ j ∈ addedRows (rows l), (remNode (rows l) i - addNode (rows l) j)) /
        ∏ j ∈ (changedRows (rows l)).erase i, (remNode (rows l) i - remNode (rows l) j)) =
    (n : Coeff) * t1 * t2 := by
  simpa only [registered_cells_card] using
    removable_sum_of_corner_product (cells l) t1 t2 (content t1 t2) _ (addNode _)
      (remNode_injective _).injOn (registered_corner_product l t1 t2)

end Mo375271.Corners

end FileScopePartitionCornerProduct

-- TangentInsertion
section FileScopeTangentInsertion

open scoped BigOperators
open OMA.S_mo_375271

namespace Mo375271.Corners

abbrev WeightLattice := ℤ × ℤ
abbrev CharacterRing := AddMonoidAlgebra ℤ WeightLattice
abbrev CharacterField := FractionRing CharacterRing

def axisA : WeightLattice := (1,0)
def axisB : WeightLattice := (0,1)
noncomputable def charMon (v : WeightLattice) : CharacterRing := AddMonoidAlgebra.single v 1
noncomputable def fieldMon (v : WeightLattice) : CharacterField :=
  algebraMap CharacterRing CharacterField (charMon v)

theorem map_charMon (v : WeightLattice) :
    algebraMap CharacterRing CharacterField (charMon v) = fieldMon v := rfl

theorem charMon_add (x y : WeightLattice) : charMon (x+y) = charMon x * charMon y := by
  simp [charMon, AddMonoidAlgebra.single_mul_single]

theorem fieldMon_zero : fieldMon 0 = 1 := by
  simp [fieldMon, charMon, ← AddMonoidAlgebra.one_def]

theorem fieldMon_add (x y : WeightLattice) : fieldMon (x+y) = fieldMon x * fieldMon y := by
  simp [fieldMon, charMon_add]

theorem fieldMon_ne_zero (v : WeightLattice) : fieldMon v ≠ 0 := by
  apply (map_ne_zero_iff _ (IsFractionRing.injective CharacterRing CharacterField)).2
  exact AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero

theorem fieldMon_neg (x : WeightLattice) : fieldMon (-x) = (fieldMon x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← fieldMon_add, neg_add_cancel, fieldMon_zero]

theorem fieldMon_nsmul (n : ℕ) (x : WeightLattice) : fieldMon (n • x) = fieldMon x ^ n := by
  induction n with
  | zero => simp [fieldMon_zero]
  | succ n ih => rw [succ_nsmul, fieldMon_add, ih, pow_succ]

def latticeContent (c : ℕ × ℕ) : WeightLattice := c.1 • axisA + c.2 • axisB

def latticeWeight1 {n : ℕ} (l : Nat.Partition n) (c : ℕ × ℕ) : WeightLattice :=
  (leg l c+1) • axisA + arm l c • (-axisB)

def latticeWeight2 {n : ℕ} (l : Nat.Partition n) (c : ℕ × ℕ) : WeightLattice :=
  leg l c • (-axisA) + (arm l c+1) • axisB

theorem lattice_tangent {n : ℕ} (l : Nat.Partition n) :
    (∑ c ∈ cells l, (charMon (latticeWeight1 l c) + charMon (latticeWeight2 l c))) =
    (∑ c ∈ cells l, charMon (-latticeContent c)) +
      charMon axisA * charMon axisB * (∑ c ∈ cells l, charMon (latticeContent c)) -
      (1-charMon axisA)*(1-charMon axisB)*(∑ c ∈ cells l, charMon (latticeContent c))*
        (∑ c ∈ cells l, charMon (-latticeContent c)) := by
  apply IsFractionRing.injective CharacterRing CharacterField
  simp only [map_sum, map_add, map_sub, map_mul, map_one, map_charMon]
  simp only [latticeWeight1, latticeWeight2, latticeContent, fieldMon_add, fieldMon_nsmul,
    fieldMon_neg, mul_inv, ← inv_pow]
  simpa only [virtualTangent] using
    registered_tangent l (fieldMon axisA) (fieldMon axisB) (fieldMon_ne_zero _) (fieldMon_ne_zero _)

section Marks

variable {A : Type*} [AddCommGroup A]

noncomputable def markHom (f : WeightLattice → A) : CharacterRing →+ A :=
  (Finsupp.liftAddHom (fun v => zmultiplesHom A (f v))).comp
    { toFun := AddMonoidAlgebra.coeff
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

theorem markHom_charMon (f : WeightLattice → A) (v : WeightLattice) :
    markHom f (charMon v) = f v := by
  change (Finsupp.liftAddHom (fun z => zmultiplesHom A (f z))) (Finsupp.single v (1:ℤ)) = f v
  simp

def differenceMark (f : WeightLattice → A) (x : WeightLattice) : A :=
  f (axisA+x) + f (axisB+x) - f x - f ((axisA+axisB)+x)

private theorem double_sum_factor {ι R : Type*} [CommRing R] (s : Finset ι)
    (d : R) (u v : ι → R) :
    (∑ i ∈ s, ∑ j ∈ s, d * (u i*v j)) = d * (∑ i ∈ s, u i) * (∑ j ∈ s, v j) := by
  calc
    _ = ∑ i ∈ s, d * (u i * (∑ j ∈ s, v j)) := by simp only [Finset.mul_sum]
    _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring

theorem split_lattice_tangent {n : ℕ} (l : Nat.Partition n) :
    (∑ c ∈ cells l, (charMon (latticeWeight1 l c) + charMon (latticeWeight2 l c))) =
      (∑ c ∈ cells l, (charMon (-latticeContent c) + charMon ((axisA+axisB)+latticeContent c))) +
      ∑ i ∈ cells l, ∑ j ∈ cells l, differenceMark charMon (latticeContent i + -latticeContent j) := by
  rw [lattice_tangent]
  have hpoint (i j : ℕ × ℕ) :
      differenceMark charMon (latticeContent i + -latticeContent j) =
      (-(1-charMon axisA)*(1-charMon axisB)) *
      (charMon (latticeContent i) * charMon (-latticeContent j)) := by
    simp only [differenceMark, charMon_add]
    ring
  simp_rw [hpoint]
  rw [double_sum_factor]
  simp only [charMon_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem marked_tangent {n : ℕ} (l : Nat.Partition n) (f : WeightLattice → A) :
    (∑ c ∈ cells l, (f (latticeWeight1 l c) + f (latticeWeight2 l c))) =
      (∑ c ∈ cells l, (f (-latticeContent c) + f ((axisA+axisB)+latticeContent c))) +
      ∑ i ∈ cells l, ∑ j ∈ cells l, differenceMark f (latticeContent i + -latticeContent j) := by
  have h := congrArg (markHom f) (split_lattice_tangent l)
  simpa only [differenceMark, map_sum, map_add, map_sub, markHom_charMon] using h

end Marks

section Multiplicative

variable {G : Type*} [CommGroup G]

theorem multiplicative_lattice_tangent {n : ℕ} (l : Nat.Partition n) (f : WeightLattice → G) :
    (∏ c ∈ cells l, (f (latticeWeight1 l c) * f (latticeWeight2 l c))) =
      (∏ c ∈ cells l, (f (-latticeContent c) * f ((axisA+axisB)+latticeContent c))) *
      ∏ i ∈ cells l, ∏ j ∈ cells l,
        (f (axisA + (latticeContent i + -latticeContent j)) *
          f (axisB + (latticeContent i + -latticeContent j))) /
        (f (latticeContent i + -latticeContent j) *
          f ((axisA+axisB) + (latticeContent i + -latticeContent j))) := by
  have h := congrArg Additive.toMul (marked_tangent l (fun v => Additive.ofMul (f v)))
  have cancel (v : G) : Additive.toMul (Additive.ofMul v) = v := rfl
  simpa only [differenceMark, toMul_sum, toMul_add, toMul_sub, div_div, cancel] using h

noncomputable def weigh : WeightLattice →+ Coeff where
  toFun v := (v.1 : Coeff)*t1 + (v.2 : Coeff)*t2
  map_zero' := by simp
  map_add' x y := by simp [add_mul]; ring

theorem weigh_axisA : weigh axisA = t1 := by simp [weigh, axisA]
theorem weigh_axisB : weigh axisB = t2 := by simp [weigh, axisB]

theorem weigh_content (c : ℕ × ℕ) : weigh (latticeContent c) = location c := by
  rw [latticeContent, map_add, map_nsmul, map_nsmul, weigh_axisA, weigh_axisB]
  simp [location, nsmul_eq_mul]

theorem weigh_first {n : ℕ} (l : Nat.Partition n) (c : ℕ × ℕ) :
    weigh (latticeWeight1 l c) = weight1 l c := by
  rw [latticeWeight1, map_add, map_nsmul, map_nsmul, map_neg, weigh_axisA, weigh_axisB]
  simp [weight1, nsmul_eq_mul, sub_eq_add_neg]

theorem weigh_second {n : ℕ} (l : Nat.Partition n) (c : ℕ × ℕ) :
    weigh (latticeWeight2 l c) = weight2 l c := by
  rw [latticeWeight2, map_add, map_nsmul, map_nsmul, map_neg, weigh_axisA, weigh_axisB]
  simp [weight2, nsmul_eq_mul]

theorem registered_multiplicative_tangent {n : ℕ} (l : Nat.Partition n) (g : Coeff → G) :
    (∏ c ∈ cells l, (g (weight1 l c)*g (weight2 l c))) =
      (∏ c ∈ cells l, (g (-location c)*g ((t1+t2)+location c))) *
      ∏ i ∈ cells l, ∏ j ∈ cells l,
        (g (t1+(location i-location j))*g (t2+(location i-location j))) /
        (g (location i-location j)*g ((t1+t2)+(location i-location j))) := by
  simpa only [map_add, map_neg, weigh_content, weigh_first, weigh_second, weigh_axisA, weigh_axisB,
    sub_eq_add_neg] using multiplicative_lattice_tangent l (fun z => g (weigh z))

end Multiplicative

end Mo375271.Corners

end FileScopeTangentInsertion

-- OneBoxEuler
section FileScopeOneBoxEuler

open scoped BigOperators
open OMA.S_mo_375271

namespace Mo375271.Corners

noncomputable section

def kMark {G : Type*} [CommGroup G] (g : Coeff → G) (z : Coeff) : G :=
  (g (t1+z)*g (t2+z))/(g z*g ((t1+t2)+z))

def vMark {G : Type*} [CommGroup G] (g : Coeff → G) (z : Coeff) : G :=
  g (-z)*g ((t1+t2)+z)

def tangentProduct {G : Type*} [CommGroup G] (g : Coeff → G) {n : ℕ}
    (l : Nat.Partition n) : G :=
  ∏ c ∈ cells l, g (weight1 l c)*g (weight2 l c)

theorem oneBox_mark {G : Type*} [CommGroup G] (g : Coeff → G) {m n : ℕ}
    (old : Nat.Partition m) (new : Nat.Partition n) (e : ℕ × ℕ)
    (he : e ∉ cells old) (h : cells new = insert e (cells old)) :
    tangentProduct g new = tangentProduct g old *
      (kMark g 0 * vMark g (location e) *
        ∏ c ∈ cells old, (kMark g (location c-location e)*kMark g (location e-location c))) := by
  have form {s : ℕ} (l : Nat.Partition s) :
      tangentProduct g l = (∏ c ∈ cells l, vMark g (location c)) *
        ∏ i ∈ cells l, ∏ j ∈ cells l, kMark g (location i-location j) :=
    registered_multiplicative_tangent l g
  rw [form, form, h, Finset.prod_insert he, Finset.prod_insert he]
  simp_rw [Finset.prod_insert he]
  rw [sub_self, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ac_rfl

theorem location_next_row (i j : ℕ) : location (i+1,j) = t1+location (i,j) := by
  simp [location]; ring

theorem location_next_col (i j : ℕ) : location (i,j+1) = t2+location (i,j) := by
  simp [location]; ring

theorem location_next_both (i j : ℕ) : location (i+1,j+1) = (t1+t2)+location (i,j) := by
  simp [location]; ring

theorem unit_corner_mark {n : ℕ} (l : Nat.Partition n) (g : Coeff → Coeffˣ) :
    g 0 * (∏ c ∈ cells l, kMark g (location c)) =
      (∏ i ∈ addedRows (rows l), g (addNode (rows l) i)) /
      ∏ i ∈ changedRows (rows l), g (remNode (rows l) i) := by
  let F (i j : ℕ) : Coeff := ↑(g (location (i,j)))
  have hF (i j : ℕ) : F i j ≠ 0 := (g _).ne_zero
  have h := congrArg Inv.inv (corner_product F hF (rows l))
  have hfac (c : ℕ × ℕ) : (cellQuotient F c)⁻¹ = ↑(kMark g (location c)) := by
    rcases c with ⟨i,j⟩
    simp only [cellQuotient, F, kMark, inv_div, Units.val_div_eq_div_val, Units.val_mul,
      location_next_row, location_next_col, add_assoc]
  have hzero : F 0 0 = ↑(g 0) := by simp [F, location]
  have hc : YoungDiagram.cellsOfRowLens (rows l) = cells l := partitionDiagram_cells l
  simp only [mul_inv, inv_inv, ← Finset.prod_inv_distrib, inv_div, hfac, hzero, hc] at h
  apply Units.ext
  simp only [Units.val_mul, Units.val_div_eq_div_val, Units.coe_prod]
  exact h

def unitCornerRatio {n : ℕ} (l : Nat.Partition n) (g : Coeff → Coeffˣ) : Coeffˣ :=
  (∏ i ∈ addedRows (rows l), g (addNode (rows l) i)) /
    ∏ i ∈ changedRows (rows l), g (remNode (rows l) i)

theorem oneBox_corner_mark (g : Coeff → Coeffˣ) {m n : ℕ}
    (old : Nat.Partition m) (new : Nat.Partition n) (e : ℕ × ℕ)
    (he : e ∉ cells old) (h : cells new = insert e (cells old)) :
    tangentProduct g new = tangentProduct g old * (kMark g 0 *
      unitCornerRatio old (fun y => g (y-location e)) *
      unitCornerRatio old (fun y => g ((t1+t2)+location e-y))) := by
  let x := location e
  let f₁ (y : Coeff) := g (y-x)
  let f₂ (y : Coeff) := g ((t1+t2)+x-y)
  have h₁ (y : Coeff) : kMark f₁ y = kMark g (y-x) := by
    simp only [kMark, f₁, add_sub_assoc]
  have h₂ (y : Coeff) : kMark f₂ y = kMark g (x-y) := by
    have e₁ : (t1+t2)+x-(t1+y) = t2+(x-y) := by ring
    have e₂ : (t1+t2)+x-(t2+y) = t1+(x-y) := by ring
    have e₃ : (t1+t2)+x-y = (t1+t2)+(x-y) := by ring
    have e₄ : (t1+t2)+x-((t1+t2)+y) = x-y := by ring
    simp only [kMark, f₂, e₁, e₂, e₃, e₄]
    rw [mul_comm (g (t2+(x-y))), mul_comm (g ((t1+t2)+(x-y)))]
  have b₁ := unit_corner_mark old f₁
  have b₂ := unit_corner_mark old f₂
  change f₁ 0 * _ = unitCornerRatio old f₁ at b₁
  change f₂ 0 * _ = unitCornerRatio old f₂ at b₂
  simp_rw [h₁] at b₁
  simp_rw [h₂] at b₂
  rw [oneBox_mark g old new e he h, Finset.prod_mul_distrib]
  change _ = tangentProduct g old * (kMark g 0 * unitCornerRatio old f₁ * unitCornerRatio old f₂)
  rw [← b₁, ← b₂]
  simp only [vMark, f₁, f₂, zero_sub, sub_zero, x]
  ac_rfl

end
end Mo375271.Corners

end FileScopeOneBoxEuler

-- CornerShapes
section FileScopeCornerShapes

open scoped BigOperators
open OMA.S_mo_375271

namespace Mo375271.Corners

theorem rowSize_diagram (D : YoungDiagram) (i : ℕ) : rowSize D.rowLens i = D.rowLen i := by
  by_cases hi : i < D.rowLens.length
  · rw [rowSize, List.getElem?_eq_getElem hi, Option.getD_some, YoungDiagram.get_rowLens]
  · have hzero : D.rowLen i = 0 := by
      by_contra hz
      have hr := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hz)
      have hc := YoungDiagram.mem_iff_lt_colLen.mp hr
      simp only [YoungDiagram.length_rowLens] at hi
      omega
    simp [rowSize, List.getElem?_eq_none (Nat.le_of_not_gt hi), hzero]

theorem partition_rowSize {n : ℕ} (l : Nat.Partition n) (i : ℕ) :
    rowSize (rows l) i = (partitionDiagram l).rowLen i := by
  rw [← rowSize_diagram, partitionDiagram_rows]

theorem mem_cells_rowSize {n : ℕ} (l : Nat.Partition n) (i j : ℕ) :
    (i,j) ∈ cells l ↔ j < rowSize (rows l) i := by
  rw [← partitionDiagram_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    partition_rowSize]

theorem rowSize_anti {n : ℕ} (l : Nat.Partition n) {i j : ℕ} (h : i ≤ j) :
    rowSize (rows l) j ≤ rowSize (rows l) i := by
  simpa only [partition_rowSize] using (partitionDiagram l).rowLen_anti i j h

theorem mem_changedRows {n : ℕ} (l : Nat.Partition n) (i : ℕ) :
    i ∈ changedRows (rows l) ↔ rowSize (rows l) (i+1) < rowSize (rows l) i := by
  have h : rowSize (rows l) (i+1) ≤ rowSize (rows l) i := rowSize_anti l (Nat.le_succ i)
  simp only [changedRows, Finset.mem_filter, Finset.mem_range]
  change (i < (rows l).length ∧ rowSize (rows l) i ≠ rowSize (rows l) (i+1)) ↔ _
  constructor
  · rintro ⟨_,hne⟩
    omega
  · intro hi
    have hm : i < (rows l).length := by
      by_contra habs
      have hz : rowSize (rows l) i = 0 :=
        by simp [rowSize, List.getElem?_eq_none (Nat.le_of_not_gt habs)]
      omega
    exact ⟨hm, Nat.ne_of_gt hi⟩

theorem zero_addedRows (w : List ℕ) : 0 ∈ addedRows w := Finset.mem_insert_self ..

theorem succ_addedRows (w : List ℕ) (i : ℕ) :
    i+1 ∈ addedRows w ↔ i ∈ changedRows w := by simp [addedRows]

def removedCell (w : List ℕ) (i : ℕ) : ℕ × ℕ := (i,rowSize w i-1)
def addedCell (w : List ℕ) (i : ℕ) : ℕ × ℕ := (i,rowSize w i)

theorem removedCell_mem {n : ℕ} (l : Nat.Partition n) (i : ℕ)
    (hi : i ∈ changedRows (rows l)) : removedCell (rows l) i ∈ cells l := by
  rw [removedCell, mem_cells_rowSize]
  have := (mem_changedRows l i).mp hi
  omega

theorem removedCell_maximal {n : ℕ} (l : Nat.Partition n) (i : ℕ)
    (hi : i ∈ changedRows (rows l)) {z : ℕ × ℕ} (hz : z ∈ cells l)
    (hle : removedCell (rows l) i ≤ z) : z = removedCell (rows l) i := by
  obtain ⟨s,t⟩ := z
  have hs : i ≤ s := hle.1
  have ht : rowSize (rows l) i-1 ≤ t := hle.2
  have hz' := (mem_cells_rowSize l s t).mp hz
  have hd := (mem_changedRows l i).mp hi
  have heq : s = i := by
    by_contra h
    have h' : i+1 ≤ s := by omega
    have := rowSize_anti l h'
    omega
  subst s
  exact Prod.ext rfl (by dsimp [removedCell]; omega)

def predecessorDiagram {n : ℕ} (l : Nat.Partition (n+1)) (i : ℕ)
    (hi : i ∈ changedRows (rows l)) : YoungDiagram where
  cells := (cells l).erase (removedCell (rows l) i)
  isLowerSet := by
    intro y x hxy hy
    have hy' := Finset.mem_erase.mp hy
    apply Finset.mem_erase.mpr
    constructor
    · rintro rfl
      exact hy'.1 (removedCell_maximal l i hi hy'.2 hxy)
    · have hyD : y ∈ (partitionDiagram l).cells := by simpa [partitionDiagram_cells] using hy'.2
      have hxD := (partitionDiagram l).isLowerSet hxy hyD
      simpa [partitionDiagram_cells] using hxD

def ofDiagram (D : YoungDiagram) {n : ℕ} (hc : D.cells.card = n) : Nat.Partition n where
  parts := D.rowLens
  parts_pos {i} h := D.pos_of_mem_rowLens i h
  parts_sum := by
    rw [Multiset.sum_coe, ← card_cellsOfRowLens]
    have hD := congrArg YoungDiagram.cells (@YoungDiagram.ofRowLens_to_rowLens_eq_self D)
    exact (congrArg Finset.card hD).trans hc

theorem ofDiagram_rows (D : YoungDiagram) {n : ℕ} (hc : D.cells.card = n) :
    rows (ofDiagram D hc) = D.rowLens := by
  change ((D.rowLens : Multiset ℕ).sort (· ≥ ·)) = D.rowLens
  rw [Multiset.coe_sort, List.mergeSort_eq_self _ D.rowLens_sorted.pairwise]

theorem ofDiagram_cells (D : YoungDiagram) {n : ℕ} (hc : D.cells.card = n) :
    cells (ofDiagram D hc) = D.cells := by
  have h : cells (ofDiagram D hc) = YoungDiagram.cellsOfRowLens (rows (ofDiagram D hc)) :=
    (partitionDiagram_cells _).symm
  rw [h, ofDiagram_rows]
  exact congrArg YoungDiagram.cells (@YoungDiagram.ofRowLens_to_rowLens_eq_self D)

def predecessor {n : ℕ} (l : Nat.Partition (n+1)) (i : ℕ)
    (hi : i ∈ changedRows (rows l)) : Nat.Partition n :=
  ofDiagram (predecessorDiagram l i hi) (by
    change ((cells l).erase (removedCell (rows l) i)).card = n
    rw [Finset.card_erase_of_mem (removedCell_mem l i hi), registered_cells_card]
    omega)

theorem predecessor_cells {n : ℕ} (l : Nat.Partition (n+1)) (i : ℕ)
    (hi : i ∈ changedRows (rows l)) :
    cells (predecessor l i hi) = (cells l).erase (removedCell (rows l) i) :=
  ofDiagram_cells _ _

theorem predecessor_extension {n : ℕ} (l : Nat.Partition (n+1)) (i : ℕ)
    (hi : i ∈ changedRows (rows l)) :
    removedCell (rows l) i ∉ cells (predecessor l i hi) ∧
      cells l = insert (removedCell (rows l) i) (cells (predecessor l i hi)) := by
  rw [predecessor_cells]
  exact ⟨Finset.notMem_erase _ _, (Finset.insert_erase (removedCell_mem l i hi)).symm⟩

theorem partition_ext_cells {n : ℕ} {p q : Nat.Partition n} (h : cells p = cells q) : p = q := by
  have hd : partitionDiagram p = partitionDiagram q := YoungDiagram.ext (by simpa [partitionDiagram_cells])
  have hr := congrArg YoungDiagram.rowLens hd
  simp only [partitionDiagram_rows] at hr
  apply Nat.Partition.ext
  simpa only [rows, Multiset.sort_eq] using congrArg (fun w : List ℕ => (w : Multiset ℕ)) hr

theorem addedCell_notMem {n : ℕ} (l : Nat.Partition n) (i : ℕ) :
    addedCell (rows l) i ∉ cells l := by simp [addedCell, mem_cells_rowSize]

theorem addedCell_below {n : ℕ} (l : Nat.Partition n) (i : ℕ) (hi : i ∈ addedRows (rows l))
    {z : ℕ × ℕ} (hle : z ≤ addedCell (rows l) i) (hne : z ≠ addedCell (rows l) i) :
    z ∈ cells l := by
  obtain ⟨s,t⟩ := z
  have hs : s ≤ i := hle.1
  have ht : t ≤ rowSize (rows l) i := hle.2
  apply (mem_cells_rowSize l s t).2
  by_cases hsi : s = i
  · subst s
    have htail : t ≠ rowSize (rows l) i := by
      intro heq
      exact hne (Prod.ext rfl heq)
    omega
  · obtain _ | i := i
    · omega
    · have hd := (mem_changedRows l i).mp ((succ_addedRows _ i).mp hi)
      have hs' : s ≤ i := by omega
      have hgreater := rowSize_anti l hs'
      exact ht.trans_lt (hd.trans_le hgreater)

noncomputable def successorDiagram {n : ℕ} (l : Nat.Partition n) (i : ℕ) (hi : i ∈ addedRows (rows l)) :
    YoungDiagram where
  cells := insert (addedCell (rows l) i) (cells l)
  isLowerSet := by
    intro y x hxy hy
    apply Finset.mem_insert.mpr
    by_cases he : x = addedCell (rows l) i
    · exact Or.inl he
    right
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact addedCell_below l i hi hxy he
    · have hyD : y ∈ (partitionDiagram l).cells := by simpa [partitionDiagram_cells] using hy
      have hxD := (partitionDiagram l).isLowerSet hxy hyD
      simpa [partitionDiagram_cells] using hxD

noncomputable def successor {n : ℕ} (l : Nat.Partition n) (i : ℕ)
    (hi : i ∈ addedRows (rows l)) : Nat.Partition (n+1) :=
  ofDiagram (successorDiagram l i hi) (by
    change (insert (addedCell (rows l) i) (cells l)).card = n+1
    rw [Finset.card_insert_of_notMem (addedCell_notMem l i), registered_cells_card])

theorem successor_cells {n : ℕ} (l : Nat.Partition n) (i : ℕ)
    (hi : i ∈ addedRows (rows l)) :
    cells (successor l i hi) = insert (addedCell (rows l) i) (cells l) :=
  ofDiagram_cells _ _

theorem extension_widths {m n : ℕ} (old : Nat.Partition m) (new : Nat.Partition n)
    (e : ℕ × ℕ) (he : e ∉ cells old) (h : cells new = insert e (cells old)) :
    rowSize (rows old) e.1 = e.2 ∧ rowSize (rows new) e.1 = e.2+1 := by
  obtain ⟨r,c⟩ := e
  have hone : (r,c) ∈ cells new := by rw [h]; simp
  have hn := (mem_cells_rowSize new r c).1 hone
  have ho : rowSize (rows old) r ≤ c := Nat.le_of_not_gt (fun ht => he ((mem_cells_rowSize _ _ _).2 ht))
  have hr₁ : rowSize (rows old) r = c := by
    by_contra hne
    have hnt : rowSize (rows old) r < rowSize (rows new) r := by omega
    have ht := (mem_cells_rowSize new r (rowSize (rows old) r)).2 hnt
    rw [h, Finset.mem_insert, mem_cells_rowSize] at ht
    rcases ht with heq | habs
    · exact hne (congrArg Prod.snd heq)
    · omega
  refine ⟨hr₁, ?_⟩
  by_contra hne
  have hnt : c+1 < rowSize (rows new) r := by dsimp only at hne; omega
  have ht := (mem_cells_rowSize new r (c+1)).2 hnt
  rw [h, Finset.mem_insert, mem_cells_rowSize] at ht
  rcases ht with heq | habs
  · have bad := congrArg Prod.snd heq
    dsimp only at bad
    omega
  · omega

theorem extension_other_row {m n : ℕ} (old : Nat.Partition m) (new : Nat.Partition n)
    (e : ℕ × ℕ) (h : cells new = insert e (cells old)) (i : ℕ) (hi : i ≠ e.1) :
    rowSize (rows new) i = rowSize (rows old) i := by
  have mem_eq (j : ℕ) : (i,j) ∈ cells new ↔ (i,j) ∈ cells old := by
    rw [h, Finset.mem_insert]
    exact or_iff_right (fun hh => hi (congrArg Prod.fst hh))
  have h₁ := mem_eq (rowSize (rows new) i)
  have h₂ := mem_eq (rowSize (rows old) i)
  simp only [mem_cells_rowSize] at h₁ h₂
  omega

theorem extension_corners {m n : ℕ} (old : Nat.Partition m) (new : Nat.Partition n)
    (e : ℕ × ℕ) (he : e ∉ cells old) (h : cells new = insert e (cells old)) :
    e.1 ∈ addedRows (rows old) ∧ e.1 ∈ changedRows (rows new) ∧
      addedCell (rows old) e.1 = e ∧ removedCell (rows new) e.1 = e := by
  obtain ⟨r,c⟩ := e
  have hw := extension_widths old new (r,c) he h
  dsimp only at hw ⊢
  have hrem : r ∈ changedRows (rows new) := by
    apply (mem_changedRows new r).mpr
    have hd := extension_other_row old new (r,c) h (r+1) (by simp)
    have ha : rowSize (rows old) (r+1) ≤ rowSize (rows old) r := rowSize_anti old (Nat.le_succ r)
    omega
  have hadd : r ∈ addedRows (rows old) := by
    obtain _ | r := r
    · exact zero_addedRows _
    · apply (succ_addedRows _ r).mpr
      apply (mem_changedRows old r).mpr
      have hd := extension_other_row old new (r+1,c) h r (by simp)
      have ha : rowSize (rows new) (r+1) ≤ rowSize (rows new) r := rowSize_anti new (Nat.le_succ r)
      omega
  exact ⟨hadd, hrem, Prod.ext rfl hw.1, Prod.ext rfl (by simp [removedCell, hw.2])⟩

theorem successor_row_removable {n : ℕ} (l : Nat.Partition n) (i : ℕ)
    (hi : i ∈ addedRows (rows l)) : i ∈ changedRows (rows (successor l i hi)) :=
  (extension_corners l _ _ (addedCell_notMem l i) (successor_cells l i hi)).2.1

theorem predecessor_row_addable {n : ℕ} (l : Nat.Partition (n+1)) (i : ℕ)
    (hi : i ∈ changedRows (rows l)) : i ∈ addedRows (rows (predecessor l i hi)) :=
  (extension_corners _ l _ (predecessor_extension l i hi).1 (predecessor_extension l i hi).2).1

theorem predecessor_successor {n : ℕ} (l : Nat.Partition n) (i : ℕ)
    (hi : i ∈ addedRows (rows l)) :
    predecessor (successor l i hi) i (successor_row_removable l i hi) = l := by
  apply partition_ext_cells
  have hx := (extension_corners l _ _ (addedCell_notMem l i) (successor_cells l i hi)).2.2.2
  change removedCell (rows (successor l i hi)) i = addedCell (rows l) i at hx
  rw [predecessor_cells, hx, successor_cells, Finset.erase_insert (addedCell_notMem l i)]

theorem successor_predecessor {n : ℕ} (l : Nat.Partition (n+1)) (i : ℕ)
    (hi : i ∈ changedRows (rows l)) :
    successor (predecessor l i hi) i (predecessor_row_addable l i hi) = l := by
  apply partition_ext_cells
  have he := predecessor_extension l i hi
  have hx := (extension_corners _ l _ he.1 he.2).2.2.1
  change addedCell (rows (predecessor l i hi)) i = removedCell (rows l) i at hx
  rw [successor_cells, hx, ← he.2]

abbrev UpEdges (n : ℕ) := Σ l : Nat.Partition n, ↥(addedRows (rows l))
abbrev DownEdges (n : ℕ) := Σ l : Nat.Partition (n+1), ↥(changedRows (rows l))

private theorem sigma_row_ext {α : Type*} {f : α → Finset ℕ}
    {p q : α} {i : ↥(f p)} {j : ↥(f q)}
    (h : p=q) (hi : i.val=j.val) : (⟨p,i⟩ : Σ x, ↥(f x)) = ⟨q,j⟩ := by
  subst q
  exact congrArg (Sigma.mk p) (Subtype.ext hi)

noncomputable def edgeEquiv (n : ℕ) : UpEdges n ≃ DownEdges n where
  toFun edge := ⟨successor edge.1 edge.2.val edge.2.property,
    ⟨edge.2.val, successor_row_removable _ _ _⟩⟩
  invFun edge := ⟨predecessor edge.1 edge.2.val edge.2.property,
    ⟨edge.2.val, predecessor_row_addable _ _ _⟩⟩
  left_inv := by
    rintro ⟨p,⟨i, hi⟩⟩
    dsimp only
    apply sigma_row_ext (f := fun q : Nat.Partition n => addedRows (rows q))
    · exact predecessor_successor p i hi
    · rfl
  right_inv := by
    rintro ⟨p,⟨i, hi⟩⟩
    dsimp only
    apply sigma_row_ext (f := fun q : Nat.Partition (n+1) => changedRows (rows q))
    · exact successor_predecessor p i hi
    · rfl

end Mo375271.Corners

end FileScopeCornerShapes

-- CornerEulerWeights
section FileScopeCornerEulerWeights

open scoped BigOperators
open OMA.S_mo_375271

namespace Mo375271.Corners

noncomputable section

def upWeight {n : ℕ} (l : Nat.Partition n) (i : ℕ) : Coeff :=
  (∏ j ∈ changedRows (rows l), (addNode (rows l) i-remNode (rows l) j)) /
    ∏ j ∈ (addedRows (rows l)).erase i, (addNode (rows l) i-addNode (rows l) j)

def downWeight {n : ℕ} (l : Nat.Partition n) (i : ℕ) : Coeff :=
  (∏ j ∈ addedRows (rows l), (remNode (rows l) i-addNode (rows l) j)) /
    ∏ j ∈ (changedRows (rows l)).erase i, (remNode (rows l) i-remNode (rows l) j)

def boundaryEval {n : ℕ} (l : Nat.Partition n) (y : Coeff) : Coeff :=
  (∏ j ∈ addedRows (rows l), (y-addNode (rows l) j)) /
    ∏ j ∈ changedRows (rows l), (y-remNode (rows l) j)

theorem add_rem_distinct {n : ℕ} (l : Nat.Partition n) (i j : ℕ)
    (hj : j ∈ changedRows (rows l)) : addNode (rows l) i ≠ remNode (rows l) j := by
  intro he
  have e := registered_location_injective he
  have e₁ : i=j+1 := congrArg Prod.fst e
  have e₂ : rowSize (rows l) i=rowSize (rows l) j := congrArg Prod.snd e
  rw [e₁] at e₂
  have hd := (mem_changedRows l j).mp hj
  omega

theorem elevated_ne_add {n : ℕ} (l : Nat.Partition n) (i j : ℕ) :
    (t1+t2)+addNode (rows l) i ≠ addNode (rows l) j := by
  intro he
  rw [addNode, ← location_next_both] at he
  have e := registered_location_injective he
  have e₁ : i+1=j := congrArg Prod.fst e
  have e₂ : rowSize (rows l) i+1=rowSize (rows l) j := congrArg Prod.snd e
  rw [← e₁] at e₂
  have ha : rowSize (rows l) (i+1) ≤ rowSize (rows l) i := rowSize_anti l (Nat.le_succ i)
  omega

theorem elevated_ne_rem {n : ℕ} (l : Nat.Partition n) (i j : ℕ) :
    (t1+t2)+addNode (rows l) i ≠ remNode (rows l) j := by
  intro he
  rw [addNode, ← location_next_both] at he
  have e := registered_location_injective he
  have e₁ : i+1=j+1 := congrArg Prod.fst e
  have e₂ : rowSize (rows l) i+1=rowSize (rows l) j := congrArg Prod.snd e
  have hij : i=j := by omega
  subst j
  omega

theorem t1_ne : t1 ≠ 0 := by
  intro h
  have he : location (1,0) = location (0,0) := by simpa [location] using h
  have ha : (1:ℕ)=0 := congrArg Prod.fst (registered_location_injective he)
  omega

theorem t2_ne : t2 ≠ 0 := by
  intro h
  have he : location (0,1) = location (0,0) := by simpa [location] using h
  have ha : (1:ℕ)=0 := congrArg Prod.snd (registered_location_injective he)
  omega

theorem t12_ne : t1+t2 ≠ 0 := by
  intro h
  have he : location (1,1) = location (0,0) := by simpa [location] using h
  have ha : (1:ℕ)=0 := congrArg Prod.fst (registered_location_injective he)
  omega

theorem weight1_ne {n : ℕ} (l : Nat.Partition n) (c : ℕ × ℕ) : weight1 l c ≠ 0 := by
  intro h
  have he : location (leg l c+1,0) = location (0,arm l c) := by
    simpa [location] using sub_eq_zero.mp h
  have ha : leg l c+1=0 := congrArg Prod.fst (registered_location_injective he)
  omega

theorem weight2_ne {n : ℕ} (l : Nat.Partition n) (c : ℕ × ℕ) : weight2 l c ≠ 0 := by
  intro h
  have he : location (leg l c,0) = location (0,arm l c+1) := by
    simp [location]
    simp [weight2] at h
    linear_combination -h
  have ha : 0=arm l c+1 := congrArg Prod.snd (registered_location_injective he)
  omega

def eulerProduct {n : ℕ} (l : Nat.Partition n) : Coeff :=
  ∏ c ∈ cells l, weight1 l c*weight2 l c

theorem eulerProduct_ne {n : ℕ} (l : Nat.Partition n) : eulerProduct l ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun c _ => mul_ne_zero (weight1_ne l c) (weight2_ne l c))

def punctured (z : Coeff) : Coeff := if z = 0 then 1 else z

theorem punctured_ne (z : Coeff) : punctured z ≠ 0 := by
  by_cases h : z=0 <;> simp [punctured,h]

def eulerMark (z : Coeff) : Coeffˣ := Units.mk0 (punctured z) (punctured_ne z)

theorem marked_tangent_val {n : ℕ} (l : Nat.Partition n) :
    ↑(tangentProduct eulerMark l) = eulerProduct l := by
  simp only [tangentProduct, eulerProduct, Units.coe_prod, Units.val_mul, eulerMark, Units.val_mk0]
  apply Finset.prod_congr rfl
  intro c _
  simp [punctured, weight1_ne, weight2_ne]

theorem eulerMark_k_zero : ↑(kMark eulerMark 0) = t1*t2/(t1+t2) := by
  simp [kMark, eulerMark, punctured, t1_ne, t2_ne, t12_ne]

theorem reverse_product {ι : Type*} (s : Finset ι) (f : ι → Coeff) (x : Coeff)
    (hf : ∀ i ∈ s, f i ≠ x) :
    (∏ i ∈ s, punctured (f i-x)) = (-1:Coeff)^s.card * ∏ i ∈ s, (x-f i) := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp [punctured, sub_ne_zero.mpr (hf i hi)]

theorem added_erase_card (w : List ℕ) (i : ℕ) (hi : i ∈ addedRows w) :
    ((addedRows w).erase i).card = (changedRows w).card := by
  have hn : 0 ∉ (changedRows w).map ⟨Nat.succ,Nat.succ_injective⟩ := by simp
  rw [Finset.card_erase_of_mem hi, addedRows, Finset.card_insert_of_notMem hn, Finset.card_map]
  omega

theorem corner_left_euler {n : ℕ} (l : Nat.Partition n) (i : ℕ) (hi : i ∈ addedRows (rows l)) :
    ↑(unitCornerRatio l (fun y => eulerMark (y-addNode (rows l) i))) * upWeight l i = 1 := by
  let w := rows l
  let x := addNode w i
  have hd (j : ℕ) (hj : j ∈ (addedRows w).erase i) : addNode w j ≠ x :=
    fun h => (Finset.mem_erase.mp hj).1 (addNode_injective w h)
  have hn (j : ℕ) (hj : j ∈ changedRows w) : remNode w j ≠ x :=
    Ne.symm (add_rem_distinct l i j hj)
  have hprodD : (∏ j ∈ (addedRows w).erase i, (x-addNode w j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr (Ne.symm (hd j hj)))
  have hprodN : (∏ j ∈ changedRows w, (x-remNode w j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr (Ne.symm (hn j hj)))
  have eraseprod : (∏ j ∈ addedRows w, punctured (addNode w j-x)) =
      ∏ j ∈ (addedRows w).erase i, punctured (addNode w j-x) := by
    rw [← (addedRows w).prod_erase_mul (fun j => punctured (addNode w j-x)) hi]
    simp [x, punctured]
  simp only [unitCornerRatio, Units.val_div_eq_div_val, Units.coe_prod, eulerMark, Units.val_mk0,
    upWeight]
  change ((∏ j ∈ addedRows w, punctured (addNode w j-x)) /
    (∏ j ∈ changedRows w, punctured (remNode w j-x))) *
    ((∏ j ∈ changedRows w, (x-remNode w j)) / ∏ j ∈ (addedRows w).erase i, (x-addNode w j)) = 1
  rw [eraseprod, reverse_product _ _ _ hd, reverse_product _ _ _ hn, added_erase_card w i hi]
  field_simp

theorem corner_right_euler {n : ℕ} (l : Nat.Partition n) (i : ℕ) :
    ↑(unitCornerRatio l (fun y => eulerMark ((t1+t2)+addNode (rows l) i-y))) =
      boundaryEval l ((t1+t2)+addNode (rows l) i) := by
  simp only [unitCornerRatio, boundaryEval, Units.val_div_eq_div_val, Units.coe_prod, eulerMark,
    Units.val_mk0]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    simp [punctured, sub_ne_zero.mpr (elevated_ne_add l i j)]
  · apply Finset.prod_congr rfl
    intro j _
    simp [punctured, sub_ne_zero.mpr (elevated_ne_rem l i j)]

theorem euler_transition_eval {m n : ℕ} (old : Nat.Partition m) (new : Nat.Partition n)
    (e : ℕ × ℕ) (he : e ∉ cells old) (h : cells new = insert e (cells old)) :
    eulerProduct new * upWeight old e.1 =
      eulerProduct old * (t1*t2/(t1+t2)) * boundaryEval old ((t1+t2)+location e) := by
  have hc := extension_corners old new e he h
  have hx : addNode (rows old) e.1 = location e := congrArg location hc.2.2.1
  have g := congrArg (fun u : Coeffˣ => (u:Coeff)) (oneBox_corner_mark eulerMark old new e he h)
  simp only [Units.val_mul, marked_tangent_val, eulerMark_k_zero] at g
  rw [← hx, corner_right_euler] at g
  rw [g, ← hx]
  have hleft := corner_left_euler old e.1 hc.1
  linear_combination eulerProduct old * (t1*t2/(t1+t2)) *
    boundaryEval old ((t1+t2)+addNode (rows old) e.1) * hleft

end
end Mo375271.Corners

end FileScopeCornerEulerWeights

-- CornerGrowth
section FileScopeCornerGrowth

open scoped BigOperators
open OMA.S_mo_375271
open Mo375271.CornerResidues

namespace Mo375271.Corners

noncomputable section

def nodeLinear (z : Coeff) : Polynomial Coeff := Polynomial.X - Polynomial.C z
def numeratorPoly {n : ℕ} (l : Nat.Partition n) : Polynomial Coeff :=
  Lagrange.nodal (changedRows (rows l)) (remNode (rows l))
def denominatorPoly {n : ℕ} (l : Nat.Partition n) : Polynomial Coeff :=
  Lagrange.nodal (addedRows (rows l)) (addNode (rows l))

theorem rational_nodeLinear (z : Coeff) :
    ratPoly (nodeLinear z) = RatFunc.X - RatFunc.C z := by
  simp only [nodeLinear, ratPoly, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem rational_nodeLinear_ne (z : Coeff) : ratPoly (nodeLinear z) ≠ 0 := by
  rw [rational_nodeLinear]
  exact rat_X_sub_C_ne_zero z

theorem marked_kernel_quotient (x : Coeff) :
    rationalKernel t1 t2 x =
      ratPoly (nodeLinear x) * ratPoly (nodeLinear ((t1+t2)+x)) /
      (ratPoly (nodeLinear (t1+x)) * ratPoly (nodeLinear (t2+x))) := by
  simp only [rational_nodeLinear, rationalKernel]
  rw [add_comm t1 x, add_comm t2 x]
  have hd := mul_ne_zero (rat_X_sub_C_ne_zero (x+t1)) (rat_X_sub_C_ne_zero (x+t2))
  apply (eq_div_iff hd).2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hd]
  simp only [map_add, map_mul]
  ring

theorem ratio_of_node_polynomials {n : ℕ} (l : Nat.Partition n) :
    rationalCornerR (cells l) t1 t2 location = ratPoly (numeratorPoly l) / ratPoly (denominatorPoly l) := by
  rw [show location = content t1 t2 from rfl, registered_corner_product, numeratorPoly, denominatorPoly,
    ratPoly_nodal, ratPoly_nodal]
  rfl

private theorem cancel_common_node {F : Type*} [Field F]
    (y t dn u d a b x : F) (hy : y ≠ 0) (hdn : dn ≠ 0) (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : y*t/dn = u/d*(x*y/(a*b))) : t*d*a*b = u*dn*x := by
  field_simp [hy, hdn, hd, ha, hb] at h
  linear_combination h

theorem downWeight_eval {m n : ℕ} (old : Nat.Partition m) (new : Nat.Partition n)
    (e : ℕ × ℕ) (he : e ∉ cells old) (h : cells new = insert e (cells old)) :
    downWeight new e.1 = (t1*t2/(t1+t2)) * boundaryEval old ((t1+t2)+location e) := by
  let x := location e
  let y := (t1+t2)+x
  let T := Lagrange.nodal ((changedRows (rows new)).erase e.1) (remNode (rows new))
  have hc := extension_corners old new e he h
  have hw := extension_widths old new e he h
  have hx : addNode (rows old) e.1 = x := congrArg location hc.2.2.1
  have hy : remNode (rows new) e.1 = y := by
    rw [remNode, hw.2, location_next_both]
  have hfac : numeratorPoly new = nodeLinear y * T := by
    rw [numeratorPoly, Lagrange.nodal_eq_mul_nodal_erase (v := remNode (rows new)) hc.2.1, hy]
    rfl
  have hstep : ratPoly (nodeLinear y) * ratPoly T / ratPoly (denominatorPoly new) =
      ratPoly (numeratorPoly old) / ratPoly (denominatorPoly old) *
      (ratPoly (nodeLinear x)*ratPoly (nodeLinear y) /
        (ratPoly (nodeLinear (t1+x))*ratPoly (nodeLinear (t2+x)))) := by
    rw [← map_mul, ← hfac, ← ratio_of_node_polynomials, ← ratio_of_node_polynomials,
      ← marked_kernel_quotient, rationalCornerR, rationalCornerR, h, Finset.prod_insert he]
    dsimp [x]
    ring
  have ht := cancel_common_node _ _ _ _ _ _ _ _ (rational_nodeLinear_ne y)
    (ratPoly_nodal_ne_zero _ _) (ratPoly_nodal_ne_zero _ _)
    (rational_nodeLinear_ne _) (rational_nodeLinear_ne _) hstep
  have hp : T * denominatorPoly old * nodeLinear (t1+x) * nodeLinear (t2+x) =
      numeratorPoly old * denominatorPoly new * nodeLinear x := by
    apply IsFractionRing.injective (Polynomial Coeff) (RatFunc Coeff)
    simpa only [map_mul, ratPoly, denominatorPoly] using ht
  have hv := congrArg (Polynomial.eval y) hp
  simp only [Polynomial.eval_mul, nodeLinear, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hv
  have hya : y-(t1+x) = t2 := by dsimp [y]; ring
  have hyb : y-(t2+x) = t1 := by dsimp [y]; ring
  have hyx : y-x = t1+t2 := by dsimp [y]; ring
  rw [hya, hyb, hyx] at hv
  have ht_ne : T.eval y ≠ 0 := by
    rw [show T.eval y = ∏ j ∈ (changedRows (rows new)).erase e.1, (y-remNode (rows new) j)
      from Lagrange.eval_nodal]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    rw [← hy]
    exact fun heq => (Finset.mem_erase.mp hj).1 ((remNode_injective _ heq).symm)
  have hn_ne : (numeratorPoly old).eval y ≠ 0 := by
    rw [numeratorPoly, Lagrange.eval_nodal]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply sub_ne_zero.mpr
    change (t1+t2)+x ≠ remNode _ _
    rw [← hx]
    exact elevated_ne_rem old _ _
  have hd : downWeight new e.1 = (denominatorPoly new).eval y / T.eval y := by
    simp only [downWeight, denominatorPoly, T, Lagrange.eval_nodal, hy]
  have hb : boundaryEval old y = (denominatorPoly old).eval y / (numeratorPoly old).eval y := by
    simp only [boundaryEval, denominatorPoly, numeratorPoly, Lagrange.eval_nodal]
  change downWeight new e.1 = (t1*t2/(t1+t2))*boundaryEval old y
  rw [hd, hb]
  field_simp [ht_ne, hn_ne, t12_ne]
  linear_combination -hv

theorem euler_transition {m n : ℕ} (old : Nat.Partition m) (new : Nat.Partition n)
    (e : ℕ × ℕ) (he : e ∉ cells old) (h : cells new = insert e (cells old)) :
    eulerProduct new * upWeight old e.1 = eulerProduct old * downWeight new e.1 := by
  rw [downWeight_eval old new e he h, ← mul_assoc, euler_transition_eval old new e he h]

def endpointMass : (n : ℕ) → Nat.Partition n → Coeff
  | 0, _ => 1
  | n+1, l => ∑ i : ↥(changedRows (rows l)),
      endpointMass n (predecessor l i.val i.property) * upWeight (predecessor l i.val i.property) i.val

theorem endpointMass_exact (n : ℕ) (l : Nat.Partition n) :
    endpointMass n l = (n.factorial:Coeff) * (t1*t2)^n / eulerProduct l := by
  induction n with
  | zero =>
    have hem : cells l = ∅ := Finset.card_eq_zero.mp (registered_cells_card l)
    simp [endpointMass, eulerProduct, hem]
  | succ n ih =>
    rw [endpointMass]
    simp_rw [ih]
    have hsum : (∑ i : ↥(changedRows (rows l)), downWeight l i.val) =
        ((n+1:ℕ):Coeff)*t1*t2 := by
      rw [Finset.sum_coe_sort _ (downWeight l)]
      exact registered_down_sum l
    calc
      _ = ∑ i : ↥(changedRows (rows l)),
          ((n.factorial:Coeff)*(t1*t2)^n/eulerProduct l) * downWeight l i.val := by
        apply Finset.sum_congr rfl
        intro i _
        let p := predecessor l i.val i.property
        have he := predecessor_extension l i.val i.property
        have ht := euler_transition p l _ he.1 he.2
        change eulerProduct l*upWeight p i.val = eulerProduct p*downWeight l i.val at ht
        change (n.factorial:Coeff)*(t1*t2)^n/eulerProduct p*upWeight p i.val = _
        field_simp [eulerProduct_ne l, eulerProduct_ne p]
        linear_combination (n.factorial:Coeff)*(t1*t2)^n * ht
      _ = _ := by
        rw [← Finset.mul_sum, hsum, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        ring

theorem reindex_edges {A : Type*} [AddCommMonoid A] (n : ℕ) (f : DownEdges n → A) :
    (∑ p : Nat.Partition n, ∑ i : ↥(addedRows (rows p)), f (edgeEquiv n ⟨p,i⟩)) =
      ∑ q : Nat.Partition (n+1), ∑ i : ↥(changedRows (rows q)), f ⟨q,i⟩ := by
  simpa only [Fintype.sum_sigma] using (edgeEquiv n).sum_comp f

theorem forward_endpointMass (n : ℕ) (F : Nat.Partition (n+1) → Coeff) :
    (∑ q : Nat.Partition (n+1), endpointMass (n+1) q * F q) =
    ∑ p : Nat.Partition n, endpointMass n p *
      ∑ i : ↥(addedRows (rows p)), upWeight p i.val * F (successor p i.val i.property) := by
  let f (edge : DownEdges n) :=
    endpointMass n (predecessor edge.1 edge.2.val edge.2.property) *
      upWeight (predecessor edge.1 edge.2.val edge.2.property) edge.2.val * F edge.1
  calc
    _ = ∑ q : Nat.Partition (n+1), ∑ i : ↥(changedRows (rows q)), f ⟨q,i⟩ := by
      simp only [endpointMass, Finset.sum_mul, f]
    _ = _ := by
      rw [← reindex_edges n f]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [f, edgeEquiv, Equiv.coe_fn_mk, predecessor_successor, mul_assoc]

theorem forward_euler_sum (n : ℕ) (F : Nat.Partition (n+1) → Coeff) :
    ((n+1:ℕ):Coeff)*(t1*t2)*(∑ q : Nat.Partition (n+1), F q/eulerProduct q) =
      ∑ p : Nat.Partition n,
        (∑ i : ↥(addedRows (rows p)), upWeight p i.val * F (successor p i.val i.property)) /
          eulerProduct p := by
  let C : Coeff := (n.factorial:Coeff)*(t1*t2)^n
  have hC : C ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)
    (pow_ne_zero _ (mul_ne_zero t1_ne t2_ne))
  apply mul_left_cancel₀ hC
  calc
    _ = ∑ q : Nat.Partition (n+1), endpointMass (n+1) q * F q := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [endpointMass_exact, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      dsimp only [C]
      ring
    _ = _ := by
      rw [forward_endpointMass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [endpointMass_exact]
      dsimp only [C]
      ring

theorem forward_polynomial_residue (n : ℕ) (F : Nat.Partition (n+1) → Coeff)
    (P : Nat.Partition n → Polynomial Coeff)
    (h : ∀ (p : Nat.Partition n) (i : ↥(addedRows (rows p))),
      F (successor p i.val i.property) = (P p).eval (addNode (rows p) i.val)) :
    ((n+1:ℕ):Coeff)*(t1*t2)*(∑ q : Nat.Partition (n+1), F q/eulerProduct q) =
      ∑ p : Nat.Partition n,
        ratResidue (rationalCornerR (cells p) t1 t2 location * ratPoly (P p))/eulerProduct p := by
  rw [forward_euler_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply congrArg (· / eulerProduct p)
  simp_rw [h]
  rw [Finset.sum_coe_sort _ (fun i => upWeight p i * (P p).eval (addNode (rows p) i)),
    registered_up_moment]
  rfl

end
end Mo375271.Corners

end FileScopeCornerGrowth

-- PartitionHistory
section FileScopePartitionHistory

open scoped BigOperators
open OMA.S_mo_375271

namespace Mo375271.Corners

noncomputable section

def History : (n : ℕ) → Nat.Partition n → Type
  | 0, _ => PUnit
  | n+1, l => Σ i : ↥(changedRows (rows l)), History n (predecessor l i.val i.property)

instance historyFintype : (n : ℕ) → (l : Nat.Partition n) → Fintype (History n l)
  | 0, _ => inferInstanceAs (Fintype PUnit)
  | n+1, l =>
    letI (i : ↥(changedRows (rows l))) : Fintype (History n (predecessor l i.val i.property)) :=
      historyFintype n (predecessor l i.val i.property)
    inferInstanceAs (Fintype (Σ i : ↥(changedRows (rows l)), History n (predecessor l i.val i.property)))


def historyWeight : {n : ℕ} → {l : Nat.Partition n} → History n l → Coeff
  | 0, _, _ => 1
  | n+1, l, h => historyWeight (n := n) (l := predecessor l h.1.val h.1.property) h.2 *
      upWeight (predecessor l h.1.val h.1.property) h.1.val

def historyCells : {n : ℕ} → {l : Nat.Partition n} → History n l → Fin n → ℕ × ℕ
  | 0, _, _ => Fin.elim0
  | n+1, l, h => Fin.cons (removedCell (rows l) h.1.val)
      (historyCells (n := n) (l := predecessor l h.1.val h.1.property) h.2)

theorem sum_histories_succ {A : Type*} [AddCommMonoid A] {n : ℕ}
    (l : Nat.Partition (n+1)) (f : History (n+1) l → A) :
    (∑ h : History (n+1) l, f h) =
      ∑ i : ↥(changedRows (rows l)), ∑ hp : History n (predecessor l i.val i.property), f ⟨i,hp⟩ := by
  apply Fintype.sum_sigma

theorem historyWeight_sum (n : ℕ) (l : Nat.Partition n) :
    (∑ h : History n l, historyWeight (l := l) h) = endpointMass n l := by
  induction n with
  | zero =>
    change (∑ _ : PUnit, (1:Coeff)) = 1
    simp
  | succ n ih =>
    rw [sum_histories_succ, endpointMass]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ hp : History n (predecessor l i.val i.property),
      historyWeight (l := predecessor l i.val i.property) hp * upWeight (predecessor l i.val i.property) i.val) = _
    rw [← Finset.sum_mul, ih]

theorem historyCells_range (n : ℕ) (l : Nat.Partition n) (h : History n l) (c : ℕ × ℕ) :
    (∃ i : Fin n, historyCells (l := l) h i=c) ↔ c ∈ cells l := by
  induction n with
  | zero =>
    have he : cells l = ∅ := Finset.card_eq_zero.mp (registered_cells_card l)
    simp [he]
  | succ n ih =>
    obtain ⟨r, hp⟩ := h
    have he := predecessor_extension l r.val r.property
    rw [Fin.exists_fin_succ, he.2, Finset.mem_insert]
    change (removedCell (rows l) r.val=c ∨
      ∃ i : Fin n, historyCells (l := predecessor l r.val r.property) hp i=c) ↔ _
    rw [ih]
    tauto

theorem historyCells_mem {n : ℕ} {l : Nat.Partition n} (h : History n l) (i : Fin n) :
    historyCells (l := l) h i ∈ cells l :=
  (historyCells_range n l h _).mp ⟨i,rfl⟩

theorem historyCells_image {n : ℕ} {l : Nat.Partition n} (h : History n l) :
    Finset.univ.image (historyCells (l := l) h) = cells l := by
  ext c
  simpa only [Finset.mem_image, Finset.mem_univ, true_and] using historyCells_range n l h c

theorem historyCells_injective (n : ℕ) (l : Nat.Partition n) (h : History n l) :
    Function.Injective (historyCells (l := l) h) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    obtain ⟨r,hp⟩ := h
    let p := predecessor l r.val r.property
    have he := (predecessor_extension l r.val r.property).1
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun _ => rfl
    · change removedCell (rows l) r.val = historyCells (l := p) hp _ → _
      intro eq
      exact False.elim (he (eq ▸ historyCells_mem (l := p) hp j))
    · change historyCells (l := p) hp _ = removedCell (rows l) r.val → _
      intro eq
      exact False.elim (he (eq ▸ historyCells_mem (l := p) hp i))
    · exact fun eq => congrArg Fin.succ (ih p hp eq)

def historyCellEquiv {n : ℕ} {l : Nat.Partition n} (h : History n l) : Fin n ≃ ↥(cells l) :=
  Equiv.ofBijective (fun i => ⟨historyCells (l := l) h i, historyCells_mem h i⟩)
    ⟨fun _ _ he => historyCells_injective n l h (congrArg Subtype.val he),
      fun c => by
        obtain ⟨i, hi⟩ := (historyCells_range n l h c.val).mpr c.property
        exact ⟨i, Subtype.ext hi⟩⟩

theorem historyWeight_sum_exact (n : ℕ) (l : Nat.Partition n) :
    (∑ h : History n l, historyWeight (l := l) h) =
      (n.factorial:Coeff)*(t1*t2)^n/eulerProduct l := by
  rw [historyWeight_sum, endpointMass_exact]

theorem sum_historyCells {A : Type*} [AddCommMonoid A] {n : ℕ}
    {l : Nat.Partition n} (h : History n l) (f : ℕ × ℕ → A) :
    (∑ i : Fin n, f (historyCells (l := l) h i)) = ∑ c ∈ cells l, f c := by
  rw [← Finset.sum_coe_sort (cells l) f]
  exact (historyCellEquiv h).sum_comp (fun c => f c.val)

theorem product_historyCells {A : Type*} [CommMonoid A] {n : ℕ}
    {l : Nat.Partition n} (h : History n l) (f : ℕ × ℕ → A) :
    (∏ i : Fin n, f (historyCells (l := l) h i)) = ∏ c ∈ cells l, f c := by
  rw [← Finset.prod_coe_sort (cells l) f]
  exact (historyCellEquiv h).prod_comp (fun c => f c.val)

def extendHistory {n : ℕ} (p : Nat.Partition n) (i : ↥(addedRows (rows p))) (h : History n p) :
    History (n+1) (successor p i.val i.property) :=
  ⟨⟨i.val, successor_row_removable p i.val i.property⟩,
    cast (congrArg (History n) (predecessor_successor p i.val i.property).symm) h⟩

private theorem historyWeight_cast {n : ℕ} {p q : Nat.Partition n} (e : p=q) (h : History n p) :
    historyWeight (l := q) (cast (congrArg (History n) e) h) = historyWeight (l := p) h := by
  subst q
  rfl

private theorem historyCells_cast {n : ℕ} {p q : Nat.Partition n} (e : p=q) (h : History n p) :
    historyCells (l := q) (cast (congrArg (History n) e) h) = historyCells (l := p) h := by
  subst q
  rfl

theorem extendHistory_weight {n : ℕ} (p : Nat.Partition n) (i : ↥(addedRows (rows p)))
    (h : History n p) :
    historyWeight (l := successor p i.val i.property) (extendHistory p i h) =
      historyWeight (l := p) h * upWeight p i.val := by
  change historyWeight (l := predecessor (successor p i.val i.property) i.val _)
    (cast (congrArg (History n) (predecessor_successor p i.val i.property).symm) h) *
      upWeight (predecessor (successor p i.val i.property) i.val _) i.val = _
  rw [historyWeight_cast (predecessor_successor p i.val i.property).symm h, predecessor_successor]

theorem extendHistory_cells {n : ℕ} (p : Nat.Partition n) (i : ↥(addedRows (rows p)))
    (h : History n p) :
    historyCells (l := successor p i.val i.property) (extendHistory p i h) =
      Fin.cons (addedCell (rows p) i.val) (historyCells (l := p) h) := by
  change Fin.cons (n := n) (α := fun _ => ℕ × ℕ) (removedCell (rows (successor p i.val i.property)) i.val)
    (historyCells (l := predecessor (successor p i.val i.property) i.val _)
      (cast (congrArg (History n) (predecessor_successor p i.val i.property).symm) h)) = _
  rw [historyCells_cast (predecessor_successor p i.val i.property).symm h]
  have hc := (extension_corners p _ _ (addedCell_notMem p i.val) (successor_cells p i.val i.property)).2.2.2
  exact congrArg (fun c => Fin.cons (n := n) (α := fun _ => ℕ × ℕ) c (historyCells (l := p) h)) hc

def historyEdgeEquiv (n : ℕ) :
    (Σ e : UpEdges n, History n e.1) ≃
      (Σ e : DownEdges n, History n (predecessor e.1 e.2.val e.2.property)) :=
  Equiv.sigmaCongr (edgeEquiv n) (fun e =>
    Equiv.cast (congrArg (History n) (predecessor_successor e.1 e.2.val e.2.property).symm))

theorem reindex_histories {A : Type*} [AddCommMonoid A] (n : ℕ)
    (F : (q : Nat.Partition (n+1)) → History (n+1) q → A) :
    (∑ q : Nat.Partition (n+1), ∑ h : History (n+1) q, F q h) =
    ∑ p : Nat.Partition n, ∑ i : ↥(addedRows (rows p)), ∑ h : History n p,
      F (successor p i.val i.property) (extendHistory p i h) := by
  let f (v : Σ e : DownEdges n, History n (predecessor e.1 e.2.val e.2.property)) :=
    F v.1.1 ⟨v.1.2,v.2⟩
  have heq := (historyEdgeEquiv n).sum_comp f
  simp only [Fintype.sum_sigma] at heq
  calc
    _ = ∑ q : Nat.Partition (n+1), ∑ i : ↥(changedRows (rows q)),
        ∑ hp : History n (predecessor q i.val i.property), F q ⟨i,hp⟩ := by
      apply Finset.sum_congr rfl
      intro q _
      exact sum_histories_succ q (F q)
    _ = _ := heq.symm

theorem forward_histories (n : ℕ)
    (F : (q : Nat.Partition (n+1)) → History (n+1) q → Coeff) :
    (∑ q : Nat.Partition (n+1), ∑ h : History (n+1) q, historyWeight (l := q) h * F q h) =
    ∑ p : Nat.Partition n, ∑ i : ↥(addedRows (rows p)), ∑ h : History n p,
      historyWeight (l := p) h * upWeight p i.val *
        F (successor p i.val i.property) (extendHistory p i h) := by
  rw [reindex_histories n (fun q h => historyWeight (l := q) h * F q h)]
  simp only [extendHistory_weight]

theorem forward_history_coordinates (n : ℕ)
    (F : (q : Nat.Partition (n+1)) → (Fin (n+1) → ℕ × ℕ) → Coeff) :
    (∑ q : Nat.Partition (n+1), ∑ h : History (n+1) q,
      historyWeight (l := q) h * F q (historyCells (l := q) h)) =
    ∑ p : Nat.Partition n, ∑ i : ↥(addedRows (rows p)), ∑ h : History n p,
      historyWeight (l := p) h * upWeight p i.val *
        F (successor p i.val i.property) (Fin.cons (addedCell (rows p) i.val) (historyCells (l := p) h)) := by
  rw [forward_histories n (fun q h => F q (historyCells (l := q) h))]
  simp only [extendHistory_cells]

end
end Mo375271.Corners

end FileScopePartitionHistory

-- CornerForward
section FileScopeCornerForward

open scoped BigOperators
noncomputable section
namespace Mo375271.CornerResidues

section Universal
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Expansion of (1 - wY)⁻¹, defined over its coefficient ring. -/
def geometricSeries (w : R) : PowerSeries R := PowerSeries.mk (fun n ↦ w ^ n)

@[simp] lemma coeff_geometricSeries (w : R) (n : ℕ) :
    PowerSeries.coeff n (geometricSeries w) = w ^ n := PowerSeries.coeff_mk ..

lemma geometricSeries_unit (w : R) :
    (1 - PowerSeries.C w * PowerSeries.X) * geometricSeries w = 1 := by
  rw [sub_mul,one_mul,mul_assoc]
  ext n
  cases n with
  | zero =>
    rw [map_sub,coeff_geometricSeries,PowerSeries.coeff_C_mul]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul]
    simp [coeff_geometricSeries,pow_succ,mul_comm]

/-- Single factor in the forward kernel, written in Y = z⁻¹ over any commutative ring. -/
def forwardFactor (a b c : R) : PowerSeries R :=
  1 - PowerSeries.X ^ 2 * (PowerSeries.C (a * b) * geometricSeries (c+a) * geometricSeries (c+b))

def forwardProduct {ι : Type*} (s : Finset ι) (a b : R) (c : ι → R) : PowerSeries R :=
  ∏ i ∈ s, forwardFactor a b (c i)

@[simp] lemma map_geometricSeries (f : R →+* S) (w : R) :
    PowerSeries.map f (geometricSeries w) = geometricSeries (f w) := by
  ext n
  simp only [PowerSeries.coeff_map,coeff_geometricSeries,map_pow]

@[simp] lemma map_forwardFactor (f : R →+* S) (a b c : R) :
    PowerSeries.map f (forwardFactor a b c) = forwardFactor (f a) (f b) (f c) := by
  simp only [forwardFactor,map_sub,map_one,map_mul,map_pow,PowerSeries.map_X,PowerSeries.map_C,
    map_geometricSeries,map_add]

@[simp] lemma map_forwardProduct {ι : Type*} (f : R →+* S) (s : Finset ι)
    (a b : R) (c : ι → R) : PowerSeries.map f (forwardProduct s a b c) =
      forwardProduct s (f a) (f b) (fun i ↦ f (c i)) := by
  simp only [forwardProduct,map_prod,map_forwardFactor]

@[simp] lemma constantCoeff_forwardProduct {ι : Type*} (s : Finset ι) (a b : R) (c : ι → R) :
    PowerSeries.constantCoeff (forwardProduct s a b c) = 1 := by
  simp [forwardProduct,forwardFactor]

@[simp] lemma rescale_geometricSeries (t w : R) :
    PowerSeries.rescale t (geometricSeries w) = geometricSeries (t * w) := by
  ext n
  simp only [PowerSeries.coeff_rescale,coeff_geometricSeries,mul_pow]

lemma rescale_constant (t w : R) :
    PowerSeries.rescale t (PowerSeries.C w) = PowerSeries.C w := by
  ext n
  cases n with
  | zero => simp only [PowerSeries.coeff_rescale,pow_zero,one_mul]
  | succ n => simp [PowerSeries.coeff_rescale]

@[simp] lemma rescale_forwardFactor (t a b c : R) :
    PowerSeries.rescale t (forwardFactor a b c) = forwardFactor (t*a) (t*b) (t*c) := by
  simp only [forwardFactor,map_sub,map_one,map_mul,map_pow,PowerSeries.rescale_X,rescale_constant,
    rescale_geometricSeries,mul_add]
  simp only [mul_pow]
  ring

theorem rescale_forwardProduct {ι : Type*} (t : R) (s : Finset ι) (a b : R) (c : ι → R) :
    PowerSeries.rescale t (forwardProduct s a b c) =
      forwardProduct s (t*a) (t*b) (fun i ↦ t * c i) := by
  simp only [forwardProduct,map_prod,rescale_forwardFactor]

theorem coeff_forwardProduct_scale {ι : Type*} (t : R) (s : Finset ι)
    (a b : R) (c : ι → R) (n : ℕ) :
    PowerSeries.coeff n (forwardProduct s (t*a) (t*b) (fun i ↦ t * c i)) =
      t ^ n * PowerSeries.coeff n (forwardProduct s a b c) := by
  rw [← rescale_forwardProduct,PowerSeries.coeff_rescale]

end Universal

variable {K : Type*} [Field K]

lemma geometricSeries_eq_inv (w : K) : geometricSeries w = (linear w)⁻¹ := by
  have h : linear w * geometricSeries w = 1 := geometricSeries_unit w
  calc
    geometricSeries w = geometricSeries w * (linear w * (linear w)⁻¹) := by rw [linear_unit,mul_one]
    _ = _ := by rw [← mul_assoc, mul_comm (geometricSeries w) (linear w), h, one_mul]

lemma kernel_eq_forward (a b c : K) : kernel a b c = regular (forwardFactor a b c) := by
  simp only [kernel,div_eq_mul_inv,mul_inv_rev,inv_z_sub,forwardFactor,geometricSeries_eq_inv,
    map_sub,map_one,map_mul,map_pow,HahnSeries.ofPowerSeries_X,HahnSeries.ofPowerSeries_C,y]
  ring

theorem corner_forward {ι : Type*} (s : Finset ι) (a b : K) (c : ι → K) :
    cornerR s a b c = y * regular (forwardProduct s a b c) := by
  simp only [cornerR,forwardProduct,kernel_eq_forward,map_prod]

theorem rational_forward_coeff {ι : Type*} (s : Finset ι) (a b : K) (c : ι → K) (n : ℕ) :
    (ratAtInfinity (rationalCornerR s a b c)).coeff ((n : ℤ)+1) =
      PowerSeries.coeff n (forwardProduct s a b c) := by
  rw [expand_rational_cornerR,corner_forward,y,HahnSeries.coeff_single_mul,one_mul,
    add_sub_cancel_right]
  exact HahnSeries.ofPowerSeries_apply_coeff _ n

theorem ratResidue_mul_X_pow (F : RatFunc K) (n : ℕ) :
    ratResidue (F * RatFunc.X ^ n) = (ratAtInfinity F).coeff ((n : ℤ)+1) := by
  rw [ratResidue,map_mul,map_pow,ratAtInfinity_X,residue,z,HahnSeries.single_pow,HahnSeries.coeff_mul_single]
  simp [add_comm]

/-- All moments descend to any commutative coefficient ring containing the parameters and contents. -/
theorem descend_corner_moment {R ι : Type*} [CommRing R] (f : R →+* K) (s : Finset ι)
    (a b : R) (c : ι → R) (n : ℕ) :
    ratResidue (rationalCornerR s (f a) (f b) (fun i ↦ f (c i)) * RatFunc.X ^ n) =
      f (PowerSeries.coeff n (forwardProduct s a b c)) := by
  rw [ratResidue_mul_X_pow,rational_forward_coeff,← PowerSeries.coeff_map,map_forwardProduct]

@[simp] theorem ratResidue_corner {ι : Type*} (s : Finset ι) (a b : K) (c : ι → K) :
    ratResidue (rationalCornerR s a b c) = 1 := by
  have h := rational_forward_coeff s a b c 0
  simpa only [ratResidue,residue,Int.natCast_zero,zero_add,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_forwardProduct] using h

/-- Addable-corner moments obtained from the node factorization. Their values lie in R because
the right side is formed using addition and multiplication in formal series over R. -/
theorem addable_moment_of_corner_product {R σ ι κ : Type*} [CommRing R] [DecidableEq ι]
    (f : R →+* K) (cells : Finset σ) (a b : R) (c : σ → R) {addable : Finset ι} {x : ι → K}
    (hx : Set.InjOn x addable) (removable : Finset κ) (y : κ → K)
    (h : rationalCornerR cells (f a) (f b) (fun j ↦ f (c j)) =
      (∏ i ∈ removable, (RatFunc.X - RatFunc.C (y i))) /
      (∏ i ∈ addable, (RatFunc.X - RatFunc.C (x i)))) (n : ℕ) :
    ∑ i ∈ addable, ((∏ j ∈ removable, (x i - y j)) /
      ∏ j ∈ addable.erase i, (x i - x j)) * x i ^ n =
      f (PowerSeries.coeff n (forwardProduct cells a b c)) := by
  have hp := product_quotient_residue_moment removable y hx ((Polynomial.X : Polynomial K)^n)
  simp only [ratPoly,map_pow,RatFunc.algebraMap_X,Polynomial.eval_pow,Polynomial.eval_X] at hp
  rw [← hp, ← h, descend_corner_moment]

theorem addable_sum_of_corner_product {σ ι κ : Type*} [DecidableEq ι]
    (cells : Finset σ) (a b : K) (c : σ → K) {addable : Finset ι} {x : ι → K}
    (hx : Set.InjOn x addable) (removable : Finset κ) (y : κ → K)
    (h : rationalCornerR cells a b c = (∏ i ∈ removable, (RatFunc.X - RatFunc.C (y i))) /
      (∏ i ∈ addable, (RatFunc.X - RatFunc.C (x i)))) :
    ∑ i ∈ addable, ((∏ j ∈ removable, (x i - y j)) /
      ∏ j ∈ addable.erase i, (x i - x j)) = 1 := by
  simpa only [pow_zero,mul_one,RingHom.id_apply,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_forwardProduct] using
    addable_moment_of_corner_product (RingHom.id K) cells a b c hx removable y h 0

end Mo375271.CornerResidues

end

end FileScopeCornerForward

-- LaurentMomentStep
section FileScopeLaurentMomentStep

open scoped BigOperators
open Mo375271.CornerResidues
noncomputable section
namespace Mo375271.CornerMoments

variable {R S I : Type*} [CommRing R] [CommRing S]
abbrev Pol (n : ℕ) (R : Type*) [CommSemiring R] := MvPolynomial (Fin n) R

def pair (P : Polynomial R) (G : PowerSeries R) : R :=
  ∑ i ∈ P.support, P.coeff i * PowerSeries.coeff i G

theorem map_pair (f : R →+* S) (P : Polynomial R) (G : PowerSeries R) :
    f (pair P G) = pair (P.map f) (PowerSeries.map f G) := by
  rw [pair,map_sum,pair]
  simp only [Polynomial.coeff_map,PowerSeries.coeff_map,map_mul]
  symm
  apply Finset.sum_subset (Polynomial.support_map_subset f P)
  intro i _ hi
  have h := Polynomial.notMem_support_iff.mp hi
  rw [Polynomial.coeff_map] at h
  rw [h,zero_mul]

def kernelSeries (n : ℕ) (a b : R) : PowerSeries (Pol n R) :=
  forwardProduct Finset.univ (MvPolynomial.C a) (MvPolynomial.C b) (fun j : Fin n ↦ MvPolynomial.X j)

def step (a b : R) {n : ℕ} (P : Pol (n+1) R) : Pol n R :=
  pair (MvPolynomial.finSuccEquiv R n P) (kernelSeries n a b)

theorem map_step {n : ℕ} (f : Pol n R →+* S) (a b : R) (P : Pol (n+1) R) :
    f (step a b P) = pair ((MvPolynomial.finSuccEquiv R n P).map f)
      (forwardProduct Finset.univ (f (MvPolynomial.C a)) (f (MvPolynomial.C b))
        (fun j : Fin n ↦ f (MvPolynomial.X j))) := by
  rw [step,map_pair,kernelSeries,map_forwardProduct]

theorem eval_step {n : ℕ} (f : R →+* S) (v : Fin n → S) (a b : R) (P : Pol (n+1) R) :
    MvPolynomial.eval₂Hom f v (step a b P) =
      pair ((MvPolynomial.finSuccEquiv R n P).map (MvPolynomial.eval₂Hom f v))
        (forwardProduct Finset.univ (f a) (f b) v) := by
  simpa only [MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X'] using map_step (MvPolynomial.eval₂Hom f v) a b P

theorem pair_eq_weighted_eval (P : Polynomial S) (G : PowerSeries S) (nodes : Finset I) (w x : I → S)
    (hm : ∀ k, PowerSeries.coeff k G = ∑ j ∈ nodes, w j * x j ^ k) :
    pair P G = ∑ j ∈ nodes, w j * P.eval (x j) := by
  classical
  simp only [pair,hm,Finset.mul_sum,Polynomial.eval_eq_sum,Polynomial.sum_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ac_rfl

theorem eval_split {n : ℕ} (f : R →+* S) (v : Fin n → S) (u : S) (P : Pol (n+1) R) :
    (((MvPolynomial.finSuccEquiv R n P).map (MvPolynomial.eval₂Hom f v)).eval u) =
      MvPolynomial.eval₂Hom f (Fin.cons u v) P := by
  let lhs := (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom f v) u).comp (MvPolynomial.finSuccEquiv R n).toRingHom
  have h : lhs = MvPolynomial.eval₂Hom f (Fin.cons u v) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change Polynomial.eval₂ _ _ ((MvPolynomial.finSuccEquiv R n) (MvPolynomial.C r)) = _
      simp only [MvPolynomial.finSuccEquiv_apply,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.eval₂_C]
    · intro i
      change Polynomial.eval₂ _ _ ((MvPolynomial.finSuccEquiv R n) (MvPolynomial.X i)) = _
      induction i using Fin.cases with
      | zero => simp only [MvPolynomial.finSuccEquiv_X_zero,Polynomial.eval₂_X,MvPolynomial.eval₂Hom_X',Fin.cons_zero]
      | succ i => simp only [MvPolynomial.finSuccEquiv_X_succ,Polynomial.eval₂_C,MvPolynomial.eval₂Hom_X',Fin.cons_succ]
  rw [Polynomial.eval_map]
  exact DFunLike.congr_fun h P

/-- Values of the one-step polynomial are the expected insertions under any finite moment law. -/
theorem eval_step_of_moments {n : ℕ} (f : R →+* S) (v : Fin n → S) (a b : R) (P : Pol (n+1) R)
    (nodes : Finset I) (w x : I → S)
    (hm : ∀ k, PowerSeries.coeff k (forwardProduct Finset.univ (f a) (f b) v) =
      ∑ j ∈ nodes, w j * x j ^ k) :
    MvPolynomial.eval₂Hom f v (step a b P) =
      ∑ j ∈ nodes, w j * MvPolynomial.eval₂Hom f (Fin.cons (x j) v) P := by
  rw [eval_step,pair_eq_weighted_eval _ _ nodes w x hm]
  simp only [eval_split]

def iterate (a b : R) : (n : ℕ) → Pol n R → R
  | 0, P => MvPolynomial.eval (fun i : Fin 0 ↦ i.elim0) P
  | n+1, P => iterate a b n (step a b P)

def cutoff (a b : R) : (n : ℕ) → Pol n R → ℕ
  | 0, _ => 0
  | n+1, P => max (MvPolynomial.finSuccEquiv R n P).natDegree (cutoff a b n (step a b P))

end Mo375271.CornerMoments
end

end FileScopeLaurentMomentStep

-- HistoryMoments
section FileScopeHistoryMoments

open scoped BigOperators
open OMA.S_mo_375271

noncomputable section

namespace Mo375271.HistoryMoments

open Mo375271.Corners Mo375271.CornerResidues Mo375271.CornerMoments

theorem corner_moment {n : ℕ} (l : Nat.Partition n) (k : ℕ) :
    PowerSeries.coeff k (forwardProduct (cells l) t1 t2 location) =
      ∑ i ∈ addedRows (rows l), upWeight l i * addNode (rows l) i ^ k := by
  have hres := descend_corner_moment (RingHom.id Coeff) (cells l) t1 t2 location k
  change ratResidue (rationalCornerR (cells l) t1 t2 location * RatFunc.X ^ k) = _ at hres
  have hup := registered_up_moment l ((Polynomial.X : Polynomial Coeff) ^ k)
  simp only [ratPoly, map_pow, RatFunc.algebraMap_X, Polynomial.eval_pow, Polynomial.eval_X] at hup
  exact hres.symm.trans hup

variable {R S : Type*} [CommRing R] [CommRing S]

theorem history_corner_moment (ι : Coeff →+* S) {n : ℕ} (l : Nat.Partition n)
    (h : History n l) (k : ℕ) :
    PowerSeries.coeff k (forwardProduct Finset.univ (ι t1) (ι t2)
      (fun i : Fin n => ι (location (historyCells (l := l) h i)))) =
      ∑ i ∈ addedRows (rows l), ι (upWeight l i) * ι (addNode (rows l) i) ^ k := by
  have hmap : forwardProduct Finset.univ (ι t1) (ι t2)
      (fun i : Fin n => ι (location (historyCells (l := l) h i))) =
      PowerSeries.map ι (forwardProduct (cells l) t1 t2 location) := by
    rw [map_forwardProduct]
    unfold forwardProduct
    exact product_historyCells (l := l) h (fun c => forwardFactor (ι t1) (ι t2) (ι (location c)))
  rw [hmap, PowerSeries.coeff_map, corner_moment, map_sum]
  simp only [map_mul, map_pow]

def sumHistoryPolynomial (f : R →+* S) (ι : Coeff →+* S) {n : ℕ}
    (P : MvPolynomial (Fin n) R) : S :=
  ∑ l : Nat.Partition n, ∑ h : History n l, ι (historyWeight (l := l) h) *
    MvPolynomial.eval₂Hom f (fun i => ι (location (historyCells (l := l) h i))) P

private theorem map_location_cons (ι : Coeff →+* S) {n : ℕ}
    (head : ℕ × ℕ) (tail : Fin n → ℕ × ℕ) :
    (fun i => ι (location (Fin.cons (α := fun _ => ℕ × ℕ) head tail i))) =
      Fin.cons (α := fun _ => S) (ι (location head)) (fun i => ι (location (tail i))) := by
  funext i
  exact Fin.cases (by simp) (fun j => by simp) i

theorem eval_iterate (f : R →+* S) (ι : Coeff →+* S) (a b : R)
    (ha : f a = ι t1) (hb : f b = ι t2) (n : ℕ)
    (P : MvPolynomial (Fin n) R) :
    f (iterate a b n P) = sumHistoryPolynomial f ι P := by
  classical
  induction n with
  | zero =>
    let l : Nat.Partition 0 := Nat.Partition.indiscrete 0
    rw [sumHistoryPolynomial, Finset.sum_eq_single l]
    · change _ = ∑ h : PUnit, _
      rw [Fintype.sum_unique]
      simp only [iterate, historyWeight, map_one, one_mul]
      change (f.comp (MvPolynomial.eval₂Hom (RingHom.id R) (fun i : Fin 0 => i.elim0))) P = _
      rw [MvPolynomial.comp_eval₂Hom]
      congr 2
      funext i
      exact i.elim0
    · intro p _ hp
      exact (hp (Subsingleton.elim _ _)).elim
    · intro hl
      exact (hl (Finset.mem_univ _)).elim
  | succ n ih =>
    rw [iterate, ih, sumHistoryPolynomial, sumHistoryPolynomial]
    symm
    rw [reindex_histories]
    simp only [extendHistory_weight, extendHistory_cells, map_mul, map_location_cons, mul_assoc]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    rw [← Finset.mul_sum]
    congr 1
    simp only [show ∀ (w : List ℕ) (i : ℕ), location (addedCell w i) = addNode w i from
      fun _ _ => rfl]
    rw [Finset.sum_coe_sort (addedRows (rows l)) (fun (i : ℕ) =>
      ι (upWeight l i) * MvPolynomial.eval₂Hom f (Fin.cons (ι (addNode (rows l) i))
        (fun j => ι (location (historyCells (l := l) h j)))) P)]
    symm
    apply eval_step_of_moments
    rw [ha, hb]
    exact history_corner_moment ι l h

end Mo375271.HistoryMoments

end

end FileScopeHistoryMoments

-- PolynomialInsertionJets
section FileScopePolynomialInsertionJets

open scoped BigOperators PowerSeries

namespace Mo375271.InsertionJets

abbrev Double (A : Type*) [CommRing A] := PowerSeries (PowerSeries A)

variable {ι A B : Type*} [CommRing A] [CommRing B]

noncomputable def doubleC : A →+* Double A := PowerSeries.C.comp PowerSeries.C

noncomputable def mapDouble (h : A →+* B) : Double A →+* Double B :=
  PowerSeries.map (PowerSeries.map h)

@[simp] theorem mapDouble_doubleC (h : A →+* B) (a : A) :
    mapDouble h (doubleC a) = doubleC (h a) := by
  simp only [mapDouble, doubleC, RingHom.comp_apply, PowerSeries.map_C]

/-- Evaluate position variables at constant formal series, retaining both formal degrees. -/
noncomputable def evalAt (h : A →+* B) (z : ι → B) :
    MvPolynomial ι (Double A) →+* Double B :=
  MvPolynomial.eval₂Hom (mapDouble h) (fun i => doubleC (z i))

@[simp] theorem evalAt_C (h : A →+* B) (z : ι → B) (c : Double A) :
    evalAt h z (MvPolynomial.C c) = mapDouble h c := MvPolynomial.eval₂Hom_C _ _ _

@[simp] theorem evalAt_X (h : A →+* B) (z : ι → B) (i : ι) :
    evalAt h z (MvPolynomial.X i) = doubleC (z i) := MvPolynomial.eval₂_X _ _ _

private theorem eval₂_var (h : A →+* B) (z : ι → B) (i : ι) :
    MvPolynomial.eval₂Hom h z (MvPolynomial.X i) = z i := MvPolynomial.eval₂_X _ _ _

theorem evalAt_lift (h : A →+* B) (z : ι → B) (c : MvPolynomial ι A) :
    evalAt h z (MvPolynomial.map doubleC c) = doubleC (MvPolynomial.eval₂Hom h z c) := by
  apply MvPolynomial.induction_on c
  · intro a
    simp only [MvPolynomial.map_C, evalAt_C, mapDouble_doubleC, MvPolynomial.eval₂Hom_C]
  · intro f g hf hg
    simp only [map_add, hf, hg]
  · intro f i hf
    simp only [map_mul, MvPolynomial.map_X, evalAt_X, eval₂_var, hf]

noncomputable def basis (A : Type*) [CommRing A] (u x : ℕ) : Double A :=
  PowerSeries.monomial u (PowerSeries.monomial x 1)

private theorem map_monomial (h : A →+* B) (n : ℕ) (a : A) :
    PowerSeries.map h (PowerSeries.monomial n a) = PowerSeries.monomial n (h a) := by
  apply PowerSeries.ext
  intro i
  rw [PowerSeries.coeff_map, PowerSeries.coeff_monomial, PowerSeries.coeff_monomial]
  by_cases hi : i = n <;> simp [hi]

theorem eval_basis (h : A →+* B) (u x : ℕ) (c : B) :
    mapDouble h (basis A u x) * doubleC c =
      PowerSeries.monomial u (PowerSeries.monomial x c) := by
  simp only [mapDouble, basis, doubleC, RingHom.comp_apply, map_monomial, map_one]
  rw [← PowerSeries.monomial_zero_eq_C, ← PowerSeries.monomial_zero_eq_C,
      PowerSeries.monomial_mul_monomial, PowerSeries.monomial_mul_monomial, one_mul,
      Nat.add_zero, Nat.add_zero]

/-- The coefficient rectangle u<K, x<M, represented as a polynomial in the position variables. -/
noncomputable def polynomialJet (K M : ℕ) (F : Double (MvPolynomial ι A)) :
    MvPolynomial ι (Double A) :=
  ∑ u ∈ Finset.range K, ∑ x ∈ Finset.range M,
    MvPolynomial.C (basis A u x) *
      MvPolynomial.map doubleC (PowerSeries.coeff x (PowerSeries.coeff u F))

theorem eval_polynomialJet (K M : ℕ) (h : A →+* B) (z : ι → B)
    (F : Double (MvPolynomial ι A)) :
    evalAt h z (polynomialJet K M F) =
      ∑ u ∈ Finset.range K, PowerSeries.monomial u
        (∑ x ∈ Finset.range M, PowerSeries.monomial x
          (MvPolynomial.eval₂Hom h z (PowerSeries.coeff x (PowerSeries.coeff u F)))) := by
  simp only [polynomialJet, map_sum, map_mul, evalAt_C, evalAt_lift, eval_basis]

private theorem coeff_table {T : Type*} [CommRing T] (L : ℕ) (v : ℕ → T)
    {i : ℕ} (hi : i < L) :
    PowerSeries.coeff i (∑ t ∈ Finset.range L, PowerSeries.monomial t (v t)) = v i := by
  simp only [map_sum, PowerSeries.coeff_monomial, Finset.sum_ite_eq, Finset.mem_range, hi, if_true]

theorem eval_polynomialJet_coeff (K M : ℕ) (h : A →+* B) (z : ι → B)
    (F : Double (MvPolynomial ι A)) {u x : ℕ} (hu : u < K) (hx : x < M) :
    PowerSeries.coeff x (PowerSeries.coeff u (evalAt h z (polynomialJet K M F))) =
      MvPolynomial.eval₂Hom h z (PowerSeries.coeff x (PowerSeries.coeff u F)) := by
  rw [eval_polynomialJet, coeff_table K _ hu, coeff_table M _ hx]

theorem polynomialJet_dvd (K M : ℕ) (F : Double (MvPolynomial ι A)) (D : A)
    (hf : ∀ u < K, ∀ x < M, MvPolynomial.C D ∣
      PowerSeries.coeff x (PowerSeries.coeff u F)) :
    MvPolynomial.C (doubleC D) ∣ polynomialJet K M F := by
  apply Finset.dvd_sum
  intro u hu
  apply Finset.dvd_sum
  intro x hx
  apply dvd_mul_of_dvd_right
  simpa only [MvPolynomial.map_C] using
    map_dvd (MvPolynomial.map (σ := ι) doubleC) (hf u (Finset.mem_range.mp hu) x (Finset.mem_range.mp hx))

end Mo375271.InsertionJets

end FileScopePolynomialInsertionJets

-- CornerInsertions
section FileScopeCornerInsertions

open scoped BigOperators
open OMA.S_mo_375271
open Mo375271.GammaNormalization Mo375271.PairFactors Mo375271.PositivePartition

namespace Mo375271.CornerInsertions

noncomputable def markedExp {A : Type*} [CommRing A] [Algebra ℚ A] (f : PowerSeries A) :
    PowerSeries (PowerSeries A) := PowerSeries.rescale f (PowerSeries.exp (PowerSeries A))

theorem markedExp_add {A : Type*} [CommRing A] [Algebra ℚ A] (f g : PowerSeries A) :
    markedExp f * markedExp g = markedExp (f + g) :=
  PowerSeries.exp_mul_exp_eq_exp_add f g

theorem markedExp_sum {A ι : Type*} [CommRing A] [Algebra ℚ A]
    (s : Finset ι) (f : ι → PowerSeries A) :
    (∏ i ∈ s, markedExp (f i)) = markedExp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    apply PowerSeries.ext
    intro k
    cases k <;> simp [markedExp]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, markedExp_add]

section Symbolic

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

theorem map_markedExp (f : A →ₐ[ℚ] B) (h : PowerSeries A) :
    PowerSeries.map (PowerSeries.map f.toRingHom) (markedExp h) =
      markedExp (PowerSeries.map f.toRingHom h) := by
  simp only [markedExp, ← PowerSeries.map_exp (PowerSeries.map f.toRingHom)]
  apply PowerSeries.ext
  intro k
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_rescale, map_mul, map_pow]

/-- The factor supported on a single box, including its diagonal tangent factor. -/
noncomputable def singleBody (phi psi gamma g : PowerSeries ℚ) (a b z : A) :
    PowerSeries (PowerSeries A) :=
  PowerSeries.C (scalePower z psi * scalePower (-z) g * scalePower (a + b + z) g *
    tangentPair gamma g a b 0) * markedExp (scalePower z phi)

/-- The paired tangent factors from the two orders of two distinct boxes. -/
noncomputable def pairBody (gamma g : PowerSeries ℚ) (a b z w : A) :
    PowerSeries (PowerSeries A) :=
  PowerSeries.C (tangentPair gamma g a b (z - w) * tangentPair gamma g a b (w - z))

theorem map_singleBody (f : A →ₐ[ℚ] B) (phi psi gamma g : PowerSeries ℚ) (a b z : A) :
    PowerSeries.map (PowerSeries.map f.toRingHom) (singleBody phi psi gamma g a b z) =
      singleBody phi psi gamma g (f a) (f b) (f z) := by
  simp only [singleBody, map_mul, PowerSeries.map_C, map_scalePower, map_tangentPair,
    map_add, map_neg, map_zero, map_markedExp]

theorem map_pairBody (f : A →ₐ[ℚ] B) (gamma g : PowerSeries ℚ) (a b z w : A) :
    PowerSeries.map (PowerSeries.map f.toRingHom) (pairBody gamma g a b z w) =
      pairBody gamma g (f a) (f b) (f z) (f w) := by
  simp only [pairBody, PowerSeries.map_C, map_mul, map_tangentPair, map_sub]

theorem pairBody_comm (gamma g : PowerSeries ℚ) (a b z w : A) :
    pairBody gamma g a b z w = pairBody gamma g a b w z := by
  rw [pairBody, pairBody, mul_comm]

theorem pairBody_zero_left {gamma g : PowerSeries ℚ} (hinv : gammaTail gamma * g = 1)
    (b z w : A) : pairBody gamma g 0 b z w = 1 := by
  simp only [pairBody, tangentPair_zero_left hinv, mul_one, map_one]

theorem pairBody_zero_right {gamma g : PowerSeries ℚ} (hinv : gammaTail gamma * g = 1)
    (a z w : A) : pairBody gamma g a 0 z w = 1 := by
  simp only [pairBody, tangentPair_zero_right hinv, mul_one, map_one]

end Symbolic

private noncomputable def scaleUnit {gamma g : PowerSeries ℚ}
    (hinv : gammaTail gamma * g = 1) (w : Coeff) : (PowerSeries Coeff)ˣ where
  val := scalePower w g
  inv := scalePower w (gammaTail gamma)
  val_inv := by rw [← map_mul, mul_comm g, hinv, map_one]
  inv_val := by rw [← map_mul, hinv, map_one]

private theorem scaleUnit_value {gamma g : PowerSeries ℚ} (hinv : gammaTail gamma * g = 1)
    (w : Coeff) : Units.coeHom (PowerSeries Coeff) (scaleUnit hinv w) = scalePower w g := rfl

private theorem scaleUnit_inverse_value {gamma g : PowerSeries ℚ}
    (hinv : gammaTail gamma * g = 1) (w : Coeff) :
    Units.coeHom (PowerSeries Coeff) (scaleUnit hinv w)⁻¹ =
      scalePower w (gammaTail gamma) := rfl

set_option maxHeartbeats 800000 in
theorem tangent_factorization {d : ℕ} (l : Nat.Partition d) {gamma g : PowerSeries ℚ}
    (hinv : gammaTail gamma * g = 1) :
    (∏ z ∈ cells l, scalePower (weight1 l z) g * scalePower (weight2 l z) g) =
      (∏ z ∈ cells l, scalePower (-location z) g * scalePower (t1 + t2 + location z) g) *
      ∏ x ∈ cells l, ∏ y ∈ cells l, tangentPair gamma g t1 t2 (location x - location y) := by
  have he := congrArg (Units.coeHom (PowerSeries Coeff))
    (Mo375271.Corners.registered_multiplicative_tangent l (scaleUnit hinv))
  simp only [div_eq_mul_inv, mul_inv_rev, map_mul, map_prod, scaleUnit_value,
    scaleUnit_inverse_value] at he
  rw [he]
  congr 1
  apply Finset.prod_congr rfl
  intro x _
  apply Finset.prod_congr rfl
  intro y _
  generalize (location x - location y) = w
  have ha : t1 + w = w + t1 := add_comm _ _
  have hb : t2 + w = w + t2 := add_comm _ _
  have hh : t1 + t2 + w = w + t1 + t2 := by abel
  simp only [tangentPair, ha, hb, hh]
  exact (mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _)

/-- Separate all diagonal terms of a product over two copies of the cell set. -/
theorem ordered_pairs_diagonal {A ι : Type*} [CommMonoid A] [DecidableEq ι]
    (s : Finset ι) (f : ι → ι → A) :
    (∏ x ∈ s, ∏ y ∈ s, f x y) =
      (∏ x ∈ s, f x x) * ∏ x ∈ s, ∏ y ∈ s.erase x, f x y := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x hx
  rw [← Finset.mul_prod_erase _ _ hx]

set_option maxHeartbeats 800000 in
theorem positivePack_eq_bodies {d : ℕ} (l : Nat.Partition d)
    (phi psi : PowerSeries ℚ) {gamma g : PowerSeries ℚ} (hinv : gammaTail gamma * g = 1) :
    positivePack l phi psi g =
      (∏ z ∈ cells l, singleBody phi psi gamma g t1 t2 (location z)) *
        PowerSeries.C (∏ x ∈ cells l, ∏ y ∈ (cells l).erase x,
          tangentPair gamma g t1 t2 (location x - location y)) := by
  unfold positivePack positiveMarker positiveWeight singleBody
  have h :
      (∏ z ∈ cells l, scalePower (location z) psi * scalePower (weight1 l z) g *
        scalePower (weight2 l z) g) =
      (∏ z ∈ cells l,
        scalePower (location z) psi * scalePower (-location z) g *
          scalePower (t1 + t2 + location z) g * tangentPair gamma g t1 t2 0) *
        ∏ x ∈ cells l, ∏ y ∈ (cells l).erase x,
            tangentPair gamma g t1 t2 (location x - location y) := by
    simp only [mul_assoc, Finset.prod_mul_distrib]
    have ht := tangent_factorization l hinv
    simp only [Finset.prod_mul_distrib, ordered_pairs_diagonal, sub_self] at ht
    simpa only [mul_assoc] using congrArg (fun x =>
      (∏ z ∈ cells l, scalePower (location z) psi) * x) ht
  rw [h, map_mul]
  conv_rhs => rw [Finset.prod_mul_distrib, ← map_prod, markedExp_sum]
  exact mul_right_comm _ _ _

end Mo375271.CornerInsertions

end FileScopeCornerInsertions

-- InsertionJetEvaluation
section FileScopeInsertionJetEvaluation

open scoped BigOperators PowerSeries
open OMA.S_mo_375271 Mo375271.CornerInsertions Mo375271.GammaNormalization
open Mo375271.PairFactors

namespace Mo375271.InsertionJets

abbrev P := MvPolynomial (Fin 2) ℚ
abbrev Pos (m : ℕ) := MvPolynomial (Fin m) P

noncomputable def asRat {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →+* B) : A →ₐ[ℚ] B where
  __ := f
  commutes' := RingHom.map_rat_algebraMap f

@[simp] theorem asRat_apply {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →+* B) (a : A) : asRat f a = f a := rfl

noncomputable def a (m : ℕ) : Pos m := MvPolynomial.C (MvPolynomial.X 0 : P)
noncomputable def b (m : ℕ) : Pos m := MvPolynomial.C (MvPolynomial.X 1 : P)

noncomputable def singleSymbol (phi psi gamma g : PowerSeries ℚ) : Double (Pos 1) :=
  singleBody phi psi gamma g (a 1) (b 1) (MvPolynomial.X 0)

noncomputable def pairSymbol (gamma g : PowerSeries ℚ) : Double (Pos 2) :=
  pairBody gamma g (a 2) (b 2) (MvPolynomial.X 0) (MvPolynomial.X 1)

noncomputable def singleJet (K M : ℕ) (phi psi gamma g : PowerSeries ℚ) :
    MvPolynomial (Fin 1) (Double P) := polynomialJet K M (singleSymbol phi psi gamma g)

noncomputable def pairJet (K M : ℕ) (gamma g : PowerSeries ℚ) :
    MvPolynomial (Fin 2) (Double P) := 1 + polynomialJet K M (pairSymbol gamma g - 1)

private theorem evalVar {ι A B : Type*} [CommRing A] [CommRing B] (h : A →+* B) (z : ι → B)
    (i : ι) : MvPolynomial.eval₂Hom h z (MvPolynomial.X i) = z i :=
  MvPolynomial.eval₂_X _ _ _

theorem map_singleSymbol {S : Type*} [CommRing S] [Algebra ℚ S] (h : P →+* S) (z : Fin 1 → S)
    (phi psi gamma g : PowerSeries ℚ) :
    mapDouble (MvPolynomial.eval₂Hom h z) (singleSymbol phi psi gamma g) =
      singleBody phi psi gamma g (h (MvPolynomial.X 0)) (h (MvPolynomial.X 1)) (z 0) := by
  exact (map_singleBody (asRat (MvPolynomial.eval₂Hom h z)) phi psi gamma g
    (a 1) (b 1) (MvPolynomial.X 0)).trans (by
      simp only [asRat_apply, a, b, MvPolynomial.eval₂Hom_C, evalVar])

theorem map_pairSymbol {S : Type*} [CommRing S] [Algebra ℚ S] (h : P →+* S) (z : Fin 2 → S)
    (gamma g : PowerSeries ℚ) :
    mapDouble (MvPolynomial.eval₂Hom h z) (pairSymbol gamma g) =
      pairBody gamma g (h (MvPolynomial.X 0)) (h (MvPolynomial.X 1)) (z 0) (z 1) := by
  exact (map_pairBody (asRat (MvPolynomial.eval₂Hom h z)) gamma g
    (a 2) (b 2) (MvPolynomial.X 0) (MvPolynomial.X 1)).trans (by
      simp only [asRat_apply, a, b, MvPolynomial.eval₂Hom_C, evalVar])

theorem singleJet_agree {S : Type*} [CommRing S] [Algebra ℚ S] (K M : ℕ) (h : P →+* S)
    (z : Fin 1 → S) (phi psi gamma g : PowerSeries ℚ)
    {u x : ℕ} (hu : u < K) (hx : x < M) :
    PowerSeries.coeff x (PowerSeries.coeff u (evalAt h z (singleJet K M phi psi gamma g))) =
      PowerSeries.coeff x (PowerSeries.coeff u (singleBody phi psi gamma g
        (h (MvPolynomial.X 0)) (h (MvPolynomial.X 1)) (z 0))) := by
  rw [singleJet, eval_polynomialJet_coeff K M _ _ _ hu hx, ← map_singleSymbol h z phi psi gamma g]
  simp only [mapDouble, PowerSeries.coeff_map]

theorem pairJet_agree {S : Type*} [CommRing S] [Algebra ℚ S] (K M : ℕ) (h : P →+* S)
    (z : Fin 2 → S) (gamma g : PowerSeries ℚ)
    {u x : ℕ} (hu : u < K) (hx : x < M) :
    PowerSeries.coeff x (PowerSeries.coeff u (evalAt h z (pairJet K M gamma g))) =
      PowerSeries.coeff x (PowerSeries.coeff u (pairBody gamma g
        (h (MvPolynomial.X 0)) (h (MvPolynomial.X 1)) (z 0) (z 1))) := by
  have e := eval_polynomialJet_coeff K M h z (pairSymbol gamma g - 1) hu hx
  have hcoeff (F : Double (Pos 2)) :
      MvPolynomial.eval₂Hom h z (PowerSeries.coeff x (PowerSeries.coeff u F)) =
        PowerSeries.coeff x (PowerSeries.coeff u (mapDouble (MvPolynomial.eval₂Hom h z) F)) := by
    simp only [mapDouble, PowerSeries.coeff_map]
  rw [pairJet, map_add, map_one (evalAt h z), map_add, map_add, e, hcoeff,
    map_sub (mapDouble (MvPolynomial.eval₂Hom h z)), map_one (mapDouble (MvPolynomial.eval₂Hom h z)),
    map_pairSymbol, map_sub, map_sub]
  abel

end Mo375271.InsertionJets

end FileScopeInsertionJetEvaluation

-- InsertionJetDivisibility
section FileScopeInsertionJetDivisibility

open scoped BigOperators PowerSeries
open OMA.S_mo_375271 Mo375271.CornerInsertions Mo375271.GammaNormalization
open Mo375271.PairFactors Mo375271.CoefficientCriterion

namespace Mo375271.InsertionJets

private noncomputable def specialize (i : Fin 2) : Pos 2 →+* Pos 2 :=
  MvPolynomial.map (setVariableZero i).toRingHom

theorem pairSymbol_specialize (i : Fin 2) {gamma g : PowerSeries ℚ}
    (hinv : gammaTail gamma * g = 1) :
    mapDouble (specialize i) (pairSymbol gamma g) = 1 := by
  have e := map_pairBody (asRat (specialize i)) gamma g (a 2) (b 2)
    (MvPolynomial.X 0) (MvPolynomial.X 1)
  apply e.trans
  simp only [asRat_apply, specialize, MvPolynomial.map_X, a, b, MvPolynomial.map_C]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [show (setVariableZero (0 : Fin 2)).toRingHom (MvPolynomial.X 0 : P) = 0 from
      setVariableZero_same 0, map_zero, pairBody_zero_left hinv]
  · rw [show (setVariableZero (1 : Fin 2)).toRingHom (MvPolynomial.X 1 : P) = 0 from
      setVariableZero_same 1, map_zero, pairBody_zero_right hinv]

theorem coeff_pairSymbol_dvd (gamma g : PowerSeries ℚ) (hinv : gammaTail gamma * g = 1)
    (u x : ℕ) :
    MvPolynomial.C doubleWeight ∣ PowerSeries.coeff x (PowerSeries.coeff u (pairSymbol gamma g - 1)) := by
  apply (MvPolynomial.C_dvd_iff_dvd_coeff _ _).mpr
  intro m
  have hz (j : Fin 2) : (setVariableZero j)
      (MvPolynomial.coeff m (PowerSeries.coeff x (PowerSeries.coeff u (pairSymbol gamma g - 1)))) = 0 := by
    have hs (j : Fin 2) :
        mapDouble (specialize j) (pairSymbol gamma g - 1) = 0 := by
      rw [map_sub, pairSymbol_specialize j hinv, map_one, sub_self]
    have hc (j : Fin 2) := congrArg (fun F : Double (Pos 2) =>
      MvPolynomial.coeff m (PowerSeries.coeff x (PowerSeries.coeff u F))) (hs j)
    change (setVariableZero j).toRingHom _ = 0
    simpa only [mapDouble, PowerSeries.coeff_map, specialize, MvPolynomial.coeff_map,
      map_zero, MvPolynomial.coeff_zero] using hc j
  exact two_variables_dvd (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) _ (hz 0) (hz 1)

theorem pairJet_dvd (K M : ℕ) (gamma g : PowerSeries ℚ) (hinv : gammaTail gamma * g = 1) :
    MvPolynomial.C (PowerSeries.C (PowerSeries.C doubleWeight)) ∣ pairJet K M gamma g - 1 := by
  rw [pairJet, add_sub_cancel_left]
  exact polynomialJet_dvd K M _ doubleWeight (fun u _ x _ => coeff_pairSymbol_dvd gamma g hinv u x)

end Mo375271.InsertionJets

end FileScopeInsertionJetDivisibility

-- InsertionJetField
section FileScopeInsertionJetField

open scoped PowerSeries
open OMA.S_mo_375271 Mo375271.CornerInsertions Mo375271.NestedCoefficients

namespace Mo375271.InsertionJets

variable {ι κ A B : Type*} [CommRing A] [CommRing B]

theorem evalAt_eq_eval₂Hom (h : A →+* B) (z : ι → B) :
    evalAt h z = MvPolynomial.eval₂Hom (PowerSeries.map (PowerSeries.map h))
        (fun i => PowerSeries.C (PowerSeries.C (z i))) := rfl

theorem evalAt_rename (h : A →+* B) (z : κ → B) (j : ι → κ) (p : MvPolynomial ι (Double A)) :
    evalAt h z (MvPolynomial.rename j p) = evalAt h (z ∘ j) p := by
  apply MvPolynomial.induction_on p
  · intro c
    simp only [MvPolynomial.rename_C, evalAt_C]
  · intro p q hp hq
    simp only [map_add, hp, hq]
  · intro p i hp
    simp only [map_mul, MvPolynomial.rename_X, evalAt_X, hp, Function.comp_apply]

theorem evalAt_rat [Algebra ℚ A] [Algebra ℚ B] (h : A →+* B) (z : ι → B) (q : ℚ) :
    evalAt h z (algebraMap ℚ (MvPolynomial ι (Double A)) q) = algebraMap ℚ (Double B) q :=
  RingHom.map_rat_algebraMap (evalAt h z) q

theorem mapDouble_rat [Algebra ℚ A] [Algebra ℚ B] (h : A →+* B) (q : ℚ) :
    mapDouble h (algebraMap ℚ (Double A) q) = algebraMap ℚ (Double B) q :=
  RingHom.map_rat_algebraMap (mapDouble h) q

theorem singleJet_field_agree (K M : ℕ) (z : Fin 1 → Coeff)
    (phi psi gamma g : PowerSeries ℚ) :
    Agree₂ K M (evalAt (algebraMap P Coeff) z (singleJet K M phi psi gamma g))
      (singleBody phi psi gamma g t1 t2 (z 0)) :=
  fun _ hu _ hx => singleJet_agree K M _ z phi psi gamma g hu hx

theorem pairJet_field_agree (K M : ℕ) (z : Fin 2 → Coeff) (gamma g : PowerSeries ℚ) :
    Agree₂ K M (evalAt (algebraMap P Coeff) z (pairJet K M gamma g))
      (pairBody gamma g t1 t2 (z 0) (z 1)) :=
  fun _ hu _ hx => pairJet_agree K M _ z gamma g hu hx

theorem singleJet_rename_agree (K M : ℕ) (z : κ → Coeff) (j : Fin 1 → κ)
    (phi psi gamma g : PowerSeries ℚ) :
    Agree₂ K M (evalAt (algebraMap P Coeff) z (MvPolynomial.rename j (singleJet K M phi psi gamma g)))
      (singleBody phi psi gamma g t1 t2 (z (j 0))) := by
  rw [evalAt_rename]
  exact singleJet_field_agree _ _ _ _ _ _ _

theorem pairJet_rename_agree (K M : ℕ) (z : κ → Coeff) (j : Fin 2 → κ) (gamma g : PowerSeries ℚ) :
    Agree₂ K M (evalAt (algebraMap P Coeff) z (MvPolynomial.rename j (pairJet K M gamma g)))
      (pairBody gamma g t1 t2 (z (j 0)) (z (j 1))) := by
  rw [evalAt_rename]
  exact pairJet_field_agree _ _ _ _ _

end Mo375271.InsertionJets

end FileScopeInsertionJetField

-- LaurentPartialCT
section FileScopeLaurentPartialCT

open scoped BigOperators
open Mo375271.LaurentCT
noncomputable section
namespace Mo375271.PartialCT

variable {R U V : Type*} [CommSemiring R]

abbrev extendExponent (e : U ↪ V) : Exponent U →+ Exponent V :=
  Finsupp.mapDomain.addMonoidHom e

/-- Keep the terms supported on the old variables and remove the zero coordinates. -/
def restrictVars (e : U ↪ V) : LaurentPoly R V →ₗ[R] LaurentPoly R U where
  toFun := AddMonoidAlgebra.comapDomain (extendExponent e) (Finsupp.mapDomain_injective e.injective)
  map_add' _ _ := (AddMonoidAlgebra.comapDomainAddMonoidHom (extendExponent e)
    (Finsupp.mapDomain_injective e.injective)).map_add _ _
  map_smul' _ _ := by ext d; rfl

@[simp] lemma restrict_coeff (e : U ↪ V) (F : LaurentPoly R V) (d : Exponent U) :
    (restrictVars e F).coeff d = F.coeff (extendExponent e d) := rfl

@[simp] theorem constantTerm_restrict (e : U ↪ V) (F : LaurentPoly R V) :
    constantTerm (restrictVars e F) = constantTerm F := by
  simp only [constantTerm,restrict_coeff,map_zero]

@[simp] theorem restrict_rename (e : U ↪ V) (F : LaurentPoly R U) :
    restrictVars e (rename e F) = F := by
  ext d
  exact rename_coeff_at e F d

@[simp] lemma rename_single (e : U ↪ V) (d : Exponent U) (r : R) :
    rename e (AddMonoidAlgebra.single d r) = AddMonoidAlgebra.single (extendExponent e d) r :=
  AddMonoidAlgebra.mapDomain_single

/-- Projection is a module map over the full Laurent ring on the retained coordinates. -/
theorem restrict_mul_rename (e : U ↪ V) (F : LaurentPoly R V) (G : LaurentPoly R U) :
    restrictVars e (F * rename e G) = restrictVars e F * G := by
  induction G using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add G H hG hH => simp only [map_add,mul_add,hG,hH]
  | single d r =>
    ext k
    simp only [rename_single,restrict_coeff,AddMonoidAlgebra.coeff_mul_single_apply,map_add,map_neg]

theorem restrict_rename_mul (e : U ↪ V) (F : LaurentPoly R V) (G : LaurentPoly R U) :
    restrictVars e (rename e G * F) = G * restrictVars e F := by
  rw [mul_comm,restrict_mul_rename,mul_comm]

def variablePower (R : Type*) [CommSemiring R] {V : Type*} (v : V) (k : ℤ) : LaurentPoly R V :=
  AddMonoidAlgebra.single (Finsupp.single v k) 1

@[simp] lemma variablePower_zero (v : V) : variablePower R v 0 = 1 := by
  simp only [variablePower,Finsupp.single_zero,AddMonoidAlgebra.one_def]

@[simp] lemma variablePower_add (v : V) (k l : ℤ) :
    variablePower R v k * variablePower R v l = variablePower R v (k+l) := by
  simp only [variablePower,AddMonoidAlgebra.single_mul_single,Finsupp.single_add,one_mul]

theorem restrict_outside_power (e : U ↪ V) (v : V) (hv : v ∉ Set.range e) (k : ℤ) :
    restrictVars e (variablePower R v k) = if k = 0 then 1 else 0 := by
  classical
  by_cases hk : k = 0
  · subst k
    simp only [variablePower_zero,if_true]
    simpa only [map_one] using restrict_rename e (1 : LaurentPoly R U)
  · rw [if_neg hk]
    ext d
    have hne : Finsupp.single v k ≠ extendExponent e d := by
      intro h
      have hv' : extendExponent e d v = 0 := Finsupp.mapDomain_of_notMem_range d v hv
      have h' := congrArg (fun t : Exponent V ↦ t v) h
      exact hk (by simpa only [Finsupp.single_eq_same,hv'] using h')
    change (Finsupp.single (Finsupp.single v k) (1 : R)) (extendExponent e d) = 0
    rw [Finsupp.single_apply,if_neg hne]

abbrev extractZero {n : ℕ} : LaurentPoly R (Fin (n+1)) →ₗ[R] LaurentPoly R (Fin n) :=
  restrictVars (Fin.succEmb n)

abbrev older {n : ℕ} : LaurentPoly R (Fin n) →+* LaurentPoly R (Fin (n+1)) :=
  rename (Fin.succEmb n)

def putZero {n : ℕ} (k : ℤ) (F : LaurentPoly R (Fin n)) : LaurentPoly R (Fin (n+1)) :=
  variablePower R (0 : Fin (n+1)) k * older F

theorem extractZero_mul_older {n : ℕ} (F : LaurentPoly R (Fin (n+1))) (G : LaurentPoly R (Fin n)) :
    extractZero (F * older G) = extractZero F * G := restrict_mul_rename _ _ _

@[simp] theorem constantTerm_extractZero {n : ℕ} (F : LaurentPoly R (Fin (n+1))) :
    constantTerm (extractZero F) = constantTerm F := constantTerm_restrict _ _

@[simp] theorem extractZero_putZero {n : ℕ} (k : ℤ) (P : LaurentPoly R (Fin n)) :
    extractZero (putZero k P) = if k = 0 then P else 0 := by
  have h : (0 : Fin (n+1)) ∉ Set.range (Fin.succEmb n) := by
    rintro ⟨j,hj⟩
    exact Fin.succ_ne_zero j hj
  rw [putZero,extractZero_mul_older]
  change restrictVars (Fin.succEmb n) (variablePower R (0 : Fin (n+1)) k) * P = _
  rw [restrict_outside_power _ _ h]
  split <;> simp

@[simp] theorem putZero_mul {n : ℕ} (k l : ℤ) (P Q : LaurentPoly R (Fin n)) :
    putZero k P * putZero l Q = putZero (k+l) (P*Q) := by
  simp only [putZero,map_mul,← variablePower_add]
  ac_rfl

/-- Finite positive and negative Laurent slices pair exactly at matching degrees. -/
theorem extractZero_finite_pairing {n : ℕ} (s t : Finset ℕ)
    (A B : ℕ → LaurentPoly R (Fin n)) :
    extractZero ((∑ i ∈ s, putZero (i : ℤ) (A i)) *
      ∑ j ∈ t, putZero (-(j : ℤ)) (B j)) = ∑ i ∈ s ∩ t, A i * B i := by
  classical
  calc
    _ = ∑ i ∈ s, if i ∈ t then A i * B i else 0 := by
      rw [Finset.sum_mul,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum,map_sum]
      simp only [putZero_mul,extractZero_putZero,← sub_eq_add_neg,sub_eq_zero,Int.natCast_inj]
      simp
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1

@[simp] lemma variablePower_one_pow (v : V) (k : ℕ) :
    (variablePower R v 1)^k = variablePower R v (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k hk => rw [pow_succ,hk,variablePower_add,Nat.cast_succ]

/-- Evaluation at the distinguished coordinate, leaving the other Laurent variables as coefficients. -/
def evaluateZeroCoordinate {n : ℕ} :
    Polynomial (LaurentPoly R (Fin n)) →+* LaurentPoly R (Fin (n+1)) :=
  Polynomial.eval₂RingHom older (variablePower R (0 : Fin (n+1)) 1)

theorem evaluateZeroCoordinate_eq_sum {n : ℕ} (P : Polynomial (LaurentPoly R (Fin n))) :
    evaluateZeroCoordinate P = ∑ k ∈ P.support, putZero (k : ℤ) (P.coeff k) := by
  change Polynomial.eval₂ older (variablePower R (0 : Fin (n+1)) 1) P = _
  rw [Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro i _
  rw [variablePower_one_pow,putZero,mul_comm]

/-- Direct bridge between a univariate polynomial insertion and finitely many geometric coefficients. -/
theorem extractZero_polynomial_pairing {n : ℕ} (P : Polynomial (LaurentPoly R (Fin n)))
    (t : Finset ℕ) (B : ℕ → LaurentPoly R (Fin n)) :
    extractZero (evaluateZeroCoordinate P * ∑ j ∈ t, putZero (-(j : ℤ)) (B j)) =
      ∑ j ∈ P.support ∩ t, P.coeff j * B j := by
  rw [evaluateZeroCoordinate_eq_sum,extractZero_finite_pairing]

theorem extractZero_polynomial_pairing_of_degree {n : ℕ} (P : Polynomial (LaurentPoly R (Fin n)))
    (D : ℕ) (hD : P.natDegree ≤ D) (B : ℕ → LaurentPoly R (Fin n)) :
    extractZero (evaluateZeroCoordinate P * ∑ j ∈ Finset.range (D+1), putZero (-(j : ℤ)) (B j)) =
      ∑ j ∈ P.support, P.coeff j * B j := by
  rw [extractZero_polynomial_pairing,Finset.inter_eq_left.mpr]
  intro j hj
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp _ hj).trans hD))


end Mo375271.PartialCT

end

end FileScopeLaurentPartialCT

-- LaurentNegativeJets
section FileScopeLaurentNegativeJets

open scoped BigOperators
open Mo375271.LaurentCT Mo375271.PartialCT
noncomputable section
namespace Mo375271.NegativeJets
variable {A R I : Type*} [CommSemiring A] [CommSemiring R]

theorem coeff_product_trunc (s : Finset I) (F : I → PowerSeries A) (D : ℕ) {k : ℕ} (hk : k < D) :
    (∏ i ∈ s, PowerSeries.trunc D (F i)).coeff k = PowerSeries.coeff k (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Polynomial.coeff_mul,PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ hab
    have h : a+b=k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [PowerSeries.coeff_trunc,if_pos (show a < D by omega),ih (show b < D by omega)]

def negativeEval {n : ℕ} :
    Polynomial (LaurentPoly R (Fin n)) →+* LaurentPoly R (Fin (n+1)) :=
  Polynomial.eval₂RingHom older (variablePower R (0 : Fin (n+1)) (-1))

lemma variablePower_neg_one_pow {V : Type*} (v : V) (j : ℕ) :
    (variablePower R v (-1))^j = variablePower R v (-(j : ℤ)) := by
  induction j with
  | zero => simp
  | succ j hj => rw [pow_succ,hj,variablePower_add,Nat.cast_succ,neg_add_rev,add_comm]

theorem negativeEval_eq_sum {n : ℕ} (Q : Polynomial (LaurentPoly R (Fin n))) :
    negativeEval Q = ∑ k ∈ Q.support, putZero (-(k : ℤ)) (Q.coeff k) := by
  change Polynomial.eval₂ older (variablePower R (0 : Fin (n+1)) (-1)) Q = _
  rw [Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro j _
  rw [variablePower_neg_one_pow,putZero,mul_comm]

theorem extractZero_two_polynomials {n : ℕ} (P Q : Polynomial (LaurentPoly R (Fin n))) :
    extractZero (evaluateZeroCoordinate P * negativeEval Q) = ∑ j ∈ P.support, P.coeff j * Q.coeff j := by
  classical
  rw [negativeEval_eq_sum,extractZero_polynomial_pairing]
  apply Finset.sum_subset Finset.inter_subset_left
  intro j hj hnot
  have hjq : j ∉ Q.support := fun h ↦ hnot (Finset.mem_inter.mpr ⟨hj,h⟩)
  rw [Polynomial.notMem_support_iff.mp hjq,mul_zero]

def negativeJet {n : ℕ} (D : ℕ) (F : PowerSeries (LaurentPoly R (Fin n))) : LaurentPoly R (Fin (n+1)) :=
  negativeEval (PowerSeries.trunc (D+1) F)

theorem extractZero_product_negativeJets {n : ℕ} (P : Polynomial (LaurentPoly R (Fin n)))
    (s : Finset I) (F : I → PowerSeries (LaurentPoly R (Fin n))) (D : ℕ) (hD : P.natDegree ≤ D) :
    extractZero (evaluateZeroCoordinate P * ∏ i ∈ s, negativeJet D (F i)) =
      ∑ k ∈ P.support, P.coeff k * PowerSeries.coeff k (∏ i ∈ s, F i) := by
  simp only [negativeJet,← map_prod,extractZero_two_polynomials]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coeff_product_trunc s F (D+1) ((Polynomial.le_natDegree_of_mem_supp _ hk).trans_lt (Nat.lt_succ_of_le hD))]

end Mo375271.NegativeJets
end

end FileScopeLaurentNegativeJets

-- LaurentTruncation
section FileScopeLaurentTruncation

open scoped BigOperators
open Mo375271.LaurentCT

noncomputable section
namespace Mo375271.LaurentTruncation

/-- A term from an oriented edge contributes a nonnegative power at the earlier vertex,
and a nonpositive power, of at least that magnitude, at the later vertex. -/
structure Transfer (V : Type*) where
  earlier : V
  later : V
  gain : ℕ
  loss : ℕ
  gain_le_loss : gain ≤ loss

def Transfer.exponent {V : Type*} (t : Transfer V) : Exponent V :=
  Finsupp.single t.earlier (t.gain : ℤ) - Finsupp.single t.later (t.loss : ℤ)

variable {V I L : Type*} [Fintype V] [LinearOrder L]

/-- Sum of the exponents at and after a cutoff in an arbitrary ranking of the variables.
The ranking need not be injective. -/
def tailDegree (rank : V → L) (cut : L) : Exponent V →+ ℤ where
  toFun d := ∑ v : V, if cut ≤ rank v then d v else 0
  map_zero' := by simp
  map_add' d e := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : cut ≤ rank v <;> simp [h]

lemma tailDegree_single (rank : V → L) (cut : L) (v : V) (k : ℤ) :
    tailDegree rank cut (Finsupp.single v k) = if cut ≤ rank v then k else 0 := by
  classical
  change (∑ j : V, if cut ≤ rank j then (Finsupp.single v k) j else 0) = _
  calc
    _ = (if cut ≤ rank v then (Finsupp.single v k) v else 0) := by
      apply Finset.sum_eq_single v
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    _ = _ := by rw [Finsupp.single_eq_same]

lemma tailDegree_le_total (rank : V → L) (cut : L) (base : Exponent V) (hn : ∀ j, 0 ≤ base j) :
    tailDegree rank cut base ≤ ∑ j : V, base j := by
  apply Finset.sum_le_sum
  intro j _
  by_cases h : cut ≤ rank j <;> simp [h,hn]

lemma tailDegree_transfer_nonpos (rank : V → L) (cut : L) (t : Transfer V)
    (hord : rank t.earlier < rank t.later) : tailDegree rank cut t.exponent ≤ 0 := by
  rw [Transfer.exponent,map_sub,tailDegree_single,tailDegree_single]
  by_cases h : cut ≤ rank t.earlier
  · simp [h,h.trans hord.le,t.gain_le_loss]
  · by_cases h' : cut ≤ rank t.later <;> simp [h,h']

lemma tailDegree_transfer_later (rank : V → L) (t : Transfer V)
    (hord : rank t.earlier < rank t.later) :
    tailDegree rank (rank t.later) t.exponent = -(t.loss : ℤ) := by
  rw [Transfer.exponent,map_sub,tailDegree_single,tailDegree_single]
  simp [not_le.mpr hord]

/-- Every denominator order in a constant monomial is bounded by the polynomial insertion's
total degree. This bound is independent of the number of factors. -/
theorem order_le_of_zero_exponent (rank : V → L) (edges : Finset I) (terms : I → Transfer V)
    (ordered : ∀ i ∈ edges, rank (terms i).earlier < rank (terms i).later)
    (base : Exponent V) (hn : ∀ j, 0 ≤ base j) (D : ℕ) (hD : (∑ j : V, base j) ≤ D)
    (balance : base + ∑ i ∈ edges, (terms i).exponent = 0) :
    ∀ i ∈ edges, (terms i).loss ≤ D := by
  classical
  intro i hi
  let cut := rank (terms i).later
  have nonpos : ∑ j ∈ edges.erase i, tailDegree rank cut (terms j).exponent ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦ tailDegree_transfer_nonpos rank cut (terms j)
      (ordered j (Finset.mem_of_mem_erase hj))
  have total := congrArg (tailDegree rank cut) balance
  rw [map_add,map_sum,map_zero,← Finset.add_sum_erase edges _ hi,tailDegree_transfer_later rank _ (ordered i hi)] at total
  have hb := (tailDegree_le_total rank cut base hn).trans hD
  omega

variable {R : Type*} [CommSemiring R]

/-- Support bound for the combined, ordinary polynomial insertion. -/
def PolynomialBounded (D : ℕ) (P : LaurentPoly R V) : Prop :=
  ∀ d, P.coeff d ≠ 0 → (∀ j, 0 ≤ d j) ∧ (∑ j : V, d j) ≤ D

theorem constantTerm_selected_eq_zero (rank : V → L) (edges : Finset I) (terms : I → Transfer V)
    (ordered : ∀ i ∈ edges, rank (terms i).earlier < rank (terms i).later)
    (w : I → R) (D : ℕ) (P : LaurentPoly R V) (hP : PolynomialBounded D P)
    (bad : ∃ i ∈ edges, D < (terms i).loss) :
    constantTerm (P * ∏ i ∈ edges, AddMonoidAlgebra.single (terms i).exponent (w i)) = 0 := by
  classical
  rw [AddMonoidAlgebra.prod_single,constantTerm,AddMonoidAlgebra.coeff_mul_single_apply,zero_add]
  apply mul_eq_zero_of_left
  by_contra hn
  obtain ⟨hpos,hD⟩ := hP _ hn
  have orders := order_le_of_zero_exponent rank edges terms ordered _ hpos D hD (neg_add_cancel _)
  obtain ⟨i,hi,hbad⟩ := bad
  exact (not_lt_of_ge (orders i hi)) hbad

/-- Truncating every geometric edge expansion at the same order D preserves the multivariate
constant term. This applies to every finite partial sum of every edge, for any graph. -/
theorem constantTerm_truncate [Fintype I] {T : I → Type*} (rank : V → L)
    (choices : (i : I) → Finset (T i)) (terms : (i : I) → T i → Transfer V)
    (ordered : ∀ i t, t ∈ choices i → rank (terms i t).earlier < rank (terms i t).later)
    (w : (i : I) → T i → R) (D : ℕ) (P : LaurentPoly R V) (hP : PolynomialBounded D P) :
    constantTerm (P * ∏ i : I, ∑ t ∈ choices i, AddMonoidAlgebra.single (terms i t).exponent (w i t)) =
      constantTerm (P * ∏ i : I, ∑ t ∈ (choices i).filter (fun t ↦ (terms i t).loss ≤ D),
        AddMonoidAlgebra.single (terms i t).exponent (w i t)) := by
  classical
  let keep (i : I) := (choices i).filter (fun t ↦ (terms i t).loss ≤ D)
  let mon (i : I) (t : T i) : LaurentPoly R V := AddMonoidAlgebra.single (terms i t).exponent (w i t)
  change constantTerm (P * ∏ i : I, ∑ t ∈ choices i, mon i t) =
    constantTerm (P * ∏ i : I, ∑ t ∈ keep i, mon i t)
  simp only [Finset.prod_univ_sum,Finset.mul_sum]
  change LaurentGraph.constantTermLinear (∑ y ∈ Fintype.piFinset choices, _) =
    LaurentGraph.constantTermLinear (∑ y ∈ Fintype.piFinset keep, _)
  rw [map_sum,map_sum]
  symm
  apply Finset.sum_subset
  · intro y hy
    exact Fintype.mem_piFinset.mpr fun i ↦ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy i)).1
  · intro y good bad
    have hex : ∃ i, D < (terms i (y i)).loss := by
      by_contra! h
      apply bad
      exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp good i,h i⟩
    obtain ⟨i,hi⟩ := hex
    exact constantTerm_selected_eq_zero rank Finset.univ (fun j ↦ terms j (y j))
      (fun j _ ↦ ordered j _ (Fintype.mem_piFinset.mp good j)) (fun j ↦ w j (y j)) D P hP
      ⟨i,Finset.mem_univ _,hi⟩

/-- The usual ring map from ordinary multivariate polynomials to Laurent polynomials. -/
def castExponent (V : Type*) : (V →₀ ℕ) →+ Exponent V :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

omit [Fintype V] in
@[simp] lemma castExponent_apply (d : V →₀ ℕ) (v : V) : castExponent V d v = (d v : ℤ) := rfl

omit [Fintype V] in
lemma castExponent_injective : Function.Injective (castExponent V) := by
  intro d e h
  ext i
  exact Int.natCast_inj.mp (congrArg (fun q : Exponent V ↦ q i) h)

def ordinary : MvPolynomial V R →+* LaurentPoly R V :=
  AddMonoidAlgebra.mapDomainRingHom R (castExponent V)

theorem ordinary_bounded (P : MvPolynomial V R) : PolynomialBounded P.totalDegree (ordinary P) := by
  intro e he
  have hr : e ∈ Set.range (castExponent V) := by
    by_contra hr
    exact he (Finsupp.mapDomain_of_notMem_range (AddMonoidAlgebra.coeff P) e hr)
  obtain ⟨d,rfl⟩ := hr
  have hd : MvPolynomial.coeff d P ≠ 0 := by
    change (Finsupp.mapDomain (castExponent V) (AddMonoidAlgebra.coeff P)) ((castExponent V) d) ≠ 0 at he
    rwa [Finsupp.mapDomain_apply castExponent_injective] at he
  have hs := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hd)
  rw [Finsupp.sum_fintype d (fun _ n ↦ n) (by simp)] at hs
  refine ⟨fun v ↦ Int.natCast_nonneg _,?_⟩
  simp only [castExponent_apply,← Nat.cast_sum]
  exact_mod_cast hs

theorem constantTerm_of_equal_truncations [Fintype I] {T : I → Type*} (rank : V → L)
    (choices choices' : (i : I) → Finset (T i)) (terms : (i : I) → T i → Transfer V)
    (ho : ∀ i t, t ∈ choices i → rank (terms i t).earlier < rank (terms i t).later)
    (ho' : ∀ i t, t ∈ choices' i → rank (terms i t).earlier < rank (terms i t).later)
    (w : (i : I) → T i → R) (D : ℕ) (P : LaurentPoly R V) (hP : PolynomialBounded D P)
    (agree : ∀ i, (choices i).filter (fun t ↦ (terms i t).loss ≤ D) =
      (choices' i).filter (fun t ↦ (terms i t).loss ≤ D)) :
    constantTerm (P * ∏ i : I, ∑ t ∈ choices i, AddMonoidAlgebra.single (terms i t).exponent (w i t)) =
      constantTerm (P * ∏ i : I, ∑ t ∈ choices' i, AddMonoidAlgebra.single (terms i t).exponent (w i t)) := by
  rw [constantTerm_truncate rank choices terms ho w D P hP,constantTerm_truncate rank choices' terms ho' w D P hP]
  simp_rw [agree]

end Mo375271.LaurentTruncation

end

end FileScopeLaurentTruncation

-- LaurentGrowthCT
section FileScopeLaurentGrowthCT

open scoped BigOperators
open Mo375271.LaurentCT Mo375271.PartialCT Mo375271.NegativeJets
open Mo375271.LaurentTruncation Mo375271.CornerResidues Mo375271.CornerMoments

noncomputable section
namespace Mo375271.GrowthConstantTerm
variable {R V : Type*} [CommRing R]

@[simp] theorem ordinary_C (r : R) :
    ordinary (MvPolynomial.C r : MvPolynomial V R) = algebraMap R (LaurentPoly R V) r :=
  (AddMonoidAlgebra.mapDomainAlgHom R R (castExponent V)).commutes r

@[simp] theorem ordinary_X (j : V) :
    ordinary (MvPolynomial.X j : MvPolynomial V R) = variablePower R j 1 := by
  change AddMonoidAlgebra.mapDomain (castExponent V)
    (AddMonoidAlgebra.single (Finsupp.single j 1) (1:R)) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  unfold variablePower
  congr 1
  exact Finsupp.mapRange_single (hf := (Nat.castAddMonoidHom ℤ).map_zero)

@[simp] theorem rename_variablePower {W : Type*} (e : V ↪ W) (v : V) (k : ℤ) :
    rename e (variablePower R v k) = variablePower R (e v) k := by
  rw [variablePower,rename_single,variablePower]
  congr 1
  exact Finsupp.mapDomain_single

@[simp] theorem older_algebraMap {n : ℕ} (r : R) :
    older ((algebraMap R (LaurentPoly R (Fin n))) r) = algebraMap R (LaurentPoly R (Fin (n+1))) r :=
  (AddMonoidAlgebra.mapDomainAlgHom R R (extendExponent (Fin.succEmb n))).commutes r

theorem ordinary_split {n : ℕ} (P : Pol (n+1) R) :
    ordinary P = evaluateZeroCoordinate ((MvPolynomial.finSuccEquiv R n P).map ordinary) := by
  let rhs := evaluateZeroCoordinate.comp ((Polynomial.mapRingHom (ordinary (V := Fin n) (R := R))).comp
    (MvPolynomial.finSuccEquiv R n).toRingHom)
  have h : ordinary = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ordinary (MvPolynomial.C r) = Polynomial.eval₂ older (variablePower R (0 : Fin (n+1)) 1)
        (Polynomial.map ordinary ((MvPolynomial.finSuccEquiv R n) (MvPolynomial.C r)))
      simp only [MvPolynomial.finSuccEquiv_apply,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.map_C,
        Polynomial.eval₂_C,ordinary_C,older_algebraMap]
    · intro i
      change ordinary (MvPolynomial.X i) = Polynomial.eval₂ older (variablePower R (0 : Fin (n+1)) 1)
        (Polynomial.map ordinary ((MvPolynomial.finSuccEquiv R n) (MvPolynomial.X i)))
      induction i using Fin.cases with
      | zero => simp only [ordinary_X,MvPolynomial.finSuccEquiv_X_zero,Polynomial.map_X,Polynomial.eval₂_X]
      | succ i =>
        rw [ordinary_X,MvPolynomial.finSuccEquiv_X_succ,Polynomial.map_C,Polynomial.eval₂_C,ordinary_X]
        exact (rename_variablePower (Fin.succEmb n) i 1).symm
  exact DFunLike.congr_fun h P

def oneOldSeries {n : ℕ} (a b : R) (j : Fin n) : PowerSeries (LaurentPoly R (Fin n)) :=
  forwardFactor (algebraMap R _ a) (algebraMap R _ b) (variablePower R j 1)

def youngestPairs (a b : R) (D n : ℕ) : LaurentPoly R (Fin (n+1)) :=
  ∏ j : Fin n, negativeJet D (oneOldSeries a b j)

theorem extractZero_youngestPairs {n : ℕ} (a b : R) (D : ℕ) (P : Pol (n+1) R)
    (hD : (MvPolynomial.finSuccEquiv R n P).natDegree ≤ D) :
    extractZero (ordinary P * youngestPairs a b D n) = ordinary (step a b P) := by
  rw [ordinary_split P,youngestPairs,extractZero_product_negativeJets _ _ _ _ (Polynomial.natDegree_map_le.trans hD),
    map_step]
  simp only [pair,forwardProduct,ordinary_C,ordinary_X,oneOldSeries]

/-- Product of the order-D rational-kernel jets for all pairs, newest coordinate first. -/
def recursiveKernels (a b : R) (D : ℕ) : (n : ℕ) → LaurentPoly R (Fin n)
  | 0 => 1
  | n+1 => youngestPairs a b D n * older (recursiveKernels a b D n)

@[simp] theorem constantTerm_algebraMap (r : R) :
    constantTerm (algebraMap R (LaurentPoly R V) r) = r := by
  change (AddMonoidAlgebra.single (0 : Exponent V) r).coeff 0 = r
  simp

theorem iterate_eq_constantTerm_recursive (a b : R) (D n : ℕ) (P : Pol n R)
    (hD : cutoff a b n P ≤ D) :
    iterate a b n P = constantTerm (ordinary P * recursiveKernels a b D n) := by
  induction n with
  | zero =>
    obtain ⟨r,rfl⟩ := MvPolynomial.C_surjective (Fin 0) P
    simp only [iterate,recursiveKernels,MvPolynomial.eval_C,mul_one,ordinary_C,constantTerm_algebraMap]
  | succ n ih =>
    obtain ⟨hfirst,hrest⟩ := max_le_iff.mp hD
    rw [recursiveKernels,← mul_assoc,← constantTerm_extractZero,
      extractZero_mul_older,extractZero_youngestPairs _ _ _ _ hfirst]
    exact ih (step a b P) hrest

end Mo375271.GrowthConstantTerm
end

end FileScopeLaurentGrowthCT

-- LaurentCompleteKernels
section FileScopeLaurentCompleteKernels

open scoped BigOperators
open Mo375271.LaurentCT Mo375271.LaurentGraph Mo375271.PartialCT
open Mo375271.NegativeJets Mo375271.CornerResidues Mo375271.CornerMoments Mo375271.LaurentTruncation
open Classical

noncomputable section
namespace Mo375271.GrowthConstantTerm
variable {R U V : Type*} [CommRing R]

@[simp] lemma place_variablePower (f : U → V) (u : U) (k : ℤ) :
    place f (variablePower R u k) = variablePower R (f u) k := by
  change AddMonoidAlgebra.mapDomain (Finsupp.mapDomain f) (AddMonoidAlgebra.single (Finsupp.single u k) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single,Finsupp.mapDomain_single]
  rfl

def withZero {m n : ℕ} (f : Fin m → Fin n) : Fin (m+1) → Fin (n+1) :=
  Fin.cons 0 (fun i ↦ (f i).succ)

lemma place_older {m n : ℕ} (f : Fin m → Fin n) (P : LaurentPoly R (Fin m)) :
    place (withZero f) (older P) = older (place f P) := by
  change place _ (place (Fin.succEmb m) P) = place (Fin.succEmb n) (place f P)
  rw [place_comp,place_comp]
  congr 2

lemma place_putZero {m n : ℕ} (f : Fin m → Fin n) (k : ℤ) (P : LaurentPoly R (Fin m)) :
    place (withZero f) (putZero k P) = putZero k (place f P) := by
  rw [putZero,map_mul,place_variablePower,place_older,putZero]
  rfl

lemma negativeJet_eq_sum {n : ℕ} (D : ℕ) (F : PowerSeries (LaurentPoly R (Fin n))) :
    negativeJet D F = ∑ k ∈ Finset.range (D+1), putZero (-(k : ℤ)) (PowerSeries.coeff k F) := by
  change Polynomial.eval₂ older (variablePower R (0 : Fin (n+1)) (-1)) (PowerSeries.trunc (D+1) F) = _
  rw [PowerSeries.eval₂_trunc_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [variablePower_neg_one_pow,putZero,mul_comm]

lemma place_negativeJet {m n : ℕ} (f : Fin m → Fin n) (D : ℕ) (F : PowerSeries (LaurentPoly R (Fin m))) :
    place (withZero f) (negativeJet D F) = negativeJet D (PowerSeries.map (place f) F) := by
  rw [negativeJet_eq_sum,negativeJet_eq_sum,map_sum]
  simp only [place_putZero,PowerSeries.coeff_map]

def pairKernel (a b : R) (D : ℕ) : LaurentPoly R (Fin 2) :=
  negativeJet D (oneOldSeries a b (0 : Fin 1))

def zeroEdge (n : ℕ) : Fin n ↪ Sym2 (Fin (n+1)) where
  toFun j := s(0,j.succ)
  inj' := by
    intro i j h
    rcases Sym2.eq_iff.mp h with h | h
    · exact Fin.succ_inj.mp h.2
    · exact (Fin.succ_ne_zero _ h.2).elim

lemma edgeFactor_zeroEdge {n : ℕ} (E : LaurentPoly R (Fin 2)) (j : Fin n) :
    edgeFactor E (zeroEdge n j) = place (withZero (fun _ : Fin 1 ↦ j)) E := by
  unfold edgeFactor
  congr 2
  funext z
  induction z using Fin.cases with
  | zero =>
    change min (0 : Fin (n+1)) j.succ = 0
    exact min_eq_left (Fin.zero_le _)
  | succ x =>
    simp only [if_neg (Fin.succ_ne_zero x),withZero,Fin.cons_succ]
    change max (0 : Fin (n+1)) j.succ = j.succ
    exact max_eq_right (Fin.zero_le _)

lemma zeroEdge_pairKernel {n : ℕ} (a b : R) (D : ℕ) (j : Fin n) :
    edgeFactor (pairKernel a b D) (zeroEdge n j) = negativeJet D (oneOldSeries a b j) := by
  rw [edgeFactor_zeroEdge,pairKernel,place_negativeJet]
  simp only [oneOldSeries,map_forwardFactor,place_algebraMap,place_variablePower]

lemma zeroEdge_disjoint (n : ℕ) :
    Disjoint (Finset.univ.map (zeroEdge n))
      (ClusterGraphs.edges ((⊤ : SimpleGraph (Fin n)).map (Fin.succEmb n))) := by
  apply Finset.disjoint_left.mpr
  rintro q hq htail
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hq
  change s(0,j.succ) ∈ ClusterGraphs.edges ((⊤ : SimpleGraph (Fin n)).map (Fin.succEmb n)) at htail
  simp only [ClusterGraphs.edges,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,
    SimpleGraph.map_adj] at htail
  obtain ⟨u,v,huv,hu,hv⟩ := htail
  exact Fin.succ_ne_zero _ hu

lemma complete_edges_succ (n : ℕ) :
    ClusterGraphs.edges (⊤ : SimpleGraph (Fin (n+1))) =
      Finset.univ.map (zeroEdge n) ∪ ClusterGraphs.edges ((⊤ : SimpleGraph (Fin n)).map (Fin.succEmb n)) := by
  ext q
  induction q using Sym2.inductionOn with
  | _ x y =>
    simp only [ClusterGraphs.edges,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,Finset.mem_union,
      SimpleGraph.map_adj,SimpleGraph.top_adj,Finset.mem_map,Finset.mem_univ,true_and]
    change (x ≠ y) ↔ (∃ j : Fin n, s(0,j.succ) = s(x,y)) ∨
      ∃ i j : Fin n, i ≠ j ∧ i.succ = x ∧ j.succ = y
    simp only [Sym2.eq_iff]
    have hz (j : Fin n) : (0 : Fin (n+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    induction x using Fin.cases with
    | zero => induction y using Fin.cases <;> simp [Fin.succ_ne_zero,hz]
    | succ i => induction y using Fin.cases <;> simp [Fin.succ_ne_zero,hz]

theorem edgeProduct_complete_succ (n : ℕ) (E : LaurentPoly R (Fin 2)) :
    edgeProduct E (⊤ : SimpleGraph (Fin (n+1))) =
      (∏ i : Fin n, edgeFactor E (zeroEdge n i)) * older (edgeProduct E (⊤ : SimpleGraph (Fin n))) := by
  calc
    _ = (∏ i : Fin n, edgeFactor E (zeroEdge n i)) *
        edgeProduct E ((⊤ : SimpleGraph (Fin n)).map (Fin.succEmb n)) := by
      rw [edgeProduct,complete_edges_succ,Finset.prod_union (zeroEdge_disjoint n),Finset.prod_map]
      rfl
    _ = _ := by
      congr 1
      exact edgeProduct_map (Fin.succOrderEmb n) E ⊤

theorem recursiveKernels_eq_edgeProduct (a b : R) (D n : ℕ) :
    recursiveKernels a b D n = edgeProduct (pairKernel a b D) (⊤ : SimpleGraph (Fin n)) := by
  induction n with
  | zero =>
    have he : ClusterGraphs.edges (⊤ : SimpleGraph (Fin 0)) = ∅ := by
      ext q
      exact Sym2.inductionOn q (fun i _ ↦ Fin.elim0 i)
    simp [recursiveKernels,edgeProduct,he]
  | succ n ih =>
    rw [recursiveKernels,ih,edgeProduct_complete_succ,youngestPairs]
    simp only [zeroEdge_pairKernel]

/-- Ordered corner moments equal a single multivariate Laurent constant term using exactly
the edges of the complete graph. The lower-index coordinate is the newest coordinate. -/
theorem iterate_eq_complete_constantTerm (a b : R) (D n : ℕ) (P : Pol n R)
    (hD : cutoff a b n P ≤ D) :
    iterate a b n P = constantTerm (ordinary P *
      edgeProduct (pairKernel a b D) (⊤ : SimpleGraph (Fin n))) := by
  rw [← recursiveKernels_eq_edgeProduct]
  exact iterate_eq_constantTerm_recursive a b D n P hD

@[simp] lemma negativeJet_one {n : ℕ} (D : ℕ) :
    negativeJet D (1 : PowerSeries (LaurentPoly R (Fin n))) = 1 := by
  rw [negativeJet,PowerSeries.trunc_one,map_one]

lemma negativeJet_sub {n : ℕ} (D : ℕ) (F G : PowerSeries (LaurentPoly R (Fin n))) :
    negativeJet D (F-G) = negativeJet D F - negativeJet D G := by
  simp only [negativeJet,map_sub]

lemma negativeJet_C_mul {n : ℕ} (D : ℕ) (r : LaurentPoly R (Fin n)) (F : PowerSeries (LaurentPoly R (Fin n))) :
    negativeJet D (PowerSeries.C r * F) = older r * negativeJet D F := by
  rw [negativeJet,PowerSeries.trunc_C_mul,map_mul]
  change Polynomial.eval₂ older (variablePower R (0 : Fin (n+1)) (-1)) (Polynomial.C r) * _ = _
  rw [Polynomial.eval₂_C]
  rfl

/-- Each nonconstant rational-kernel edge carries the scalar ab even after a finite cutoff. -/
theorem pairKernel_minus_one_dvd (a b : R) (D : ℕ) :
    algebraMap R (LaurentPoly R (Fin 2)) (a*b) ∣ pairKernel a b D - 1 := by
  let F : PowerSeries (LaurentPoly R (Fin 1)) := PowerSeries.X ^ 2 *
    geometricSeries (variablePower R (0 : Fin 1) 1 + algebraMap R _ a) *
    geometricSeries (variablePower R (0 : Fin 1) 1 + algebraMap R _ b)
  have h : oneOldSeries a b (0 : Fin 1) = 1 -
      PowerSeries.C (algebraMap R (LaurentPoly R (Fin 1)) (a*b)) * F := by
    simp only [oneOldSeries,forwardFactor,F,map_mul]
    ring
  use - negativeJet D F
  rw [pairKernel,h,negativeJet_sub,negativeJet_one,negativeJet_C_mul,older_algebraMap]
  ring


end Mo375271.GrowthConstantTerm
end

end FileScopeLaurentCompleteKernels

-- InsertionGraph
section FileScopeInsertionGraph

open scoped BigOperators
open OMA.S_mo_375271
open Mo375271 LaurentCT LaurentGraph LaurentTruncation GrowthConstantTerm PartialCT

noncomputable section

namespace Mo375271.InsertionGraph

variable {R U V : Type*} [CommRing R]

theorem place_variablePower (f : U → V) (u : U) (k : ℤ) :
    place f (variablePower R u k) = variablePower R (f u) k := by
  change AddMonoidAlgebra.mapDomain
    (Finsupp.mapDomain f) (AddMonoidAlgebra.single (Finsupp.single u k) (1 : R)) = _
  rw [AddMonoidAlgebra.mapDomain_single, Finsupp.mapDomain_single]
  rfl

theorem place_ordinary (f : U → V) (p : MvPolynomial U R) :
    place f (ordinary p) = ordinary (MvPolynomial.rename f p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [ordinary_C, place_algebraMap, MvPolynomial.rename_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp, MvPolynomial.rename_X, ordinary_X, place_variablePower]

def edgePositions {V : Type*} [LinearOrder V] (q : Sym2 V) (j : Fin 2) : V :=
  if j = 0 then lower q else upper q

@[simp] theorem edgePositions_zero {V : Type*} [LinearOrder V] (q : Sym2 V) :
    edgePositions q 0 = lower q := by simp [edgePositions]

@[simp] theorem edgePositions_one {V : Type*} [LinearOrder V] (q : Sym2 V) :
    edgePositions q 1 = upper q := by simp [edgePositions]

def insertionPolynomial (W : MvPolynomial (Fin 1) R) (J : MvPolynomial (Fin 2) R)
    (n : ℕ) : MvPolynomial (Fin n) R :=
  (∏ i : Fin n, MvPolynomial.rename (fun _ : Fin 1 => i) W) *
    (∏ q ∈ ClusterGraphs.edges (⊤ : SimpleGraph (Fin n)),
      MvPolynomial.rename (edgePositions q) J)

def interaction (J : MvPolynomial (Fin 2) R) (K : LaurentPoly R (Fin 2)) :
    LaurentPoly R (Fin 2) := ordinary J * K - 1

theorem interaction_dvd (J : MvPolynomial (Fin 2) R) (K : LaurentPoly R (Fin 2)) (d : R)
    (hJ : MvPolynomial.C d ∣ J - 1) (hK : algebraMap R (LaurentPoly R (Fin 2)) d ∣ K - 1) :
    algebraMap R (LaurentPoly R (Fin 2)) d ∣ interaction J K := by
  have hJ' : algebraMap R (LaurentPoly R (Fin 2)) d ∣ ordinary J - 1 := by
    simpa only [ordinary_C, map_sub, map_one] using map_dvd ordinary hJ
  rw [interaction, show ordinary J * K - 1 = (ordinary J - 1) * K + (K - 1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hJ' K) hK

theorem allPairs_insertions (W : MvPolynomial (Fin 1) R) (J : MvPolynomial (Fin 2) R)
    (K : LaurentPoly R (Fin 2)) (n : ℕ) :
    allPairs (ordinary W) (interaction J K) n =
      constantTerm (ordinary (insertionPolynomial W J n) *
        edgeProduct K (⊤ : SimpleGraph (Fin n))) := by
  have hfactor (q : Sym2 (Fin n)) :
      1 + edgeFactor (interaction J K) q = edgeFactor (ordinary J) q * edgeFactor K q := by
    change 1 + place (edgePositions q) (ordinary J * K - 1) = _
    rw [map_sub, map_mul, map_one, add_comm (1 : LaurentPoly R (Fin n)), sub_add_cancel]
    rfl
  rw [allPairs]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, ← mul_assoc]
  congr 1
  simp only [insertionPolynomial, map_mul, map_prod, vertexProduct, vertexFactor, edgeProduct,
    edgeFactor, place_ordinary]
  rfl

theorem allPairs_eq_iterate (W : MvPolynomial (Fin 1) R) (J : MvPolynomial (Fin 2) R)
    (a b : R) (D n : ℕ) (hD : CornerMoments.cutoff a b n (insertionPolynomial W J n) ≤ D) :
    allPairs (ordinary W) (interaction J (pairKernel a b D)) n =
      CornerMoments.iterate a b n (insertionPolynomial W J n) := by
  rw [allPairs_insertions, iterate_eq_complete_constantTerm a b D n _ hD]

end Mo375271.InsertionGraph

end

end FileScopeInsertionGraph

-- HistoryPairFactors
section FileScopeHistoryPairFactors

open scoped BigOperators
open OMA.S_mo_375271
open Mo375271.Corners Mo375271.CornerInsertions Mo375271.GammaNormalization
open Mo375271.PairFactors Mo375271.PositivePartition Mo375271.LaurentGraph

namespace Mo375271.HistoryPairFactors

noncomputable section

private theorem prod_erase_ite {V M : Type*} [DecidableEq V] [CommMonoid M]
    (s : Finset V) (u : V) (f : V → M) :
    (∏ v ∈ s.erase u, f v) = ∏ v ∈ s, if v=u then 1 else f v := by
  have he : s.erase u = s.filter (fun v => v ≠ u) := by ext v; simp [and_comm]
  rw [he, Finset.prod_filter]
  simp only [ite_not]

theorem transport_ordered_pairs {M : Type*} [CommMonoid M] {n : ℕ}
    (l : Nat.Partition n) (h : History n l) (f : (ℕ × ℕ) → (ℕ × ℕ) → M) :
    (∏ u ∈ cells l, ∏ v ∈ (cells l).erase u, f u v) =
    ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
      f (historyCells (l := l) h i) (historyCells (l := l) h j) := by
  simp_rw [prod_erase_ite]
  rw [← product_historyCells h (fun u => ∏ v ∈ cells l, if v=u then 1 else f u v)]
  apply Finset.prod_congr rfl
  intro i _
  rw [← product_historyCells h (fun v => if v = historyCells (l := l) h i then 1
    else f (historyCells (l := l) h i) v)]
  simp only [(historyCells_injective n l h).eq_iff]

private theorem product_edges_oriented {V M : Type*} [Fintype V] [LinearOrder V] [CommMonoid M]
    (f : V → V → M) :
    (∏ uv ∈ (Finset.univ : Finset (V × V)).filter (fun z => z.1 < z.2), f uv.1 uv.2) =
    ∏ q ∈ ClusterGraphs.edges (⊤ : SimpleGraph V), f (lower q) (upper q) := by
  classical
  refine Finset.prod_bij (fun uv _ => s(uv.1,uv.2)) ?_ ?_ ?_ ?_
  · intro uv huv
    have huv' := (Finset.mem_filter.mp huv).2
    simpa [ClusterGraphs.edges] using ne_of_lt huv'
  · intro uv huv wz hwz he
    have hu := (Finset.mem_filter.mp huv).2
    have hw := (Finset.mem_filter.mp hwz).2
    have el := congrArg lower he
    have eu := congrArg upper he
    apply Prod.ext
    · simpa [lower, min_eq_left hu.le, min_eq_left hw.le] using el
    · simpa [upper, max_eq_right hu.le, max_eq_right hw.le] using eu
  · intro q hq
    induction q using Sym2.inductionOn with
    | _ u v =>
      have hn : u ≠ v := by simpa [ClusterGraphs.edges] using hq
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact ⟨(u,v),by simp [hlt],rfl⟩
      · exact ⟨(v,u),by simp [hgt],Sym2.eq_swap⟩
  · intro uv huv
    have hu := (Finset.mem_filter.mp huv).2
    simp [lower, upper, min_eq_left hu.le, max_eq_right hu.le]

theorem ordered_pairs_eq_edges {V M : Type*} [Fintype V] [LinearOrder V] [CommMonoid M]
    (f : V → V → M) :
    (∏ u : V, ∏ v ∈ Finset.univ.erase u, f u v) =
      ∏ q ∈ ClusterGraphs.edges (⊤ : SimpleGraph V),
        (f (lower q) (upper q)*f (upper q) (lower q)) := by
  let L (u v : V) := if u<v then f u v else 1
  let H (u v : V) := if u<v then f v u else 1
  calc
    _ = (∏ u : V, ∏ v : V, L u v) * (∏ u : V, ∏ v : V, H v u) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro u _
      rw [← Finset.prod_mul_distrib, prod_erase_ite]
      apply Finset.prod_congr rfl
      intro v _
      rcases lt_trichotomy u v with hu | rfl | hv
      · simp [L, H, hu, not_lt.mpr hu.le, hu.ne.symm]
      · simp [L, H]
      · simp [L, H, hv, not_lt.mpr hv.le, hv.ne]
    _ = (∏ u : V, ∏ v : V, L u v) * (∏ u : V, ∏ v : V, H u v) := by
      congr 1
      exact Finset.prod_comm
    _ = ∏ uv : V × V, (L uv.1 uv.2 * H uv.1 uv.2) := by
      simp only [Fintype.prod_prod_type, Finset.prod_mul_distrib]
    _ = ∏ uv ∈ (Finset.univ : Finset (V × V)).filter (fun z => z.1 < z.2),
        (f uv.1 uv.2 * f uv.2 uv.1) := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro uv _
      by_cases h : uv.1 < uv.2 <;> simp [L, H, h]
    _ = _ := product_edges_oriented (fun u v => f u v * f v u)

theorem positivePack_history_edges {n : ℕ} (l : Nat.Partition n) (h : History n l)
    (phi psi : PowerSeries ℚ) {gamma g : PowerSeries ℚ} (hinv : gammaTail gamma * g = 1) :
    positivePack l phi psi g =
      (∏ i : Fin n, singleBody phi psi gamma g t1 t2 (location (historyCells (l := l) h i))) *
      ∏ q ∈ ClusterGraphs.edges (⊤ : SimpleGraph (Fin n)),
        pairBody gamma g t1 t2 (location (historyCells (l := l) h (lower q)))
          (location (historyCells (l := l) h (upper q))) := by
  rw [positivePack_eq_bodies l phi psi hinv]
  congr 1
  · exact (product_historyCells h (fun z => singleBody phi psi gamma g t1 t2 (location z))).symm
  · let f (u v : ℕ × ℕ) := tangentPair gamma g t1 t2 (location u-location v)
    rw [transport_ordered_pairs l h f, ordered_pairs_eq_edges, map_prod]
    rfl

end
end Mo375271.HistoryPairFactors

end FileScopeHistoryPairFactors

-- PolynomialDilation
section FileScopePolynomialDilation

open scoped BigOperators
open MvPolynomial OMA.S_mo_375271

namespace Mo375271.Dilation

abbrev P := QuadraticNumerator.TwoVariables

/-- Simultaneously substitute c times each variable. -/
noncomputable def dilate (c : ℚ) : P →ₐ[ℚ] P := aeval (fun i => C c * X i)

@[simp] theorem dilate_X (c : ℚ) (i : Fin 2) :
    dilate c (X i) = C c * X i := by simp [dilate]

theorem dilate_monomial (c : ℚ) (m : Fin 2 →₀ ℕ) (a : ℚ) :
    dilate c (monomial m a) = monomial m (c^m.degree*a) := by
  classical
  change eval₂ C (fun i => C c * X i) (monomial m a) = _
  simp only [eval₂_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    prod_X_pow_eq_monomial]
  rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, ← map_pow, C_mul_monomial,
    mul_one, C_mul_monomial, mul_comm a]

theorem coeff_dilate (c : ℚ) (p : P) (m : Fin 2 →₀ ℕ) :
    coeff m (dilate c p) = c^m.degree * coeff m p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [dilate_monomial]
    by_cases h : e = m
    · subst e
      simp
    · simp [coeff_monomial, h]
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq, mul_add]

theorem homogeneous_of_dilate_two (p : P) (d : ℕ)
    (h : dilate 2 p = C ((2 : ℚ)^d) * p) : p.IsHomogeneous d := by
  intro m hm
  change (Finsupp.weight (fun _ : Fin 2 => (1 : ℕ))) m = d
  rw [← Finsupp.degree_eq_weight_one]
  apply (pow_right_strictMono₀ (by norm_num : (1:ℚ) < 2)).injective
  apply mul_right_cancel₀ hm
  simpa only [coeff_dilate, coeff_C_mul] using congrArg (coeff m) h

theorem dilate_two_injective : Function.Injective (dilate 2) := by
  intro p q h
  ext m
  have he := congrArg (coeff m) h
  simp only [coeff_dilate] at he
  exact mul_left_cancel₀ (pow_ne_zero m.degree (by norm_num : (2:ℚ) ≠ 0)) he

private noncomputable def polyToField : P →+* Coeff :=
  (algebraMap P Coeff).comp (dilate 2).toRingHom

private theorem polyToField_injective : Function.Injective polyToField :=
  (IsFractionRing.injective P Coeff).comp dilate_two_injective

noncomputable def fieldDilate : Coeff →+* Coeff := IsFractionRing.lift polyToField_injective

theorem fieldDilate_poly (p : P) :
    fieldDilate (algebraMap P Coeff p) = algebraMap P Coeff (dilate 2 p) :=
  IsFractionRing.lift_algebraMap polyToField_injective p

noncomputable def fieldDilateAlg : Coeff →ₐ[ℚ] Coeff where
  __ := fieldDilate
  commutes' := fun q => RingHom.map_rat_algebraMap fieldDilate q

theorem fieldDilate_t1 : fieldDilate t1 = 2*t1 := by
  unfold t1
  rw [fieldDilate_poly, dilate_X, map_mul]
  rw [show (C (2 : ℚ) : P) = 2 from map_ofNat C 2, map_ofNat]

theorem fieldDilate_t2 : fieldDilate t2 = 2*t2 := by
  unfold t2
  rw [fieldDilate_poly, dilate_X, map_mul]
  rw [show (C (2 : ℚ) : P) = 2 from map_ofNat C 2, map_ofNat]

end Mo375271.Dilation

end FileScopePolynomialDilation

-- DilationWeights
section FileScopeDilationWeights

open scoped BigOperators PowerSeries
open OMA.S_mo_375271 PowerSeries
open Mo375271.GammaNormalization Mo375271.PairFactors Mo375271.PositivePartition

namespace Mo375271.Dilation

theorem fieldDilate_location (b : ℕ × ℕ) : fieldDilate (location b) = 2 * location b := by
  simp only [location, map_add, map_mul, map_natCast, fieldDilate_t1, fieldDilate_t2]
  ring

theorem fieldDilate_weight1 {d : ℕ} (p : Nat.Partition d) (b : ℕ × ℕ) :
    fieldDilate (weight1 p b) = 2 * weight1 p b := by
  simp only [weight1, map_sub, map_mul, map_natCast, fieldDilate_t1, fieldDilate_t2]
  ring

theorem fieldDilate_weight2 {d : ℕ} (p : Nat.Partition d) (b : ℕ × ℕ) :
    fieldDilate (weight2 p b) = 2 * weight2 p b := by
  simp only [weight2, map_add, map_neg, map_mul, map_natCast, fieldDilate_t1, fieldDilate_t2]
  ring

theorem fieldDilate_double : fieldDilate (t1*t2) = 4*(t1*t2) := by
  rw [map_mul, fieldDilate_t1, fieldDilate_t2]
  ring

theorem fieldDilate_euler {d : ℕ} (p : Nat.Partition d) :
    fieldDilate (tangentEuler p) = (4 : Coeff)^d * tangentEuler p := by
  unfold tangentEuler
  rw [map_prod]
  calc
    _ = ∏ b ∈ cells p, (4 : Coeff) * (weight1 p b * weight2 p b) := by
      apply Finset.prod_congr rfl
      intro b _
      rw [map_mul, fieldDilate_weight1, fieldDilate_weight2]
      ring
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Corners.registered_cells_card]

theorem fieldDilate_scaledEuler {d : ℕ} (p : Nat.Partition d) :
    fieldDilate ((t1*t2)^d * (tangentEuler p)⁻¹) = (t1*t2)^d * (tangentEuler p)⁻¹ := by
  rw [map_mul, map_pow, fieldDilate_double, map_inv₀, fieldDilate_euler, mul_inv_rev, mul_pow]
  calc
    _ = ((4 : Coeff)^d * ((4 : Coeff)^d)⁻¹) * ((t1*t2)^d * (tangentEuler p)⁻¹) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero d (by norm_num : (4 : Coeff) ≠ 0)), one_mul]

theorem fieldDilate_scalePower {w : Coeff} (hw : fieldDilate w = 2*w) (q : PowerSeries ℚ) :
    map fieldDilate (scalePower w q) = rescale (2 : Coeff) (scalePower w q) := by
  have he : map fieldDilate (scalePower w q) = scalePower (fieldDilate w) q :=
    map_scalePower fieldDilateAlg w q
  rw [he, hw]
  simp only [scalePower, RingHom.comp_apply, rescale_rescale, mul_comm w]

theorem fieldDilate_marker {d : ℕ} (p : Nat.Partition d) (phi : PowerSeries ℚ) :
    map fieldDilate (positiveMarker p phi) = rescale (2:Coeff) (positiveMarker p phi) := by
  simp only [positiveMarker, map_sum, fieldDilate_scalePower (fieldDilate_location _)]

theorem fieldDilate_weight {d : ℕ} (p : Nat.Partition d) (psi g : PowerSeries ℚ) :
    map fieldDilate (positiveWeight p psi g) = rescale (2:Coeff) (positiveWeight p psi g) := by
  simp only [positiveWeight, map_prod, map_mul, fieldDilate_scalePower (fieldDilate_location _),
    fieldDilate_scalePower (fieldDilate_weight1 _ _), fieldDilate_scalePower (fieldDilate_weight2 _ _)]

theorem fieldDilate_pack {d : ℕ} (p : Nat.Partition d) (phi psi g : PowerSeries ℚ) :
    map (map fieldDilate) (positivePack p phi psi g) =
      map (rescale (2 : Coeff)) (positivePack p phi psi g) := by
  unfold positivePack
  simp only [map_mul, map_C, fieldDilate_weight, ← rescale_map, map_exp, fieldDilate_marker]

end Mo375271.Dilation

end FileScopeDilationWeights

-- NormalizedDilation
section FileScopeNormalizedDilation

open scoped BigOperators PowerSeries
open OMA.S_mo_375271 PowerSeries
open Mo375271.GammaNormalization Mo375271.PositivePartition Mo375271.LogNaturality

namespace Mo375271.Dilation

/-- Normalize each term of Q-degree d by the d-th power of t1*t2. -/
noncomputable def normalized (phi psi g : PowerSeries ℚ) : PowerSeries MarkedPositive :=
  rescale (C (C (t1*t2))) (positivePartitionSeries phi psi g)

theorem coeff_normalized (d : ℕ) (phi psi g : PowerSeries ℚ) :
    coeff d (normalized phi psi g) = if d = 0 then 1 else
      ∑ p : Nat.Partition d,
        C (C ((t1*t2)^d * (tangentEuler p)⁻¹)) * positivePack p phi psi g := by
  classical
  by_cases hd : d = 0
  · subst d
    simp only [normalized, coeff_rescale, coeff_positivePartitionSeries, if_true, pow_zero, one_mul]
  · simp only [normalized, coeff_rescale, coeff_positivePartitionSeries, hd, if_false,
      positiveLocal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [positiveWithEuler, ← mul_assoc, ← map_pow, ← map_pow, ← map_mul, ← map_mul]

@[simp] theorem coeff_zero_normalized (phi psi g : PowerSeries ℚ) :
    coeff 0 (normalized phi psi g) = 1 := by simp [coeff_normalized]

private theorem rescale_constant (a b : Coeff) : rescale a (C b) = C b := by
  rw [rescale_eq_subst, subst_C]
  rfl

private theorem const_mul_covariant (w : Coeff) (hw : fieldDilate w = w)
    (z : MarkedPositive) (hz : map (map fieldDilate) z = map (rescale (2:Coeff)) z) :
    map (map fieldDilate) (C (C w) * z) = map (rescale (2:Coeff)) (C (C w) * z) := by
  simp only [map_mul, map_C, hw, rescale_constant, hz]

theorem normalized_covariant (phi psi g : PowerSeries ℚ) :
    map (map (map fieldDilate)) (normalized phi psi g) =
      map (map (rescale (2 : Coeff))) (normalized phi psi g) := by
  apply PowerSeries.ext
  intro d
  rw [coeff_map, coeff_map, coeff_normalized]
  split_ifs
  · simp only [map_one]
  · simp only [map_sum]
    apply Finset.sum_congr rfl
    intro p _
    exact const_mul_covariant _ (fieldDilate_scaledEuler p) _ (fieldDilate_pack p phi psi g)

theorem normalizedLog_eigen (phi psi g : PowerSeries ℚ) (n k m : ℕ) :
    fieldDilate (coeff m (coeff k (coeff n (logOf (normalized phi psi g))))) =
      (2:Coeff)^m * coeff m (coeff k (coeff n (logOf (normalized phi psi g)))) := by
  rw [← coeff_triple_logOf_map fieldDilate _ (coeff_zero_normalized phi psi g) n k m,
    normalized_covariant, coeff_marked_logOf_map _ _ (coeff_zero_normalized phi psi g),
    coeff_rescale]

end Mo375271.Dilation

end FileScopeNormalizedDilation

-- MassHomogeneity
section FileScopeMassHomogeneity

open OMA.S_mo_375271 Mo375271.NormalizedLog

namespace Mo375271.Dilation

theorem homogeneous_of_fieldEigen (c : P) (d : ℕ)
    (h : fieldDilate (algebraMap P Coeff c) = (2 : Coeff)^d * algebraMap P Coeff c) :
    c.IsHomogeneous d := by
  apply homogeneous_of_dilate_two
  apply IsFractionRing.injective P Coeff
  rw [← fieldDilate_poly, h, map_mul]
  rw [map_pow, map_pow, show (MvPolynomial.C (2 : ℚ) : P) = 2 from map_ofNat _ 2, map_ofNat]

theorem massCoefficient_eigen (n k : ℕ) (phi psi g : PowerSeries ℚ) :
    fieldDilate (massCoefficient n k phi psi g) =
      (2 : Coeff) ^ (2*n) * massCoefficient n k phi psi g :=
  normalizedLog_eigen phi psi g n k (2*n)

theorem massCoefficient_homogeneous (n k : ℕ) (phi psi g : PowerSeries ℚ) (c : P)
    (hc : massCoefficient n k phi psi g = algebraMap P Coeff c) :
    c.IsHomogeneous (2*n) := by
  apply homogeneous_of_fieldEigen
  rw [← hc, massCoefficient_eigen]

end Mo375271.Dilation

end FileScopeMassHomogeneity

-- TransposeSymmetry
section FileScopeTransposeSymmetry

open scoped BigOperators PowerSeries
open OMA.S_mo_375271
open Mo375271.Corners Mo375271.GammaNormalization Mo375271.PairFactors
open Mo375271.PositivePartition Mo375271.NormalizedLog Mo375271.LogNaturality

namespace Mo375271.TransposeSymmetry

noncomputable section

def transposePart {n : ℕ} (p : Nat.Partition n) : Nat.Partition n :=
  ofDiagram (partitionDiagram p).transpose (by
    simpa [YoungDiagram.transpose, Equiv.finsetCongr_apply, partitionDiagram_cells] using registered_cells_card p)

theorem diagram_transpose {n : ℕ} (p : Nat.Partition n) :
    partitionDiagram (transposePart p) = (partitionDiagram p).transpose := by
  apply YoungDiagram.ext
  rw [partitionDiagram_cells, transposePart, ofDiagram_cells]

theorem transpose_involutive {n : ℕ} : Function.Involutive (@transposePart n) := by
  intro p
  apply partition_ext_cells
  rw [← partitionDiagram_cells, diagram_transpose, diagram_transpose,
    YoungDiagram.transpose_transpose, partitionDiagram_cells]

def transposeEquiv (n : ℕ) : Nat.Partition n ≃ Nat.Partition n :=
  (transpose_involutive (n := n)).toPerm _

theorem transpose_cells {n : ℕ} (p : Nat.Partition n) :
    cells (transposePart p) = (cells p).map (Equiv.prodComm ℕ ℕ).toEmbedding := by
  rw [← partitionDiagram_cells, diagram_transpose]
  simp only [YoungDiagram.transpose, Equiv.finsetCongr_apply, partitionDiagram_cells]

theorem sum_transpose {A : Type*} [AddCommMonoid A] {n : ℕ}
    (p : Nat.Partition n) (f : ℕ × ℕ → A) :
    (∑ c ∈ cells (transposePart p), f c) = ∑ c ∈ cells p, f c.swap := by
  rw [transpose_cells, Finset.sum_map]
  rfl

theorem product_transpose {A : Type*} [CommMonoid A] {n : ℕ}
    (p : Nat.Partition n) (f : ℕ × ℕ → A) :
    (∏ c ∈ cells (transposePart p), f c) = ∏ c ∈ cells p, f c.swap := by
  rw [transpose_cells, Finset.prod_map]
  rfl

theorem arm_row {n : ℕ} (p : Nat.Partition n) (i j : ℕ) :
    arm p (i,j) = (partitionDiagram p).rowLen i-j-1 := by
  change rowSize (rows p) i-j-1 = _
  rw [partition_rowSize]

theorem leg_column {n : ℕ} (p : Nat.Partition n) (i j : ℕ) :
    leg p (i,j) = (partitionDiagram p).colLen j-i-1 := by
  let D := partitionDiagram p
  have hlen : (rows p).length = D.colLen 0 := by
    rw [← partitionDiagram_rows, YoungDiagram.length_rowLens]
  have hbound : D.colLen j ≤ (rows p).length := by rw [hlen]; exact D.colLen_anti 0 j (Nat.zero_le _)
  have hmem (k : ℕ) : j < rowSize (rows p) k ↔ k < D.colLen j := by
    rw [partition_rowSize, ← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_iff_lt_colLen]
  have hs : (Finset.range (rows p).length).filter
      (fun k => i < k ∧ j < rowSize (rows p) k) = Finset.Ioo i (D.colLen j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo, hmem]
    omega
  change ((Finset.range (rows p).length).filter (fun k => i < k ∧ j < rowSize (rows p) k)).card = _
  rw [hs, Nat.card_Ioo]

theorem transpose_arm {n : ℕ} (p : Nat.Partition n) (c : ℕ × ℕ) :
    arm (transposePart p) c.swap = leg p c := by
  obtain ⟨i,j⟩ := c
  rw [Prod.swap_prod_mk, arm_row, leg_column, diagram_transpose, YoungDiagram.rowLen_transpose]

theorem transpose_leg {n : ℕ} (p : Nat.Partition n) (c : ℕ × ℕ) :
    leg (transposePart p) c.swap = arm p c := by
  obtain ⟨i,j⟩ := c
  rw [Prod.swap_prod_mk, leg_column, arm_row, diagram_transpose, YoungDiagram.colLen_transpose]

abbrev Poly := Mo375271.QuadraticNumerator.TwoVariables
open Mo375271.QuadraticNumerator (swapVariables)

private def polyToField : Poly →+* Coeff :=
  (algebraMap Poly Coeff).comp (MvPolynomial.rename swapVariables).toRingHom

private theorem polyToField_injective : Function.Injective polyToField :=
  (IsFractionRing.injective Poly Coeff).comp
    (MvPolynomial.rename_injective swapVariables (Equiv.swap (0 : Fin 2) 1).injective)

def fieldSwap : Coeff →+* Coeff := IsFractionRing.lift polyToField_injective

theorem fieldSwap_poly (p : Poly) :
    fieldSwap (algebraMap Poly Coeff p) = algebraMap Poly Coeff (MvPolynomial.rename swapVariables p) :=
  IsFractionRing.lift_algebraMap polyToField_injective p

def fieldSwapAlg : Coeff →ₐ[ℚ] Coeff where
  __ := fieldSwap
  commutes' := fun q => RingHom.map_rat_algebraMap fieldSwap q

theorem fieldSwap_t1 : fieldSwap t1 = t2 := by
  rw [t1, fieldSwap_poly, MvPolynomial.rename_X, show swapVariables 0 = 1 by decide]
  rfl

theorem fieldSwap_t2 : fieldSwap t2 = t1 := by
  rw [t2, fieldSwap_poly, MvPolynomial.rename_X, show swapVariables 1 = 0 by decide]
  rfl

theorem fieldSwap_location (c : ℕ × ℕ) : fieldSwap (location c) = location c.swap := by
  simp [location, fieldSwap_t1, fieldSwap_t2, add_comm]

theorem fieldSwap_weight1 {n : ℕ} (p : Nat.Partition n) (c : ℕ × ℕ) :
    fieldSwap (weight1 p c) = weight2 (transposePart p) c.swap := by
  simp only [weight1, weight2, map_sub, map_mul, map_natCast, fieldSwap_t1, fieldSwap_t2,
    transpose_arm, transpose_leg]
  ring

theorem fieldSwap_weight2 {n : ℕ} (p : Nat.Partition n) (c : ℕ × ℕ) :
    fieldSwap (weight2 p c) = weight1 (transposePart p) c.swap := by
  simp only [weight1, weight2, map_add, map_mul, map_neg, map_natCast, fieldSwap_t1, fieldSwap_t2,
    transpose_arm, transpose_leg]
  ring

theorem fieldSwap_tangentEuler {n : ℕ} (p : Nat.Partition n) :
    fieldSwap (tangentEuler p) = tangentEuler (transposePart p) := by
  unfold tangentEuler
  rw [map_prod, product_transpose]
  apply Finset.prod_congr rfl
  intro c _
  rw [map_mul, fieldSwap_weight1, fieldSwap_weight2, mul_comm]

theorem fieldSwap_scalePower (w : Coeff) (q : PowerSeries ℚ) :
    PowerSeries.map fieldSwap (scalePower w q) = scalePower (fieldSwap w) q :=
  map_scalePower fieldSwapAlg w q

theorem fieldSwap_marker {n : ℕ} (p : Nat.Partition n) (phi : PowerSeries ℚ) :
    PowerSeries.map fieldSwap (positiveMarker p phi) = positiveMarker (transposePart p) phi := by
  unfold positiveMarker
  rw [map_sum, sum_transpose]
  simp only [fieldSwap_scalePower, fieldSwap_location]

theorem fieldSwap_weight {n : ℕ} (p : Nat.Partition n) (psi g : PowerSeries ℚ) :
    PowerSeries.map fieldSwap (positiveWeight p psi g) = positiveWeight (transposePart p) psi g := by
  unfold positiveWeight
  rw [map_prod, product_transpose]
  apply Finset.prod_congr rfl
  intro c _
  simp only [map_mul, fieldSwap_scalePower, fieldSwap_location, fieldSwap_weight1, fieldSwap_weight2]
  ac_rfl

theorem fieldSwap_pack {n : ℕ} (p : Nat.Partition n) (phi psi g : PowerSeries ℚ) :
    PowerSeries.map (PowerSeries.map fieldSwap) (positivePack p phi psi g) =
      positivePack (transposePart p) phi psi g := by
  simp only [positivePack, map_mul, PowerSeries.map_C, fieldSwap_weight, ← PowerSeries.rescale_map,
    PowerSeries.map_exp, fieldSwap_marker]

theorem fieldSwap_withEuler {n : ℕ} (p : Nat.Partition n) (phi psi g : PowerSeries ℚ) :
    PowerSeries.map (PowerSeries.map fieldSwap) (positiveWithEuler p phi psi g) =
      positiveWithEuler (transposePart p) phi psi g := by
  simp only [positiveWithEuler, map_mul, PowerSeries.map_C, map_inv₀, fieldSwap_tangentEuler, fieldSwap_pack]

theorem fieldSwap_local (n : ℕ) (phi psi g : PowerSeries ℚ) :
    PowerSeries.map (PowerSeries.map fieldSwap) (positiveLocal n phi psi g) = positiveLocal n phi psi g := by
  simp only [positiveLocal, map_sum, fieldSwap_withEuler]
  exact (transposeEquiv n).sum_comp (fun p => positiveWithEuler p phi psi g)

theorem fieldSwap_partitionSeries (phi psi g : PowerSeries ℚ) :
    PowerSeries.map (PowerSeries.map (PowerSeries.map fieldSwap)) (positivePartitionSeries phi psi g) =
      positivePartitionSeries phi psi g := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, coeff_positivePartitionSeries]
  split
  · rw [map_one]
  · rw [fieldSwap_local]

theorem fieldSwap_mass (phi psi g : PowerSeries ℚ) :
    PowerSeries.map (PowerSeries.map (PowerSeries.map fieldSwap)) (positiveMass (t1*t2) phi psi g) =
      positiveMass (t1*t2) phi psi g := by
  have hd : fieldSwap (t1*t2) = t1*t2 := by rw [map_mul, fieldSwap_t1, fieldSwap_t2, mul_comm]
  simp only [positiveMass, ← PowerSeries.rescale_map, fieldSwap_partitionSeries, PowerSeries.map_C,
    hd]

theorem fieldSwap_massCoefficient (n k : ℕ) (phi psi g : PowerSeries ℚ) :
    fieldSwap (massCoefficient n k phi psi g) = massCoefficient n k phi psi g := by
  unfold massCoefficient
  rw [← coeff_triple_logOf_map fieldSwap _ (coeff_zero_positiveMass _ _ _ _) n k (2*n), fieldSwap_mass]

theorem massCoefficient_polynomial_symmetry (n k : ℕ) (phi psi g : PowerSeries ℚ) (c : Poly)
    (hc : massCoefficient n k phi psi g = algebraMap Poly Coeff c) :
    MvPolynomial.rename swapVariables c = c := by
  apply IsFractionRing.injective Poly Coeff
  rw [← fieldSwap_poly, ← hc, fieldSwap_massCoefficient]

end
end Mo375271.TransposeSymmetry

end FileScopeTransposeSymmetry

-- CompleteDenominator
section FileScopeCompleteDenominator

open scoped BigOperators
open OMA.S_mo_375271
open Mo375271
open GammaNormalization PositivePartition NormalizedLog CoefficientCriterion
open Corners CornerMoments CornerInsertions InsertionJets HistoryMoments HistoryPairFactors
open NestedCoefficients GraphToNumerator InsertionGraph LaurentCT LaurentGraph LaurentTruncation
open GrowthConstantTerm

noncomputable section

namespace Mo375271

private noncomputable def parameterA : BaseSeries := doubleC (MvPolynomial.X 0 : CoefficientCriterion.P)
private noncomputable def parameterB : BaseSeries := doubleC (MvPolynomial.X 1 : CoefficientCriterion.P)

set_option maxHeartbeats 800000 in
private theorem parameterAB : parameterA * parameterB = parameter := by
  change doubleC (MvPolynomial.X 0 : CoefficientCriterion.P) * doubleC (MvPolynomial.X 1) = doubleC doubleWeight
  rw [doubleWeight, map_mul]

private theorem parameterA_map : mapDouble (algebraMap CoefficientCriterion.P Coeff) parameterA = doubleC t1 := by
  simp only [parameterA, mapDouble, doubleC, RingHom.comp_apply, PowerSeries.map_C]
  rfl

private theorem parameterB_map : mapDouble (algebraMap CoefficientCriterion.P Coeff) parameterB = doubleC t2 := by
  simp only [parameterB, mapDouble, doubleC, RingHom.comp_apply, PowerSeries.map_C]
  rfl

private theorem eval_history_insertions {n : ℕ} (l : Nat.Partition n) (h : History n l)
    (K M : ℕ) (phi psi : PowerSeries ℚ) {gamma g : PowerSeries ℚ}
    (hinv : gammaTail gamma * g = 1) :
    Agree₂ K M (evalAt (algebraMap CoefficientCriterion.P Coeff)
      (fun i => location (historyCells (l := l) h i))
      (insertionPolynomial (singleJet K M phi psi gamma g) (pairJet K M gamma g) n))
      (positivePack l phi psi g) := by
  rw [positivePack_history_edges l h phi psi hinv, insertionPolynomial, map_mul, map_prod, map_prod]
  apply Agree₂.mul
  · apply agree₂_prod
    intro i _
    exact singleJet_rename_agree K M _ (fun _ => i) phi psi gamma g
  · apply agree₂_prod
    intro q _
    simpa only [edgePositions_zero, edgePositions_one] using
      pairJet_rename_agree K M (fun i => location (historyCells (l := l) h i))
        (edgePositions q) gamma g

private theorem normalize_history_sum {n : ℕ} (l : Nat.Partition n) (phi psi g : PowerSeries ℚ) :
    (∑ h : History n l, doubleC (historyWeight (l := l) h) * positivePack l phi psi g) *
        ClusterGraphs.normalization n =
      doubleC (t1 * t2) ^ n * positiveWithEuler l phi psi g := by
  rw [← Finset.sum_mul, ← map_sum, historyWeight_sum_exact]
  have hnorm : ClusterGraphs.normalization (R := MarkedPositive) n =
      doubleC (1 / (n.factorial : Coeff)) := by
    rw [ClusterGraphs.normalization, ← RingHom.map_rat_algebraMap (doubleC : Coeff →+* MarkedPositive)]
    rw [map_div₀, map_one, map_natCast]
  rw [hnorm, mul_right_comm, ← map_mul]
  have hcoeff : ((n.factorial : Coeff) * (t1 * t2)^n / eulerProduct l) *
      (1 / (n.factorial : Coeff)) = (t1 * t2)^n * (eulerProduct l)⁻¹ := by
    simp only [div_eq_mul_inv, one_mul]
    calc
      _ = ((n.factorial : Coeff) * (n.factorial : Coeff)⁻¹) *
          ((t1 * t2)^n * (eulerProduct l)⁻¹) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
  rw [hcoeff, map_mul, map_pow, positiveWithEuler, mul_assoc]
  rfl

private theorem graph_prefix (K M D n : ℕ) (phi psi : PowerSeries ℚ) {gamma g : PowerSeries ℚ}
    (hinv : gammaTail gamma * g = 1)
    (hD : CornerMoments.cutoff parameterA parameterB n
      (insertionPolynomial (singleJet K M phi psi gamma g) (pairJet K M gamma g) n) ≤ D) :
    Agree₂ K M
      (PowerSeries.coeff n (mappedEgF (ordinary (singleJet K M phi psi gamma g))
        (interaction (pairJet K M gamma g) (pairKernel parameterA parameterB D))))
      (PowerSeries.coeff n (positiveMass (t1 * t2) phi psi g)) := by
  by_cases h0 : n = 0
  · subst n
    have hz : PowerSeries.coeff 0 (mappedEgF (ordinary (singleJet K M phi psi gamma g))
        (interaction (pairJet K M gamma g) (pairKernel parameterA parameterB D))) = 1 := by
      rw [mappedEgF, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ClusterGraphs.constantCoeff_egf, allPairs_zero, map_one]
    rw [hz, coeff_zero_positiveMass]
    exact Agree₂.refl _ _ _
  rw [mappedEgF, PowerSeries.coeff_map, ClusterGraphs.coeff_egf, allPairs_eq_iterate _ _ _ _ _ _ hD,
    map_mul]
  change Agree₂ K M (mapDouble (algebraMap CoefficientCriterion.P Coeff)
    (iterate parameterA parameterB n
      (insertionPolynomial (singleJet K M phi psi gamma g) (pairJet K M gamma g) n)) *
      mapDouble (algebraMap CoefficientCriterion.P Coeff) (ClusterGraphs.normalization n)) _
  rw [eval_iterate _ doubleC _ _ parameterA_map parameterB_map,
    ClusterGraphs.normalization, mapDouble_rat, ← ClusterGraphs.normalization,
    positiveMass, PowerSeries.coeff_rescale, coeff_positivePartitionSeries, if_neg h0, positiveLocal]
  unfold sumHistoryPolynomial
  rw [Finset.sum_mul, Finset.mul_sum]
  apply agree₂_sum
  intro l _
  refine ((agree₂_sum Finset.univ
    (g := fun h : History n l => doubleC (historyWeight (l := l) h) * positivePack l phi psi g)
    ?_).mul (Agree₂.refl _ _ _)).trans ?_
  · intro h _
    apply (Agree₂.refl _ _ _).mul
    exact eval_history_insertions l h K M phi psi hinv
  · rw [normalize_history_sum]
    exact Agree₂.refl _ _ _

theorem massPolynomial (n k : ℕ) (hn : 0 < n) (phi psi : PowerSeries ℚ)
    {gamma g : PowerSeries ℚ} (hinv : gammaTail gamma * g = 1) :
    ∃ c : CoefficientCriterion.P, massCoefficient n k phi psi g = algebraMap CoefficientCriterion.P Coeff c ∧
      doubleWeight ^ (n - 1) ∣ c := by
  let W := singleJet (k + 1) (2 * n + 1) phi psi gamma g
  let J := pairJet (k + 1) (2 * n + 1) gamma g
  let bound (j : ℕ) := CornerMoments.cutoff parameterA parameterB j (insertionPolynomial W J j)
  let D := (Finset.range (n + 1)).sup bound
  refine graphCoefficient_represents_mass hn phi psi g (ordinary W)
    (interaction J (pairKernel parameterA parameterB D)) ?_ ?_
  · apply interaction_dvd
    · exact pairJet_dvd _ _ _ _ hinv
    · rw [← parameterAB]
      exact pairKernel_minus_one_dvd _ _ _
  · intro j hj
    have hD : bound j ≤ D := Finset.le_sup (f := bound) (Finset.mem_range.mpr (by omega))
    exact graph_prefix _ _ D j phi psi hinv hD

end Mo375271

theorem OMA.solution : type_of% @OMA.S_mo_375271.main := by
  intro n k hn phi psi gamma hzero hone
  obtain ⟨g, hinv⟩ := exists_inverse_tail gamma hone
  obtain ⟨c, hc, hdvd⟩ := Mo375271.massPolynomial n k hn phi psi hinv
  apply denominator_of_massCoefficient (fun _ part => registered_cells_card part) hn k phi psi
    hzero hinv c hc hdvd
  · exact Mo375271.Dilation.massCoefficient_homogeneous n k phi psi g c hc
  · exact Mo375271.TransposeSymmetry.massCoefficient_polynomial_symmetry n k phi psi g c hc

end

end FileScopeCompleteDenominator
