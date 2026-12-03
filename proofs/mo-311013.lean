import OMAStatements.S_mo_311013
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-!
The cosine rule gives finite-difference bounds on each subtriangle perimeter.
They contract the spread of coordinate ratios between successive updates. A geometric
series bounds the normalized orbit, and the Cartesian area formula identifies its limit.
-/

noncomputable section

open Filter Topology
open scoped BigOperators

namespace OMA.S_mo_311013

noncomputable section

def HasComparison (F : Coordinates → Coordinates) (η : ℝ) : Prop :=
  ∀ (u v : Coordinates) (m M : ℝ), Positive u → Positive v → 0 < m →
    (∀ i, m * v i ≤ u i ∧ u i ≤ M * v i) →
    ∀ i, (m + η * (coordinateSum u / coordinateSum v - m)) * F v i ≤ F u i ∧
      F u i ≤ (M - η * (M - coordinateSum u / coordinateSum v)) * F v i

private theorem mass_pos {u : Coordinates} (h : Positive u) : 0 < coordinateSum u :=
  Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty

private theorem component_le_mass {u : Coordinates} (h : Positive u) (i : Fin 3) :
    u i ≤ coordinateSum u :=
  Finset.single_le_sum (fun j _ => (h j).le) (Finset.mem_univ i)

private theorem mass_bounds {u v : Coordinates} {m M : ℝ}
    (h : ∀ i, m * v i ≤ u i ∧ u i ≤ M * v i) :
    m * coordinateSum v ≤ coordinateSum u ∧ coordinateSum u ≤ M * coordinateSum v := by
  constructor
  · unfold coordinateSum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (h i).1)
  · unfold coordinateSum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (h i).2)

private theorem mass_ratio_bounds {u v : Coordinates} {m M : ℝ}
    (hv : Positive v) (h : ∀ i, m * v i ≤ u i ∧ u i ≤ M * v i) :
    m ≤ coordinateSum u / coordinateSum v ∧ coordinateSum u / coordinateSum v ≤ M :=
  ⟨(le_div_iff₀ (mass_pos hv)).2 (mass_bounds h).1,
    (div_le_iff₀ (mass_pos hv)).2 (mass_bounds h).2⟩

private theorem ratio_extrema {u v : Coordinates} (hu : Positive u) (hv : Positive v) :
    ∃ i j : Fin 3, 0 < u i / v i ∧
      ∀ k, (u i / v i) * v k ≤ u k ∧ u k ≤ (u j / v j) * v k := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin 3)) (fun k => u k / v k)
      Finset.univ_nonempty
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun k => u k / v k)
      Finset.univ_nonempty
  exact ⟨i, j, div_pos (hu i) (hv i), fun k =>
    ⟨(le_div_iff₀ (hv k)).1 (hi k (Finset.mem_univ k)),
      (div_le_iff₀ (hv k)).1 (hj k (Finset.mem_univ k))⟩⟩

private theorem mass_normalize {u : Coordinates} (hu : Positive u) : coordinateSum (normalize u) = 1 := by
  change (∑ i : Fin 3, u i / coordinateSum u) = 1
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  change coordinateSum u * (coordinateSum u)⁻¹ = 1
  rw [← div_eq_mul_inv, div_self (mass_pos hu).ne']

private theorem positive_normalize {u : Coordinates} (hu : Positive u) : Positive (normalize u) :=
  fun i => div_pos (hu i) (mass_pos hu)

private theorem mass_smul (c : ℝ) (u : Coordinates) : coordinateSum (c • u) = c * coordinateSum u := by
  simp only [coordinateSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

private theorem normalize_smul {c : ℝ} (hc : 0 < c) {u : Coordinates} (hu : Positive u) :
    normalize (c • u) = normalize u := by
  funext i
  simp only [normalize, Pi.smul_apply, smul_eq_mul, mass_smul]
  field_simp [hc.ne', (mass_pos hu).ne']

private theorem normalize_eq_smul (u : Coordinates) : normalize u = (coordinateSum u)⁻¹ • u := by
  funext i
  simp [normalize, div_eq_mul_inv, mul_comm]

private theorem normalized_step (F : Coordinates → Coordinates)
    (hF : ∀ u, Positive u → Positive (F u))
    (hH : ∀ (t : ℝ), 0 < t → ∀ u, Positive u → F (t • u) = t • F u)
    {u : Coordinates} (hu : Positive u) :
    normalize (F (normalize u)) = normalize (F u) := by
  rw [normalize_eq_smul u, hH _ (inv_pos.mpr (mass_pos hu)) u hu]
  exact normalize_smul (inv_pos.mpr (mass_pos hu)) (hF _ hu)

private theorem continuous_mass : Continuous coordinateSum := by
  unfold coordinateSum
  exact continuous_finsetSum _ (fun i _ => continuous_apply i)

private theorem normalized_dist_bound {u v : Coordinates} {b m M : ℝ}
    (hu : Positive u) (hv : Positive v) (hb : 0 < b) (hbm : b ≤ m)
    (h : ∀ i, m * v i ≤ u i ∧ u i ≤ M * v i) (i : Fin 3) :
    dist (normalize u i) (normalize v i) ≤ (M - m) / b := by
  have hU := mass_pos hu
  have hV := mass_pos hv
  obtain ⟨hlo, hhi⟩ := mass_ratio_bounds hv h
  have hgap : 0 ≤ M - m := sub_nonneg.mpr (hlo.trans hhi)
  let t := v i / coordinateSum u
  have ht : 0 ≤ t := div_nonneg (hv i).le hU.le
  have hvEq : coordinateSum u / coordinateSum v * t = normalize v i := by
    dsimp [t, normalize]
    field_simp [hU.ne', hV.ne']
  have hvlo : m * t ≤ normalize v i := by
    rw [← hvEq]
    exact mul_le_mul_of_nonneg_right hlo ht
  have hvhi : normalize v i ≤ M * t := by
    rw [← hvEq]
    exact mul_le_mul_of_nonneg_right hhi ht
  have hulo : m * t ≤ normalize u i := by
    dsimp [t, normalize]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h i).1 hU.le
  have huhi : normalize u i ≤ M * t := by
    dsimp [t, normalize]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h i).2 hU.le
  have ht_le : t ≤ 1 / b := by
    apply (div_le_div_iff₀ hU hb).2
    calc
      v i * b ≤ coordinateSum v * b := mul_le_mul_of_nonneg_right (component_le_mass hv i) hb.le
      _ = b * coordinateSum v := mul_comm _ _
      _ ≤ m * coordinateSum v := mul_le_mul_of_nonneg_right hbm hV.le
      _ ≤ 1 * coordinateSum u := by simpa using (mass_bounds h).1
  have hs : (M - m) * t ≤ (M - m) / b := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left ht_le hgap
  rw [Real.dist_eq]
  apply abs_le.mpr
  rw [sub_mul] at hs
  constructor <;> linarith only [hvlo, hvhi, hulo, huhi, hs]

private theorem unique_normalized (F : Coordinates → Coordinates) (η : ℝ)
    (hF : ∀ u, Positive u → Positive (F u))
    (hη : 0 < η) (hc : HasComparison F η)
    {u v : Coordinates} (hu : Positive u) (hv : Positive v)
    (hmu : coordinateSum u = 1) (hmv : coordinateSum v = 1)
    (hfu : normalize (F u) = u) (hfv : normalize (F v) = v) :
    u = v := by
  obtain ⟨i, j, hp, hb⟩ := ratio_extrema hu hv
  let m := u i / v i
  let M := u j / v j
  have hm : 0 < m := hp
  have hM : 0 < M := div_pos (hu j) (hv j)
  have hr : coordinateSum u / coordinateSum v = 1 := by rw [hmu, hmv, div_one]
  have hmin : m ≤ 1 := by simpa only [hr] using (mass_ratio_bounds hv hb).1
  have hmax : 1 ≤ M := by simpa only [hr] using (mass_ratio_bounds hv hb).2
  let a := coordinateSum (F u)
  let b := coordinateSum (F v)
  have ha : 0 < a := mass_pos (hF u hu)
  have hbpos : 0 < b := mass_pos (hF v hv)
  have eu (l : Fin 3) : F u l = u l * a :=
    (div_eq_iff ha.ne').1 (congrFun hfu l)
  have ev (l : Fin 3) : F v l = v l * b :=
    (div_eq_iff hbpos.ne').1 (congrFun hfv l)
  have em : u i = m * v i := by dsimp [m]; field_simp [(hv i).ne']
  have eM : u j = M * v j := by dsimp [M]; field_simp [(hv j).ne']
  have h1 : (m + η * (1 - m)) * b ≤ m * a := by
    apply (mul_le_mul_iff_of_pos_right (hv i)).mp
    calc
      (m + η * (1 - m)) * b * v i =
          (m + η * (coordinateSum u / coordinateSum v - m)) * F v i := by
            rw [hr, ev]; ring
      _ ≤ F u i := (hc u v m M hu hv hm hb i).1
      _ = (m * a) * v i := by rw [eu, em]; ring
  have h2 : M * a ≤ (M - η * (M - 1)) * b := by
    apply (mul_le_mul_iff_of_pos_right (hv j)).mp
    calc
      (M * a) * v j = F u j := by rw [eu, eM]; ring
      _ ≤ (M - η * (M - coordinateSum u / coordinateSum v)) * F v j :=
        (hc u v m M hu hv hm hb j).2
      _ = (M - η * (M - 1)) * b * v j := by rw [hr, ev]; ring
  have heq : a = b := by
    apply le_antisymm
    · apply (mul_le_mul_iff_of_pos_left hM).mp
      exact h2.trans (mul_le_mul_of_nonneg_right
        (sub_le_self _ (mul_nonneg hη.le (sub_nonneg.mpr hmax))) hbpos.le)
    · apply (mul_le_mul_iff_of_pos_left hm).mp
      exact (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hη.le (sub_nonneg.mpr hmin))) hbpos.le).trans h1
  rw [heq] at h1 h2
  have hm1 : m = 1 := by
    by_contra hne
    have hlt : m < 1 := lt_of_le_of_ne hmin hne
    have hbad := (mul_le_mul_iff_of_pos_right hbpos).mp h1
    linarith only [hbad, mul_pos hη (sub_pos.mpr hlt)]
  have hM1 : M = 1 := by
    by_contra hne
    have hlt : 1 < M := lt_of_le_of_ne hmax (Ne.symm hne)
    have hbad := (mul_le_mul_iff_of_pos_right hbpos).mp h2
    linarith only [hbad, mul_pos hη (sub_pos.mpr hlt)]
  funext l
  have h : m * v l ≤ u l ∧ u l ≤ M * v l := hb l
  simp only [hm1, hM1, one_mul] at h
  exact le_antisymm h.2 h.1

private theorem one_limit (F : Coordinates → Coordinates) (η : ℝ)
    (hcont : Continuous F)
    (hF : ∀ u, Positive u → Positive (F u))
    (hH : ∀ (t : ℝ), 0 < t → ∀ u, Positive u → F (t • u) = t • F u)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hcmp : HasComparison F η)
    (hinterior : ∀ i : Fin 3, ∃ δ > 0, ∀ u : Coordinates, Positive u → δ ≤ normalize (F u) i)
    (u : Coordinates) (hu : Positive u) :
    ∃ w : Coordinates, Positive w ∧ coordinateSum w = 1 ∧ normalize (F w) = w ∧
      Tendsto (fun n : ℕ => normalize (F^[n] u)) atTop (𝓝 w) := by
  let v : ℕ → Coordinates := fun n => F^[n] u
  have hv_step (n : ℕ) : v (n + 1) = F (v n) := Function.iterate_succ_apply' F n u
  have hp : ∀ n, Positive (v n) := by
    intro n
    induction n with
    | zero => exact hu
    | succ n ih => rw [hv_step n]; exact hF _ ih
  obtain ⟨i, j, hb, hbounds⟩ := ratio_extrema (hp 1) (hp 0)
  let b := v 1 i / v 0 i
  let B := v 1 j / v 0 j
  let r : ℕ → ℝ := fun n => coordinateSum (v (n + 1)) / coordinateSum (v n)
  let q := 1 - η
  let lo : ℕ → ℝ := Nat.rec b (fun n t => t + η * (r n - t))
  let hi : ℕ → ℝ := fun n => lo n + (B - b) * q ^ n
  have hlo_step (n : ℕ) : lo (n + 1) = lo n + η * (r n - lo n) := rfl
  have hhi_step (n : ℕ) : hi (n + 1) = hi n - η * (hi n - r n) := by
    simp only [hi, hlo_step, pow_succ, q]
    ring
  have hhi_zero : hi 0 = B := by
    change b + (B - b) * q ^ 0 = B
    rw [pow_zero, mul_one]
    ring
  have hstate (n : ℕ) :
      b ≤ lo n ∧ ∀ k, lo n * v n k ≤ v (n + 1) k ∧ v (n + 1) k ≤ hi n * v n k := by
    induction n with
    | zero =>
      rw [hhi_zero]
      exact ⟨le_rfl, hbounds⟩
    | succ n ih =>
      have hr := mass_ratio_bounds (hp n) ih.2
      have hpos : 0 < lo n := hb.trans_le ih.1
      constructor
      · rw [hlo_step]
        exact ih.1.trans (le_add_of_nonneg_right (mul_nonneg hη.le (sub_nonneg.mpr hr.1)))
      · intro k
        have h := hcmp (v (n + 1)) (v n) (lo n) (hi n) (hp (n + 1)) (hp n) hpos ih.2 k
        rw [hlo_step, hhi_step]
        simpa only [← hv_step n, ← hv_step (n + 1)] using h
  have hgeom (n : ℕ) (k : Fin 3) :
      dist (normalize (v n) k) (normalize (v (n + 1)) k) ≤ ((B - b) / b) * q ^ n := by
    rw [dist_comm]
    calc
      _ ≤ (hi n - lo n) / b :=
        normalized_dist_bound (hp (n + 1)) (hp n) hb (hstate n).1 (hstate n).2 k
      _ = _ := by dsimp only [hi]; ring
  have hs : Summable (fun n : ℕ => ((B - b) / b) * q ^ n) := by
    have hq₀ : 0 ≤ q := sub_nonneg.mpr hη₁
    have hq₁ : q < 1 := sub_lt_self _ hη
    exact (summable_geometric_of_lt_one hq₀ hq₁).mul_left _
  have hcoord (k : Fin 3) :
      ∃ z : ℝ, Tendsto (fun n : ℕ => normalize (v n) k) atTop (𝓝 z) :=
    cauchySeq_tendsto_of_complete
      (cauchySeq_of_dist_le_of_summable _ (fun n => hgeom n k) hs)
  let w : Coordinates := fun i => (hcoord i).choose
  have hw (i : Fin 3) : Tendsto (fun n : ℕ => normalize (v n) i) atTop (𝓝 (w i)) :=
    (hcoord i).choose_spec
  have ht : Tendsto (fun n : ℕ => normalize (v n)) atTop (𝓝 w) :=
    tendsto_pi_nhds.mpr hw
  have hshift (k : Fin 3) :
      Tendsto (fun n : ℕ => normalize (v (n + 1)) k) atTop (𝓝 (w k)) :=
    (hw k).comp (tendsto_add_atTop_nat 1)
  have hshift_vec :
      Tendsto (fun n : ℕ => normalize (v (n + 1))) atTop (𝓝 w) :=
    tendsto_pi_nhds.mpr hshift
  have hwp : Positive w := by
    intro k
    obtain ⟨δ, hδ, hk⟩ := hinterior k
    refine hδ.trans_le (ge_of_tendsto (hshift k) (Eventually.of_forall fun n => ?_))
    rw [hv_step n]
    exact hk _ (hp n)
  have hwm : coordinateSum w = 1 := by
    have hm := continuous_mass.continuousAt.tendsto.comp ht
    have hone : Tendsto (fun n : ℕ => coordinateSum (normalize (v n))) atTop (𝓝 (1 : ℝ)) := by
      convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)) using 1
      funext n
      exact mass_normalize (hp n)
    exact tendsto_nhds_unique hm hone
  have hF_lim : Tendsto (fun n : ℕ => F (normalize (v n))) atTop (𝓝 (F w)) :=
    hcont.continuousAt.tendsto.comp ht
  have hmass_lim : Tendsto (fun n : ℕ => coordinateSum (F (normalize (v n)))) atTop (𝓝 (coordinateSum (F w))) :=
    continuous_mass.continuousAt.tendsto.comp hF_lim
  have hn_lim : Tendsto (fun n : ℕ => normalize (F (normalize (v n)))) atTop (𝓝 (normalize (F w))) := by
    apply tendsto_pi_nhds.mpr
    intro k
    have h_num : Tendsto (fun n : ℕ => F (normalize (v n)) k) atTop (𝓝 (F w k)) :=
      (continuous_apply k).continuousAt.tendsto.comp hF_lim
    exact h_num.div hmass_lim (mass_pos (hF w hwp)).ne'
  have heq (n : ℕ) : normalize (F (normalize (v n))) = normalize (v (n + 1)) := by
    rw [hv_step n]
    exact normalized_step F hF hH (hp n)
  have hfix : normalize (F w) = w :=
    tendsto_nhds_unique (hn_lim.congr' (Eventually.of_forall heq)) hshift_vec
  exact ⟨w, hwp, hwm, hfix, ht⟩

/-- A strictly positive homogeneous update satisfying the ratio comparison has a unique
normalized positive eigenvector. Every normalized orbit converges to this vector. -/
theorem normalized_limit (F : Coordinates → Coordinates) (η : ℝ)
    (hcont : Continuous F)
    (hF : ∀ u, Positive u → Positive (F u))
    (hH : ∀ (t : ℝ), 0 < t → ∀ u, Positive u → F (t • u) = t • F u)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hcmp : HasComparison F η)
    (hinterior : ∀ i : Fin 3, ∃ δ > 0, ∀ u : Coordinates, Positive u → δ ≤ normalize (F u) i) :
    ∃ w : Coordinates, Positive w ∧ coordinateSum w = 1 ∧ normalize (F w) = w ∧
      (∀ z : Coordinates, Positive z → coordinateSum z = 1 → normalize (F z) = z → z = w) ∧
      ∀ u : Coordinates, Positive u → Tendsto (fun n : ℕ => normalize (F^[n] u)) atTop (𝓝 w) := by
  let run := one_limit F η hcont hF hH hη hη₁ hcmp hinterior
  obtain ⟨w, hwp, hwm, hwf, _⟩ := run (fun _ => 1) (fun _ => zero_lt_one)
  have uniq : ∀ z : Coordinates, Positive z → coordinateSum z = 1 → normalize (F z) = z → z = w :=
    fun z hzp hzm hzf => unique_normalized F η hF hη hcmp hzp hwp hzm hwm hzf hwf
  refine ⟨w, hwp, hwm, hwf, uniq, fun u hu => ?_⟩
  obtain ⟨z, hzp, hzm, hzf, hzlim⟩ := run u hu
  rw [uniq z hzp hzm hzf] at hzlim
  exact hzlim

end

def TriangleSides.per (t : TriangleSides) : ℝ := t.a + t.b + t.c

lemma per_pos (t : TriangleSides) : 0 < t.per := by
  dsimp [TriangleSides.per]
  linarith [t.ha,t.hb,t.hc]

lemma per_rot (t : TriangleSides) : t.rotate.per = t.per := by
  dsimp [TriangleSides.per,TriangleSides.rotate]
  ring

lemma cos_range (t : TriangleSides) : -1 < t.cosAtA ∧ t.cosAtA < 1 := by
  have hd : 0 < 2*t.b*t.c := mul_pos (mul_pos (by norm_num) t.hb) t.hc
  constructor
  · apply (lt_div_iff₀ hd).2
    nlinarith [mul_pos (sub_pos.mpr t.hab) (show 0 < t.b + t.c + t.a by linarith [t.ha,t.hb,t.hc])]
  · apply (div_lt_iff₀ hd).2
    nlinarith [mul_pos (sub_pos.mpr t.hbc) (sub_pos.mpr t.hca)]

lemma kernel_nonneg (h p q : ℝ) : 0 ≤ cosineNorm h p q := Real.sqrt_nonneg _

lemma kernel_sq {h p q : ℝ} (hh : -1 ≤ h) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (cosineNorm h p q)^2 = p^2 + q^2 + 2*h*p*q := by
  apply Real.sq_sqrt
  nlinarith [sq_nonneg (p-q), mul_nonneg (by linarith : 0 ≤ h+1) (mul_nonneg hp hq)]

private lemma le_from_sq {a b : ℝ} (hb : 0 ≤ b) (hh : a^2 ≤ b^2) : a ≤ b := by
  calc a ≤ |a| := le_abs_self a
       _ = Real.sqrt (a^2) := (Real.sqrt_sq_eq_abs a).symm
       _ ≤ Real.sqrt (b^2) := Real.sqrt_le_sqrt hh
       _ = b := Real.sqrt_sq hb

lemma kernel_bounds {h p q : ℝ} (hl : -1 ≤ h) (hu : h ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p + h*q ≤ cosineNorm h p q ∧ q + h*p ≤ cosineNorm h p q ∧ cosineNorm h p q ≤ p+q := by
  have hs : 0 ≤ 1-h^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-h) (by linarith : 0 ≤ 1+h)]
  have hk := kernel_sq hl hp hq
  refine ⟨le_from_sq (kernel_nonneg _ _ _) ?_,le_from_sq (kernel_nonneg _ _ _) ?_,
    le_from_sq (add_nonneg hp hq) ?_⟩
  · nlinarith [mul_nonneg hs (sq_nonneg q)]
  · nlinarith [mul_nonneg hs (sq_nonneg p)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1-h) (mul_nonneg hp hq)]

lemma kernel_shift {h p q t : ℝ} (hl : -1 ≤ h) (hu : h ≤ 1) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (ht : 0 ≤ t) :
    h*t ≤ cosineNorm h (p+t) q - cosineNorm h p q ∧ cosineNorm h (p+t) q - cosineNorm h p q ≤ t := by
  obtain ⟨h1,h2,h3⟩ := kernel_bounds hl hu hp hq
  have deriv : h * cosineNorm h p q ≤ p+h*q := by
    by_cases h0 : 0 ≤ h
    · nlinarith [mul_le_mul_of_nonneg_left h3 h0, mul_nonneg (by linarith : 0 ≤ 1-h) hp]
    · have hs : 0 ≤ 1-h^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-h) (by linarith : 0 ≤ 1+h)]
      nlinarith [mul_le_mul_of_nonpos_left h2 (le_of_not_ge h0), mul_nonneg hs hp]
  have hs : 0 ≤ 1-h^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-h) (by linarith : 0 ≤ 1+h)]
  have hk := kernel_sq hl hp hq
  have htq := kernel_sq hl (add_nonneg hp ht) hq
  constructor
  · have hh : cosineNorm h p q + h*t ≤ cosineNorm h (p+t) q := by
      apply le_from_sq (kernel_nonneg ..)
      nlinarith [mul_nonneg ht (sub_nonneg.mpr deriv), mul_nonneg hs (sq_nonneg t)]
    linarith
  · have hh : cosineNorm h (p+t) q ≤ cosineNorm h p q + t := by
      apply le_from_sq (add_nonneg (kernel_nonneg ..) ht)
      nlinarith [mul_nonneg ht (sub_nonneg.mpr h1)]
    linarith

lemma kernel_symm (h p q : ℝ) : cosineNorm h p q = cosineNorm h q p := by
  unfold cosineNorm
  congr 1
  ring

lemma kernel_scale (h p q t : ℝ) (ht : 0 ≤ t) :
    cosineNorm h (t*p) (t*q) = t * cosineNorm h p q := by
  unfold cosineNorm
  rw [show (t*p)^2 + (t*q)^2 + 2*h*(t*p)*(t*q) = t^2*(p^2+q^2+2*h*p*q) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

lemma kernel_diff {h p q P Q : ℝ} (hl : -1 ≤ h) (hu : h ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hP : p ≤ P) (hQ : q ≤ Q) :
    h*((P-p)+(Q-q)) ≤ cosineNorm h P Q - cosineNorm h p q := by
  have e := (kernel_shift hl hu hp hq (sub_nonneg.mpr hP)).1
  have f := (kernel_shift hl hu hq (hp.trans hP) (sub_nonneg.mpr hQ)).1
  rw [show p+(P-p)=P by ring] at e
  rw [show q+(Q-q)=Q by ring,kernel_symm h Q P,kernel_symm h q P] at f
  linarith

lemma projection_id (t : TriangleSides) : t.c*t.rotate.cosAtA+t.b*t.rotate.rotate.cosAtA=t.a := by
  dsimp [TriangleSides.cosAtA,TriangleSides.rotate]
  field_simp [t.ha.ne',t.hb.ne',t.hc.ne']
  ring

def rowMin (t : TriangleSides) : ℝ :=
  min (2*t.a) (min (t.a*(1+t.rotate.cosAtA)) (t.a*(1+t.rotate.rotate.cosAtA)))

lemma rowMin_pos (t : TriangleSides) : 0 < rowMin t := by
  have b := (cos_range t.rotate).1
  have c := (cos_range t.rotate.rotate).1
  exact lt_min (mul_pos (by norm_num) t.ha) (lt_min (mul_pos t.ha (by linarith))
    (mul_pos t.ha (by linarith)))

lemma row_inc (t : TriangleSides) {u v w U V W : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hU : u ≤ U) (hV : v ≤ V) (hW : w ≤ W) :
    rowMin t*((U+V+W)-(u+v+w)) ≤ subtrianglePerimeterWeight t U V W - subtrianglePerimeterWeight t u v w := by
  obtain ⟨bl, bu⟩ := cos_range t.rotate
  obtain ⟨cl, cu⟩ := cos_range t.rotate.rotate
  have eb := kernel_diff bl.le bu.le (mul_nonneg t.hc.le hu) (mul_nonneg t.ha.le hw)
    (mul_le_mul_of_nonneg_left hU t.hc.le) (mul_le_mul_of_nonneg_left hW t.ha.le)
  have ec := kernel_diff cl.le cu.le (mul_nonneg t.hb.le hu) (mul_nonneg t.ha.le hv)
    (mul_le_mul_of_nonneg_left hU t.hb.le) (mul_le_mul_of_nonneg_left hV t.ha.le)
  have ma : rowMin t ≤ 2*t.a := min_le_left .. 
  have mb : rowMin t ≤ t.a*(1+t.rotate.cosAtA) := (min_le_right ..).trans (min_le_left ..)
  have mc : rowMin t ≤ t.a*(1+t.rotate.rotate.cosAtA) := (min_le_right ..).trans (min_le_right ..)
  calc rowMin t*((U+V+W)-(u+v+w)) =
        rowMin t*(U-u) + rowMin t*(V-v) + rowMin t*(W-w) := by ring
    _ ≤ 2*t.a*(U-u) + t.a*(1+t.rotate.rotate.cosAtA)*(V-v) + t.a*(1+t.rotate.cosAtA)*(W-w) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right ma (sub_nonneg.mpr hU))
        (mul_le_mul_of_nonneg_right mc (sub_nonneg.mpr hV)))
        (mul_le_mul_of_nonneg_right mb (sub_nonneg.mpr hW))
    _ = t.a*((U+V+W)-(u+v+w)) + t.rotate.cosAtA*((t.c*U-t.c*u)+(t.a*W-t.a*w)) +
        t.rotate.rotate.cosAtA*((t.b*U-t.b*u)+(t.a*V-t.a*v)) := by
      linear_combination -(U-u)*(projection_id t)
    _ ≤ subtrianglePerimeterWeight t U V W - subtrianglePerimeterWeight t u v w := by dsimp [subtrianglePerimeterWeight]; linarith

lemma row_bounds (t : TriangleSides) {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    t.a*(u+v+w) ≤ subtrianglePerimeterWeight t u v w ∧ subtrianglePerimeterWeight t u v w ≤ t.per*(u+v+w) := by
  obtain ⟨bl,bu⟩ := cos_range t.rotate
  obtain ⟨cl,cu⟩ := cos_range t.rotate.rotate
  have hb := (kernel_bounds bl.le bu.le (mul_nonneg t.hc.le hu) (mul_nonneg t.ha.le hw)).2.2
  have hc := (kernel_bounds cl.le cu.le (mul_nonneg t.hb.le hu) (mul_nonneg t.ha.le hv)).2.2
  dsimp [subtrianglePerimeterWeight,TriangleSides.per]
  constructor
  · linarith [kernel_nonneg t.rotate.cosAtA (t.c*u) (t.a*w),
      kernel_nonneg t.rotate.rotate.cosAtA (t.b*u) (t.a*v)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr t.hab.le) (add_nonneg hv hw)]

lemma row_scale (t : TriangleSides) (u v w d : ℝ) (hd : 0 ≤ d) :
    subtrianglePerimeterWeight t (d*u) (d*v) (d*w) = d*subtrianglePerimeterWeight t u v w := by
  dsimp only [subtrianglePerimeterWeight]
  rw [show t.c*(d*u)=d*(t.c*u) by ring,show t.b*(d*u)=d*(t.b*u) by ring,
      show t.a*(d*w)=d*(t.a*w) by ring,show t.a*(d*v)=d*(t.a*v) by ring,
      kernel_scale _ _ _ _ hd,kernel_scale _ _ _ _ hd]
  ring

lemma sum_rot (u : Coordinates) (i : Fin 3) :
    u (i+0) + u (i+1) + u (i+2) = coordinateSum u := by
  simp only [coordinateSum, Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change u 1 + u 2 + u 0 = u 0 + u 1 + u 2
    ring
  · change u 2 + u 0 + u 1 = u 0 + u 1 + u 2
    ring

lemma sidesAt_per (t : TriangleSides) (i : Fin 3) : (cyclicSides t i).per = t.per := by
  fin_cases i
  · rfl
  · exact per_rot t
  · exact (per_rot t.rotate).trans (per_rot t)

def mu (t : TriangleSides) : ℝ :=
  min t.per (min (rowMin t) (min (rowMin t.rotate) (rowMin t.rotate.rotate)))

lemma mu_pos (t : TriangleSides) : 0 < mu t :=
  lt_min (per_pos t) (lt_min (rowMin_pos t) (lt_min (rowMin_pos _) (rowMin_pos _)))

lemma mu_le_row (t : TriangleSides) (i : Fin 3) : mu t ≤ rowMin (cyclicSides t i) := by
  have h : mu t ≤ min (rowMin t) (min (rowMin t.rotate) (rowMin t.rotate.rotate)) := min_le_right ..
  fin_cases i
  · exact h.trans (min_le_left ..)
  · exact (h.trans (min_le_right ..)).trans (min_le_left ..)
  · exact (h.trans (min_le_right ..)).trans (min_le_right ..)

def eta (t : TriangleSides) : ℝ := mu t / t.per

lemma eta_pos (t : TriangleSides) : 0 < eta t := div_pos (mu_pos t) (per_pos t)
lemma eta_le_one (t : TriangleSides) : eta t ≤ 1 := (div_le_one (per_pos t)).2 (min_le_left ..)

lemma concrete_mass_pos {u : Coordinates} (hu : Positive u) : 0 < coordinateSum u := by
  rw [coordinateSum,Fin.sum_univ_three]
  linarith [hu 0, hu 1, hu 2]

lemma raw_bounds (t : TriangleSides) {x u : Coordinates} (hx : Positive x) (hu : Positive u) (i : Fin 3) :
    x i * (cyclicSides t i).a * coordinateSum u ≤ barycentricStep t x u i ∧
    barycentricStep t x u i ≤ x i * t.per * coordinateSum u := by
  have h := row_bounds (cyclicSides t i) (hu (i+0)).le (hu (i+1)).le (hu (i+2)).le
  rw [sum_rot,sidesAt_per] at h
  exact ⟨by simpa [barycentricStep,mul_assoc] using mul_le_mul_of_nonneg_left h.1 (hx i).le,
    by simpa [barycentricStep,mul_assoc] using mul_le_mul_of_nonneg_left h.2 (hx i).le⟩

lemma raw_positive (t : TriangleSides) {x u : Coordinates} (hx : Positive x) (hu : Positive u) :
    Positive (barycentricStep t x u) := fun i =>
  (mul_pos (mul_pos (hx i) (cyclicSides t i).ha) (concrete_mass_pos hu)).trans_le (raw_bounds t hx hu i).1

lemma raw_continuous (t : TriangleSides) (x : Coordinates) : Continuous (barycentricStep t x) := by
  unfold barycentricStep subtrianglePerimeterWeight cosineNorm
  fun_prop

lemma raw_scale (t : TriangleSides) (x : Coordinates) (d : ℝ) (hd : 0 < d) (u : Coordinates) :
    barycentricStep t x (d • u) = d • barycentricStep t x u := by
  funext i
  simp only [barycentricStep,Pi.smul_apply,smul_eq_mul,row_scale _ _ _ _ _ hd.le]
  ring

lemma raw_inc (t : TriangleSides) {x u v : Coordinates} (hx : Positive x) (hu : Positive u)
    (h : ∀ i, u i ≤ v i) (i : Fin 3) :
    x i * mu t * (coordinateSum v - coordinateSum u) ≤ barycentricStep t x v i - barycentricStep t x u i := by
  have hM : coordinateSum u ≤ coordinateSum v := Finset.sum_le_sum (fun i _ => h i)
  have hrow := row_inc (cyclicSides t i) (hu (i+0)).le (hu (i+1)).le (hu (i+2)).le
    (h (i+0)) (h (i+1)) (h (i+2))
  rw [sum_rot,sum_rot] at hrow
  have hh := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (mu_le_row t i)
    (sub_nonneg.mpr hM)).trans hrow) (hx i).le
  simpa only [barycentricStep,mul_sub,mul_assoc] using hh

lemma concrete_mass_smul (c : ℝ) (u : Coordinates) : coordinateSum (c • u) = c * coordinateSum u := by
  simp only [coordinateSum, Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

lemma concrete_mass_le {u v : Coordinates} (h : ∀ i, u i ≤ v i) : coordinateSum u ≤ coordinateSum v :=
  Finset.sum_le_sum (fun i _ => h i)

lemma raw_interior (t : TriangleSides) {x : Coordinates} (hx : Positive x) (i : Fin 3) :
    ∃ δ > 0, ∀ u : Coordinates, Positive u → δ ≤ normalize (barycentricStep t x u) i := by
  refine ⟨(x i*(cyclicSides t i).a) / (t.per*coordinateSum x), div_pos
    (mul_pos (hx i) (cyclicSides t i).ha) (mul_pos (per_pos t) (concrete_mass_pos hx)), ?_⟩
  intro u hu
  have hp := raw_positive t hx hu
  have hsum : coordinateSum (barycentricStep t x u) ≤ coordinateSum x*(t.per*coordinateSum u) := by
    calc coordinateSum (barycentricStep t x u) ≤ ∑ j, x j*(t.per*coordinateSum u) :=
      Finset.sum_le_sum (fun j _ => by simpa [mul_assoc] using (raw_bounds t hx hu j).2)
      _ = coordinateSum x*(t.per*coordinateSum u) := by simp only [coordinateSum,Finset.sum_mul]
  apply (div_le_div_iff₀ (mul_pos (per_pos t) (concrete_mass_pos hx)) (concrete_mass_pos hp)).2
  calc x i * (cyclicSides t i).a * coordinateSum (barycentricStep t x u)
      ≤ x i*(cyclicSides t i).a*(coordinateSum x*(t.per*coordinateSum u)) :=
        mul_le_mul_of_nonneg_left hsum (mul_pos (hx i) (cyclicSides t i).ha).le
    _ = (x i*(cyclicSides t i).a*coordinateSum u)*(t.per*coordinateSum x) := by ring
    _ ≤ barycentricStep t x u i*(t.per*coordinateSum x) := mul_le_mul_of_nonneg_right
      (raw_bounds t hx hu i).1 (mul_pos (per_pos t) (concrete_mass_pos hx)).le

lemma raw_ratio (t : TriangleSides) {x : Coordinates} (hx : Positive x) (u v : Coordinates)
    (hu : Positive u) (hv : Positive v) (m M : ℝ) (hm : 0 < m)
    (hh : ∀ i, m*v i ≤ u i ∧ u i ≤ M*v i) (i : Fin 3) :
    (m+eta t*(coordinateSum u/coordinateSum v-m))*barycentricStep t x v i ≤ barycentricStep t x u i ∧
    barycentricStep t x u i ≤ (M-eta t*(M-coordinateSum u/coordinateSum v))*barycentricStep t x v i := by
  have hM : 0 < M := pos_of_mul_pos_left ((hu 0).trans_le (hh 0).2) (hv 0).le
  have hsmall : ∀ i, (m • v) i ≤ u i := fun i => (hh i).1
  have hlarge : ∀ i, u i ≤ (M • v) i := fun i => (hh i).2
  have lo := raw_inc t (u := m • v) (v := u) hx (fun j => mul_pos hm (hv j)) hsmall i
  have hi := raw_inc t hx hu hlarge i
  rw [concrete_mass_smul,raw_scale _ _ _ hm] at lo
  rw [concrete_mass_smul,raw_scale _ _ _ hM] at hi
  simp only [Pi.smul_apply,smul_eq_mul] at lo hi
  have hm' := concrete_mass_le hsmall
  have hM' := concrete_mass_le hlarge
  rw [concrete_mass_smul] at hm' hM'
  have mleft : m ≤ coordinateSum u / coordinateSum v := (le_div_iff₀ (concrete_mass_pos hv)).2 hm'
  have Mright : coordinateSum u / coordinateSum v ≤ M := (div_le_iff₀ (concrete_mass_pos hv)).2 hM'
  have hscalar : eta t * barycentricStep t x v i ≤ x i*mu t*coordinateSum v := by
    calc _ ≤ eta t * (x i*t.per*coordinateSum v) :=
          mul_le_mul_of_nonneg_left (raw_bounds t hx hv i).2 (eta_pos _).le
      _ = _ := by
        dsimp [eta]
        field_simp [(per_pos t).ne']
  have s1 := mul_le_mul_of_nonneg_right hscalar (sub_nonneg.mpr mleft)
  have s2 := mul_le_mul_of_nonneg_right hscalar (sub_nonneg.mpr Mright)
  have cancel : coordinateSum v * (coordinateSum u/coordinateSum v) = coordinateSum u := by
    field_simp [(concrete_mass_pos hv).ne']
  have hcancel : (x i*mu t*coordinateSum v)*(coordinateSum u/coordinateSum v)=x i*mu t*coordinateSum u := by
    rw [mul_assoc, cancel]
  constructor <;> nlinarith only [lo,hi,s1,s2,hcancel]

/-- The actual distances from a point with normalised barycentrics u to the vertex
opposite the first side. This equals the law-of-cosines radical in the two
barycentric coordinates at the other vertices. -/
def vertexDistance (t : TriangleSides) (v w : ℝ) : ℝ :=
  cosineNorm t.cosAtA (t.c*v) (t.b*w)

/-- Subtriangle inradius divided by twice the area of the original triangle.
The denominator is the sum of the three sidelengths of that subtriangle. -/
def scaledInradius (t : TriangleSides) (u : Coordinates) (i : Fin 3) : ℝ :=
  u i / subtrianglePerimeterWeight (cyclicSides t i) (u (i+0)) (u (i+1)) (u (i+2))

lemma row_geometry (t : TriangleSides) (u v w : ℝ) :
    subtrianglePerimeterWeight t u v w = t.a*(u+v+w) + vertexDistance t.rotate w u +
      vertexDistance t.rotate.rotate u v := by
  dsimp [subtrianglePerimeterWeight,vertexDistance,TriangleSides.rotate]
  rw [kernel_symm _ (t.c*u) (t.a*w)]

lemma raw_geometry (t : TriangleSides) {x w : Coordinates} (hx : Positive x) (hw : Positive w)
    (hf : normalize (barycentricStep t x w) = w) :
    ∃ r > 0, ∀ i, scaledInradius t w i = r*x i := by
  have hmass := concrete_mass_pos (raw_positive t hx hw)
  refine ⟨(coordinateSum (barycentricStep t x w))⁻¹,inv_pos.mpr hmass,?_⟩
  intro i
  let R := subtrianglePerimeterWeight (cyclicSides t i) (w (i+0)) (w (i+1)) (w (i+2))
  have hpos : 0 < R := by
    apply lt_of_lt_of_le ?_ (row_bounds _ (hw _).le (hw _).le (hw _).le).1
    exact mul_pos (cyclicSides t i).ha (by linarith [hw (i+0), hw (i+1),hw (i+2)])
  have h : x i*R/coordinateSum (barycentricStep t x w) = w i :=
    congrFun hf i
  change w i / R = (coordinateSum (barycentricStep t x w))⁻¹*x i
  rw [← h]
  field_simp [hpos.ne',hmass.ne']

lemma fixed_of_geometry (t : TriangleSides) {x w : Coordinates} (hw : Positive w)
    (hwM : coordinateSum w = 1) {r : ℝ} (hr : 0 < r)
    (he : ∀ i, scaledInradius t w i = r*x i) : normalize (barycentricStep t x w) = w := by
  have heq (i : Fin 3) : barycentricStep t x w i = r⁻¹*w i := by
    let R := subtrianglePerimeterWeight (cyclicSides t i) (w (i+0)) (w (i+1)) (w (i+2))
    have hpos : 0 < R := by
      apply lt_of_lt_of_le ?_ (row_bounds _ (hw _).le (hw _).le (hw _).le).1
      exact mul_pos (cyclicSides t i).ha (by linarith [hw (i+0),hw (i+1),hw (i+2)])
    have hi : w i / R = r*x i := he i
    have hh := (div_eq_iff hpos.ne').mp hi
    change x i * R = r⁻¹ * w i
    rw [hh]
    field_simp [hr.ne']
  have hm : coordinateSum (barycentricStep t x w) = r⁻¹ := by
    calc _ = ∑ i, r⁻¹*w i := Finset.sum_congr rfl (fun i _ => heq i)
      _ = r⁻¹*coordinateSum w := by simp only [coordinateSum,Finset.mul_sum]
      _ = r⁻¹ := by rw [hwM,mul_one]
  funext i
  change barycentricStep t x w i / coordinateSum (barycentricStep t x w) = w i
  rw [heq, hm]
  field_simp [hr.ne']

lemma affine_rotate (A B C : PlanePoint) (u v w : ℝ) :
    affinePoint B C A v w u = affinePoint A B C u v w := by
  apply Prod.ext <;> dsimp [affinePoint] <;> ring

lemma area_rotate (A B C : PlanePoint) :
    orientedDoubleArea B C A = orientedDoubleArea A B C := by
  dsimp [orientedDoubleArea]; ring

lemma planeDistance_symm (A B : PlanePoint) : planeDistance A B = planeDistance B A := by
  dsimp [planeDistance,distanceSquared]
  congr 1
  ring

lemma planeDistance_sq (A B : PlanePoint) : (planeDistance A B)^2 = distanceSquared A B :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma affine_square (A B C : PlanePoint) {u v w : ℝ} (hu : u+v+w=1) :
    distanceSquared (affinePoint A B C u v w) A =
      v^2 * distanceSquared A B + w^2 * distanceSquared C A +
      v*w*(distanceSquared A B + distanceSquared C A - distanceSquared B C) := by
  rw [show u = 1-v-w by linarith]
  dsimp [distanceSquared,affinePoint]
  ring

lemma distance_radical (t : TriangleSides) (A B C : PlanePoint) {u v w : ℝ} (h : u+v+w=1)
    (ha : planeDistance B C = t.a) (hb : planeDistance C A = t.b)
    (hc : planeDistance A B = t.c) :
    planeDistance (affinePoint A B C u v w) A = vertexDistance t v w := by
  have a : distanceSquared B C = t.a^2 := by rw [← planeDistance_sq,ha]
  have b : distanceSquared C A = t.b^2 := by rw [← planeDistance_sq,hb]
  have c : distanceSquared A B = t.c^2 := by rw [← planeDistance_sq,hc]
  unfold planeDistance vertexDistance cosineNorm
  rw [affine_square A B C h,a,b,c]
  congr 1
  dsimp [TriangleSides.cosAtA]
  field_simp [t.hb.ne',t.hc.ne']
  ring

lemma affine_area (A B C : PlanePoint) {u v w : ℝ} (h : u+v+w=1) :
    orientedDoubleArea (affinePoint A B C u v w) B C = u * orientedDoubleArea A B C := by
  rw [show u = 1-v-w by linarith]
  dsimp [orientedDoubleArea,affinePoint]
  ring

lemma row_radius (t : TriangleSides) (A B C : PlanePoint) {u v w : ℝ} (h : u+v+w=1) (hu : 0 ≤ u)
    (ha : planeDistance B C=t.a) (hb : planeDistance C A=t.b)
    (hc : planeDistance A B=t.c) :
    triangleInradius (affinePoint A B C u v w) B C =
      |orientedDoubleArea A B C| * (u / subtrianglePerimeterWeight t u v w) := by
  have hB := distance_radical t.rotate B C A (u:=v) (v:=w) (w:=u) (by linarith) hb hc ha
  have hC := distance_radical t.rotate.rotate C A B (u:=w) (v:=u) (w:=v) (by linarith) hc ha hb
  rw [affine_rotate A B C u v w] at hB
  rw [affine_rotate B C A v w u,affine_rotate A B C u v w] at hC
  rw [triangleInradius,affine_area A B C h,abs_mul,abs_of_nonneg hu,ha,hB,
      planeDistance_symm C (affinePoint A B C u v w),hC,row_geometry,h,mul_one]
  rw [show vertexDistance t.rotate w u + t.a + vertexDistance t.rotate.rotate u v =
      t.a + vertexDistance t.rotate w u + vertexDistance t.rotate.rotate u v by ring]
  ring

theorem actual_eq_scaled (t : TriangleSides) (Z : Fin 3 → PlanePoint) (hz : HasSides t Z)
    {u : Coordinates} (hu : Positive u) (hm : coordinateSum u = 1) (i : Fin 3) :
    subtriangleInradius Z u i = |orientedDoubleArea (Z 0) (Z 1) (Z 2)| * scaledInradius t u i := by
  have h : u 0 + u 1 + u 2 = 1 := by simpa [coordinateSum,Fin.sum_univ_three] using hm
  have a : planeDistance (Z 1) (Z 2) = t.a := hz 0
  have b : planeDistance (Z 2) (Z 0) = t.b := hz 1
  have c : planeDistance (Z 0) (Z 1) = t.c := hz 2
  fin_cases i
  · exact row_radius t (Z 0) (Z 1) (Z 2) h (hu 0).le a b c
  · have e := row_radius t.rotate (Z 1) (Z 2) (Z 0)
        (u:=u 1) (v:=u 2) (w:=u 0) (by linarith) (hu 1).le b c a
    rw [affine_rotate (Z 0) (Z 1) (Z 2),area_rotate (Z 0) (Z 1) (Z 2)] at e
    exact e
  · have e := row_radius t.rotate.rotate (Z 2) (Z 0) (Z 1)
        (u:=u 2) (v:=u 0) (w:=u 1) (by linarith) (hu 2).le c a b
    rw [affine_rotate (Z 1) (Z 2) (Z 0),affine_rotate (Z 0) (Z 1) (Z 2),
      area_rotate (Z 1) (Z 2) (Z 0), area_rotate (Z 0) (Z 1) (Z 2)] at e
    exact e

lemma outer_area_pos (t : TriangleSides) (Z : Fin 3 → PlanePoint) (hz : HasSides t Z) :
    0 < |orientedDoubleArea (Z 0) (Z 1) (Z 2)| := by
  have hA : planeDistance (Z 1) (Z 2) = t.a := hz 0
  have hB : planeDistance (Z 2) (Z 0) = t.b := hz 1
  have hC : planeDistance (Z 0) (Z 1) = t.c := hz 2
  have a : distanceSquared (Z 1) (Z 2) = t.a^2 := by rw [← planeDistance_sq,hA]
  have b : distanceSquared (Z 2) (Z 0) = t.b^2 := by rw [← planeDistance_sq,hB]
  have c : distanceSquared (Z 0) (Z 1) = t.c^2 := by rw [← planeDistance_sq,hC]
  have hp : 0 < (t.a+t.b+t.c)*(t.b+t.c-t.a)*(t.c+t.a-t.b)*(t.a+t.b-t.c) :=
    mul_pos (mul_pos (mul_pos (per_pos t) (sub_pos.mpr t.hab)) (sub_pos.mpr t.hbc))
      (sub_pos.mpr t.hca)
  have eq : (t.a+t.b+t.c)*(t.b+t.c-t.a)*(t.c+t.a-t.b)*(t.a+t.b-t.c) =
      4*(orientedDoubleArea (Z 0) (Z 1) (Z 2))^2 := by
    calc _ = 2*(t.a^2*t.b^2+t.b^2*t.c^2+t.c^2*t.a^2) -
          ((t.a^2)^2+(t.b^2)^2+(t.c^2)^2) := by ring
      _ = _ := by rw [←a,←b,←c]; dsimp [distanceSquared,orientedDoubleArea]; ring
  apply abs_pos.mpr
  intro h
  rw [eq,h] at hp
  norm_num at hp

end OMA.S_mo_311013

open OMA.S_mo_311013

theorem OMA.solution : type_of% @OMA.S_mo_311013.main := by
  intro t x hx
  have hcmp : HasComparison (barycentricStep t x) (eta t) := by
    intro u v m M hu hv hm hh i
    exact raw_ratio t hx u v hu hv m M hm hh i
  obtain ⟨w,hw,hM,hf,hunique,hlim⟩ := normalized_limit (barycentricStep t x) (eta t)
    (raw_continuous t x) (fun u hu => raw_positive t hx hu)
    (fun d hd u _ => raw_scale t x d hd u) (eta_pos t) (eta_le_one t) hcmp
    (raw_interior t hx)
  refine ⟨w,hw,hM,hlim,?_⟩
  intro Z hz
  let D := |orientedDoubleArea (Z 0) (Z 1) (Z 2)|
  have hD : 0 < D := outer_area_pos t Z hz
  constructor
  · obtain ⟨r,hr,hR⟩ := raw_geometry t hx hw hf
    refine ⟨D*r, mul_pos hD hr, ?_⟩
    intro i
    rw [actual_eq_scaled t Z hz hw hM i,hR]
    change D*(r*x i)=(D*r)*x i
    ring
  · rintro z hzpos hzm ⟨r,hr,hrz⟩
    apply hunique z hzpos hzm
    apply fixed_of_geometry t hzpos hzm (div_pos hr hD)
    intro i
    have e := hrz i
    rw [actual_eq_scaled t Z hz hzpos hzm i] at e
    change D*scaledInradius t z i=r*x i at e
    apply (mul_left_cancel₀ hD.ne')
    calc D*scaledInradius t z i = r*x i := e
      _ = D*((r/D)*x i) := by field_simp [hD.ne']
