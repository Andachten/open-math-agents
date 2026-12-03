import OMAStatements.S_mo_309570
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Sublists
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Sqrt
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The realization search and the exponential estimate for MathOverflow 309570. -/

section

namespace Mo309570.RotationSystem

variable {n : ℕ} (M : RotationSystem n)

theorem rotation_start (d : M.graph.Dart) : (M.rotation d).fst = d.fst :=
  (M.sameVertex _ _).mp ((Equiv.Perm.sameCycle_apply_left).mpr (Equiv.Perm.SameCycle.refl _ _))

theorem nextFaceDart_start (d : M.graph.Dart) : (M.nextFaceDart d).fst = d.snd :=
  M.rotation_start d.symm

theorem nextFaceDart_ne (d : M.graph.Dart) : M.nextFaceDart d ≠ d := by
  intro h
  apply d.adj.ne
  exact (congrArg (fun x : M.graph.Dart => x.fst) h).symm.trans (M.nextFaceDart_start d)


end Mo309570.RotationSystem

end

section

open scoped BigOperators

namespace Mo309570.RotationSystem

variable {n : ℕ} (M : RotationSystem n)

theorem three_le_neighbor_card (h : M.ThreeConnected) (v : Fin n) :
    3 ≤ Nat.card (M.graph.neighborSet v) := by
  classical
  let removed := M.graph.neighborFinset v
  by_contra! hdegree
  have hremoved : removed.card ≤ 2 := by
    rw [Nat.card_eq_fintype_card, M.graph.card_neighborSet_eq_degree] at hdegree
    have hcard : removed.card = M.graph.degree v := M.graph.card_neighborFinset_eq_degree v
    omega
  let remaining : Set (Fin n) := (↑removed : Set (Fin n))ᶜ
  let _ : Fintype remaining := Fintype.ofFinite remaining
  have hc : Fintype.card remaining = n - removed.card := by
    have hr : remaining = (↑(removedᶜ) : Set (Fin n)) := (Finset.coe_compl removed).symm
    calc
      _ = Fintype.card (↑(removedᶜ) : Type) := Fintype.card_congr (Equiv.setCongr hr)
      _ = removedᶜ.card := Fintype.card_coe removedᶜ
      _ = _ := by rw [Finset.card_compl, Fintype.card_fin]
  have hn := h.1
  let _ : Nontrivial remaining := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hv : v ∈ remaining := by
    change v ∉ removed
    exact fun hm => M.graph.notMem_neighborSet_self ((M.graph.mem_neighborFinset v v).mp hm)
  have hi : (M.graph.induce remaining).IsIsolated ⟨v, hv⟩ := by
    intro w hw
    exact w.property ((M.graph.mem_neighborFinset v w).mpr (SimpleGraph.induce_adj.mp hw))
  exact (h.2 removed hremoved).preconnected.not_isIsolated _ hi

theorem rotation_ne_of_threeConnected (h : M.ThreeConnected) (d : M.graph.Dart) :
    M.rotation d ≠ d := by
  classical
  intro hf
  let dOf := M.graph.dartOfNeighborSet d.fst
  have hc (v : M.graph.neighborSet d.fst) : d = dOf v :=
    ((M.sameVertex d (dOf v)).mpr rfl).eq_of_left hf
  have hs : Subsingleton (M.graph.neighborSet d.fst) :=
    ⟨fun v w => M.graph.dartOfNeighborSet_injective _
      ((hc v).symm.trans (hc w))⟩
  have hu := Fintype.card_le_one_iff_subsingleton.mpr hs
  have hd := M.three_le_neighbor_card h d.fst
  rw [Nat.card_eq_fintype_card] at hd
  omega

theorem nextFaceDart_twice_ne (h : M.ThreeConnected) (d : M.graph.Dart) :
    M.nextFaceDart (M.nextFaceDart d) ≠ d := by
  intro ht
  have hs := M.nextFaceDart_start (M.nextFaceDart d)
  rw [ht] at hs
  have he : M.nextFaceDart d = d.symm := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext (M.nextFaceDart_start d) hs.symm
  exact M.rotation_ne_of_threeConnected h d.symm he

/-- Each facial cycle has length at least three in a simple three-connected map. -/
theorem three_le_faceLength (h : M.ThreeConnected) (f : M.Face) :
    3 ≤ M.faceLength f := by
  classical
  obtain ⟨d, hd⟩ := Quotient.exists_rep f
  let F := M.nextFaceDart
  have hc (e : M.graph.Dart) :
      (Quotient.mk (Equiv.Perm.SameCycle.setoid F) (F e) : M.Face) = Quotient.mk _ e :=
    Quotient.sound ((Equiv.Perm.sameCycle_apply_left).mpr (Equiv.Perm.SameCycle.refl _ _))
  let a : {x // Quotient.mk _ x = f} := ⟨d, hd⟩
  let b : {x // Quotient.mk _ x = f} := ⟨F d, (hc d).trans hd⟩
  let c : {x // Quotient.mk _ x = f} := ⟨F (F d), (hc (F d)).trans ((hc d).trans hd)⟩
  have hab : a ≠ b := fun he => M.nextFaceDart_ne d (congrArg Subtype.val he).symm
  have hac : a ≠ c := fun he => M.nextFaceDart_twice_ne h d (congrArg Subtype.val he).symm
  have hbc : b ≠ c := fun he => M.nextFaceDart_ne (F d) (congrArg Subtype.val he).symm
  let _ : Fintype {x : M.graph.Dart // Quotient.mk _ x = f} := Fintype.ofFinite _
  change 3 ≤ Nat.card {x : M.graph.Dart // Quotient.mk _ x = f}
  rw [Nat.card_eq_fintype_card]
  calc
    3 = ({a, b, c} : Finset {x // Quotient.mk _ x = f}).card := by
      simp [hab, hac, hbc]
    _ ≤ _ := Finset.card_le_univ _

/-- The facial cycles partition the darts. -/
theorem faceLength_sum :
    let _ : Fintype M.Face := M.faceFintype
    (∑ f : M.Face, M.faceLength f) = Nat.card M.graph.Dart := by
  classical
  let _ : Fintype M.Face := M.faceFintype
  change (∑ f : M.Face, Nat.card {d : M.graph.Dart // Quotient.mk _ d = f}) = _
  rw [← Nat.card_sigma]
  apply Nat.card_congr
  exact {
    toFun := fun x => x.2.1
    invFun := fun d => ⟨Quotient.mk _ d, d, rfl⟩
    left_inv := by
      rintro ⟨f, d, hd⟩
      subst f
      rfl
    right_inv := fun _ => rfl
  }

theorem dart_card_eq_two_edges :
    Nat.card M.graph.Dart = 2 * Nat.card M.graph.edgeSet := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, M.graph.dart_card_eq_twice_card_edges]
  simp [SimpleGraph.edgeFinset]

/-- Euler's relation and the length bound give the usual planar edge bound. -/
theorem sphere_edge_bound (h : M.Sphere) : Nat.card M.graph.edgeSet ≤ 3 * n - 6 := by
  classical
  let _ : Fintype M.Face := M.faceFintype
  have heuler := h.2
  have hf := M.faceLength_sum
  have hd := M.dart_card_eq_two_edges
  have hm : 3 * Nat.card M.Face ≤ Nat.card M.graph.Dart := calc
    _ = ∑ _ : M.Face, 3 := by simp [Nat.card_eq_fintype_card, mul_comm]
    _ ≤ ∑ f : M.Face, M.faceLength f := Finset.sum_le_sum (fun f _ => M.three_le_faceLength h.1 f)
    _ = _ := hf
  omega

end Mo309570.RotationSystem

end

section

namespace Mo309570

/-- Positive integer multisets of total at most `L`. -/
abbrev DegreeMultisets (L : ℕ) :=
  {s : Multiset ℕ // s.sum ≤ L ∧ ∀ d ∈ s, 0 < d}

private def largeEntries {L : ℕ} (t : ℕ) (s : DegreeMultisets L) : List ℕ :=
  ((s : Multiset ℕ).filter fun d => t < d).sort (· ≤ ·)

private theorem mem_large {L t d : ℕ} {s : DegreeMultisets L}
    (h : d ∈ largeEntries t s) : d ∈ (s : Multiset ℕ) :=
  (Multiset.mem_filter.mp ((Multiset.mem_sort (· ≤ ·)).mp h)).1

private theorem large_length_le {L t : ℕ} (hL : L < (t + 1) ^ 2)
    (s : DegreeMultisets L) : (largeEntries t s).length ≤ t := by
  let big := (s : Multiset ℕ).filter fun d => t < d
  have hsum := Multiset.sum_filter_add_sum_filter_not (s := (s : Multiset ℕ)) (fun d => t < d)
  have hbudget : big.sum ≤ L := by
    change big.sum + _ = _ at hsum
    have hs := s.property.1
    omega
  have hl : big.card * (t + 1) ≤ big.sum := by
    rw [← Nat.nsmul_eq_mul]
    exact Multiset.card_nsmul_le_sum fun _ hd => Nat.succ_le_of_lt (Multiset.mem_filter.mp hd).2
  rw [largeEntries, Multiset.length_sort]
  change big.card ≤ t
  by_contra! ht
  have ht' : t + 1 ≤ big.card := Nat.succ_le_of_lt ht
  have hc := Nat.mul_le_mul_right (t + 1) ht'
  rw [pow_two] at hL
  exact (not_le_of_gt hL) (hc.trans (hl.trans hbudget))

private def smallDegrees {L : ℕ} (t : ℕ) (s : DegreeMultisets L)
    (i : Fin t) : Fin (L + 1) :=
  ⟨(s : Multiset ℕ).count (i.val + 1), by
    have hc := Multiset.count_le_card (i.val + 1) (s : Multiset ℕ)
    have hp : (s : Multiset ℕ).card ≤ (s : Multiset ℕ).sum := by
      simpa using (Multiset.card_nsmul_le_sum (a := (1 : ℕ)) (s := (s : Multiset ℕ))
        fun d hd => s.property.2 d hd)
    have hs := s.property.1
    omega⟩

private def paddedLargeDegrees {L : ℕ} (t : ℕ) (s : DegreeMultisets L)
    (i : Fin t) : Fin (L + 1) :=
  ⟨(largeEntries t s)[i.val]?.getD 0, by
    cases he : (largeEntries t s)[i.val]? with
    | none => simp
    | some d =>
      have hm := mem_large (List.mem_of_getElem? he)
      simpa [he] using Nat.lt_succ_of_le ((Multiset.le_sum_of_mem hm).trans s.property.1)⟩

private theorem list_eq_of_padded_eq (a b : List ℕ)
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ x ∈ b, 0 < x)
    (h : ∀ i : ℕ, a[i]?.getD 0 = b[i]?.getD 0) : a = b := by
  apply List.ext_getElem?
  intro i
  have hi := h i
  cases hx : a[i]? with
  | none =>
    cases hy : b[i]? with
    | none => rfl
    | some y =>
      have hp := hb y (List.mem_of_getElem? hy)
      simp only [hx, hy, Option.getD_none, Option.getD_some] at hi
      omega
  | some x =>
    cases hy : b[i]? with
    | none =>
      have hp := ha x (List.mem_of_getElem? hx)
      simp only [hx, hy, Option.getD_none, Option.getD_some] at hi
      omega
    | some y =>
      simp only [hx, hy, Option.getD_some] at hi
      simp [hi]

private def degreeCode (L t : ℕ) (s : DegreeMultisets L) :
    (Fin t → Fin (L + 1)) × (Fin t → Fin (L + 1)) :=
  (smallDegrees t s, paddedLargeDegrees t s)

private theorem degreeCode_injective {L t : ℕ} (hL : L < (t + 1) ^ 2) :
    Function.Injective (degreeCode L t) := by
  intro a b h
  have hlarge : largeEntries t a = largeEntries t b := by
    apply list_eq_of_padded_eq
    · exact fun d hd => a.property.2 d (mem_large hd)
    · exact fun d hd => b.property.2 d (mem_large hd)
    · intro i
      by_cases hi : i < t
      · exact congrArg (fun c => (c.2 ⟨i, hi⟩).val) h
      · have ha : (largeEntries t a)[i]? = none :=
          List.getElem?_eq_none_iff.mpr ((large_length_le hL a).trans (Nat.le_of_not_gt hi))
        have hb : (largeEntries t b)[i]? = none :=
          List.getElem?_eq_none_iff.mpr ((large_length_le hL b).trans (Nat.le_of_not_gt hi))
        rw [ha, hb]
  have hf : (a : Multiset ℕ).filter (fun d => t < d) =
      (b : Multiset ℕ).filter (fun d => t < d) := by
    simpa only [largeEntries, Multiset.sort_eq] using congrArg (fun l : List ℕ => (l : Multiset ℕ)) hlarge
  apply Subtype.ext
  apply Multiset.ext.mpr
  intro d
  by_cases hz : d = 0
  · subst d
    rw [Multiset.count_eq_zero_of_notMem (fun hm => Nat.lt_irrefl 0 (a.property.2 0 hm)),
      Multiset.count_eq_zero_of_notMem (fun hm => Nat.lt_irrefl 0 (b.property.2 0 hm))]
  by_cases hd : d ≤ t
  · let i : Fin t := ⟨d - 1, by omega⟩
    have hi : i.val + 1 = d := by dsimp [i]; omega
    have he := congrArg (fun c => (c.1 i).val) h
    change (a : Multiset ℕ).count (i.val + 1) = (b : Multiset ℕ).count (i.val + 1) at he
    simpa only [hi] using he
  · simpa only [Multiset.count_filter, if_pos (Nat.lt_of_not_ge hd)]
      using congrArg (Multiset.count d) hf

/-- Encode short multiplicities and padded long entries into two bounded vectors. -/
theorem degreeMultisets_card_le {L t : ℕ} (hL : L < (t + 1) ^ 2) :
    Nat.card (DegreeMultisets L) ≤ (L + 1) ^ (2 * t) := by
  calc
    _ ≤ Nat.card ((Fin t → Fin (L + 1)) × (Fin t → Fin (L + 1))) :=
      Nat.card_le_card_of_injective (degreeCode L t) (degreeCode_injective hL)
    _ = _ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun]
      simp [← Nat.pow_add, two_mul]

instance degreeMultisetsFinite (L : ℕ) : Finite (DegreeMultisets L) := by
  refine Finite.of_injective (degreeCode L L) (degreeCode_injective ?_)
  rw [pow_two]
  have h : 1 ≤ L + 1 := by omega
  have hc := Nat.mul_le_mul_right (L + 1) h
  simpa only [one_mul] using (Nat.lt_of_lt_of_le (Nat.lt_succ_self L)
    (show L + 1 ≤ (L + 1) * (L + 1) by simpa only [one_mul] using hc))

/-- Both degree multisets admit independent encodings under the same bound. -/
theorem degreePairs_card_le {L t : ℕ} (hL : L < (t + 1) ^ 2) :
    Nat.card (DegreeMultisets L × DegreeMultisets L) ≤ (L + 1) ^ (4 * t) := by
  rw [Nat.card_prod]
  calc
    _ ≤ (L + 1) ^ (2 * t) * (L + 1) ^ (2 * t) :=
      Nat.mul_le_mul (degreeMultisets_card_le hL) (degreeMultisets_card_le hL)
    _ = _ := by rw [← Nat.pow_add]; congr 1; omega

end Mo309570

end

section

open scoped BigOperators

namespace Mo309570.RotationSystem

variable {n : ℕ} (M : RotationSystem n)

theorem vertexDegrees_sum : M.vertexDegrees.sum = Nat.card M.graph.Dart := by
  classical
  change (∑ v : Fin n, M.graph.degree v) = _
  rw [Nat.card_eq_fintype_card, M.graph.dart_card_eq_sum_degrees]

theorem faceDegrees_sum : M.faceDegrees.sum = Nat.card M.graph.Dart :=
  M.faceLength_sum

theorem vertexDegrees_positive (h : M.ThreeConnected) {d : ℕ}
    (hd : d ∈ M.vertexDegrees) : 0 < d := by
  classical
  obtain ⟨v, _, he⟩ := Multiset.mem_map.mp hd
  rw [← he]
  have hc := M.three_le_neighbor_card h v
  rw [Nat.card_eq_fintype_card, M.graph.card_neighborSet_eq_degree] at hc
  omega

theorem faceDegrees_positive (h : M.ThreeConnected) {d : ℕ}
    (hd : d ∈ M.faceDegrees) : 0 < d := by
  obtain ⟨v, _, he⟩ := Multiset.mem_map.mp hd
  rw [← he]
  exact lt_of_lt_of_le (by decide) (M.three_le_faceLength h v)

theorem dart_card_le_six_times (h : M.Sphere) :
    Nat.card M.graph.Dart ≤ 6 * n := by
  have hE := M.sphere_edge_bound h
  rw [M.dart_card_eq_two_edges]
  omega

/-- In a sphere map both parts of the signature are positive and have the common degree bound. -/
noncomputable def boundedSignature (h : M.Sphere) : DegreeMultisets (6 * n) × DegreeMultisets (6 * n) :=
  (⟨M.vertexDegrees, by rw [M.vertexDegrees_sum]; exact M.dart_card_le_six_times h,
      fun _ hd => M.vertexDegrees_positive h.1 hd⟩,
   ⟨M.faceDegrees, by rw [M.faceDegrees_sum]; exact M.dart_card_le_six_times h,
      fun _ hd => M.faceDegrees_positive h.1 hd⟩)

end Mo309570.RotationSystem

end

section

open scoped BigOperators

namespace Mo309570

/-- Count elements lying in fibers of cardinality at most a prescribed bound. -/
theorem smallFiber_card_le {A B : Type*} [Fintype A] (f : A → B) (K : ℕ) :
    letI := Classical.decEq B
    (Finset.univ.filter fun a =>
      (Finset.univ.filter fun b => f b = f a).card ≤ K).card ≤
      (Finset.univ.image f).card * K := by
  classical
  let s : Finset A := Finset.univ.filter fun a =>
    (Finset.univ.filter fun b => f b = f a).card ≤ K
  let t : Finset B := Finset.univ.image f
  change s.card ≤ t.card * K
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := t)
    (fun a _ => Finset.mem_image_of_mem _ (Finset.mem_univ a))]
  calc
    _ ≤ ∑ y ∈ t, K := by
      apply Finset.sum_le_sum
      intro y _
      let fiber := s.filter fun a => f a = y
      change fiber.card ≤ K
      by_cases h : fiber.Nonempty
      · obtain ⟨a, ha⟩ := h
        have hh := Finset.mem_filter.mp ha
        have hcard := (Finset.mem_filter.mp hh.1).2
        have hsubset : fiber ⊆ Finset.univ.filter (fun b => f b = f a) := by
          intro a' ha'
          have heq := (Finset.mem_filter.mp ha').2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hh.2.symm⟩
        exact (Finset.card_le_card hsubset).trans hcard
      · simp only [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.zero_le]
    _ = _ := by simp

end Mo309570

end

section

namespace Mo309570

instance rotationSystemFinite (n : ℕ) : Finite (RotationSystem n) := by
  classical
  refine Finite.of_injective (fun M : RotationSystem n =>
    (⟨M.graph, M.rotation⟩ : Σ G : SimpleGraph (Fin n), Equiv.Perm G.Dart)) ?_
  rintro ⟨G, r, hr⟩ ⟨H, s, hs⟩ h
  cases h
  rfl

end Mo309570

end

section

namespace Mo309570.RotationSystem

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Every neighbor occurs exactly once, in its specified cyclic order. -/
structure NeighborOrders (G : SimpleGraph (Fin n)) where
  listing : Fin n → List (Fin n)
  nodup : ∀ v, (listing v).Nodup
  mem_iff : ∀ v w, w ∈ listing v ↔ G.Adj v w

namespace NeighborOrders

variable (O : NeighborOrders G)

private theorem restricts (v w : Fin n) :
    G.Adj v ((O.listing v).formPerm w) ↔ G.Adj v w := by
  rw [← O.mem_iff, ← O.mem_iff, List.formPerm_mem_iff_mem]

/-- Rotate a dart locally, keeping its first endpoint fixed. -/
def perm : Equiv.Perm G.Dart where
  toFun d := ⟨(d.fst, (O.listing d.fst).formPerm d.snd), (O.restricts _ _).mpr d.adj⟩
  invFun d := ⟨(d.fst, (O.listing d.fst).formPerm.symm d.snd), (O.restricts _ _).mp (by simp)⟩
  left_inv d := SimpleGraph.Dart.ext _ _ <| Prod.ext rfl <| Equiv.symm_apply_apply _ _
  right_inv d := SimpleGraph.Dart.ext _ _ <| Prod.ext rfl <| Equiv.apply_symm_apply _ _

@[simp] theorem perm_fst (d : G.Dart) : (O.perm d).fst = d.fst := rfl
@[simp] theorem perm_snd (d : G.Dart) :
    (O.perm d).snd = (O.listing d.fst).formPerm d.snd := rfl

private theorem power_apply (d : G.Dart) (k : ℕ) :
    ((O.perm ^ k) d).toProd = (d.fst, ((O.listing d.fst).formPerm ^ k) d.snd) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp ih
      simp only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
      apply Prod.ext
      · exact h₁
      · change (O.listing ((O.perm^k) d).fst).formPerm ((O.perm^k) d).snd = _
        rw [h₁,h₂]

private theorem inv_power_apply (d : G.Dart) (k : ℕ) :
    ((O.perm⁻¹ ^ k) d).toProd = (d.fst, (((O.listing d.fst).formPerm)⁻¹ ^ k) d.snd) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp ih
      simp only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
      apply Prod.ext
      · exact h₁
      · change (O.listing ((O.perm⁻¹ ^ k) d).fst).formPerm.symm ((O.perm⁻¹ ^ k) d).snd = _
        rw [h₁,h₂]
        rfl

theorem zpow_apply (d : G.Dart) (k : ℤ) :
    ((O.perm ^ k) d).toProd = (d.fst, ((O.listing d.fst).formPerm ^ k) d.snd) := by
  cases k with
  | ofNat k => exact O.power_apply d k
  | negSucc k => simpa only [zpow_negSucc, ← inv_pow] using O.inv_power_apply d (k+1)

theorem sameCycle_perm (a b : G.Dart) :
    O.perm.SameCycle a b ↔ a.fst = b.fst := by
  constructor
  · rintro ⟨i, hi⟩
    rw [← hi]
    exact (congrArg Prod.fst (O.zpow_apply a i)).symm
  · intro h
    have ha : a.snd ∈ O.listing a.fst := (O.mem_iff _ _).mpr a.adj
    have hb : b.snd ∈ O.listing a.fst := h ▸ (O.mem_iff _ _).mpr b.adj
    obtain ⟨k,hk⟩ := (O.nodup a.fst).isCycleOn_formPerm.2 ha hb
    exact ⟨k, SimpleGraph.Dart.ext _ _ ((O.zpow_apply a k).trans (Prod.ext h hk))⟩

def rotationSystem : Mo309570.RotationSystem n where
  graph := G
  rotation := O.perm
  sameVertex := O.sameCycle_perm

@[simp] theorem rotationSystem_graph : O.rotationSystem.graph = G := rfl

/-- Explicit face successor for a directed edge (v,w). -/
theorem nextFace_pair (d : G.Dart) :
    (O.rotationSystem.nextFaceDart d).toProd =
      (d.snd, (O.listing d.snd).formPerm d.fst) := rfl

end NeighborOrders
end Mo309570.RotationSystem

end

section

namespace Mo309570.WheelFan

/-- Hub, fan root, and the remaining rim vertices, labelled consecutively. -/
abbrev V (m : ℕ) := Fin (m + 4)
def hub (m : ℕ) : V m := ⟨0, by omega⟩
def root (m : ℕ) : V m := ⟨1, by omega⟩
def last (m : ℕ) : V m := ⟨m + 3, by omega⟩
def chordEnd {m : ℕ} (i : Fin m) : V m := ⟨i.val + 3, by omega⟩

/-- A wheel on m + 4 vertices with each possible fan chord independently optional. -/
def graph (m : ℕ) (s : Finset (Fin m)) : SimpleGraph (V m) where
  Adj x y := x ≠ y ∧
    (x = hub m ∨ y = hub m ∨
      (0 < x.val ∧ x.val + 1 = y.val) ∨ (0 < y.val ∧ y.val + 1 = x.val) ∨
      (x = root m ∧ y = last m) ∨ (y = root m ∧ x = last m) ∨
      (x = root m ∧ ∃ i ∈ s, y = chordEnd i) ∨
      (y = root m ∧ ∃ i ∈ s, x = chordEnd i))
  symm := ⟨by rintro x y ⟨h, h'⟩; exact ⟨h.symm, by simpa only [or_assoc, or_left_comm, or_comm] using h'⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem adj_root_chordEnd {m : ℕ} (s : Finset (Fin m)) (i : Fin m) :
    (graph m s).Adj (root m) (chordEnd i) ↔ i ∈ s := by
  constructor
  · rintro ⟨_, h | h | h | h | h | h | h | h⟩
    · have := congrArg Fin.val h
      simp [root, hub] at this
    · have := congrArg Fin.val h
      simp [chordEnd, hub] at this
    · simp [root, chordEnd] at h
    · simp [root, chordEnd] at h
    · have hh := congrArg Fin.val h.2
      simp [chordEnd, last] at hh
      omega
    · have hh := congrArg Fin.val h.1
      simp [chordEnd, root] at hh
    · obtain ⟨j, hj, heq⟩ := h.2
      have h' := congrArg Fin.val heq
      have : i = j := Fin.ext (by simpa [chordEnd] using h')
      exact this ▸ hj
    · have hh := congrArg Fin.val h.1
      simp [chordEnd, root] at hh
  · intro hi
    refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩))))))⟩
    intro h
    have hh := congrArg Fin.val h
    simp [chordEnd, root] at hh

theorem graph_injective (m : ℕ) : Function.Injective (graph m) := by
  intro s t h
  ext i
  rw [← adj_root_chordEnd s i, h, adj_root_chordEnd]

private theorem adjacent_inc {m : ℕ} (s : Finset (Fin m)) {x y : V m}
    (hp : 0 < x.val) (hxy : x.val + 1 = y.val) : (graph m s).Adj x y := by
  refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨hp, hxy⟩))⟩
  intro h
  subst y
  omega

private theorem adjacent_wrap (m : ℕ) (s : Finset (Fin m)) :
    (graph m s).Adj (root m) (last m) := by
  refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  intro h
  have := congrArg Fin.val h
  simp [root, last] at this

private abbrev Remaining {m : ℕ} (r : Finset (V m)) := {x : V m // x ∉ r}

private theorem reach_interval {m : ℕ} (s : Finset (Fin m)) (r : Finset (V m))
    (u v : Remaining r) (hpos : 0 < u.val.val) (huv : u.val.val ≤ v.val.val)
    (hfree : ∀ j : V m, u.val.val ≤ j.val → j.val ≤ v.val.val → j ∉ r) :
    ((graph m s).induce ((r : Set (V m))ᶜ)).Reachable u v := by
  let G := (graph m s).induce ((r : Set (V m))ᶜ)
  have aux : ∀ k : ℕ, ∀ w : Remaining r, w.val.val = k →
      u.val.val ≤ k → k ≤ v.val.val → G.Reachable u w := by
    intro k
    induction k with
    | zero =>
        intro w hw hk
        omega
    | succ k ih =>
        intro w hw hk hkv
        by_cases heq : u.val.val = k + 1
        · have h : u = w := Subtype.ext (Fin.ext (heq.trans hw.symm))
          subst w
          exact SimpleGraph.Reachable.refl u
        · have hku : u.val.val ≤ k := by omega
          let j : V m := ⟨k, by have := w.val.isLt; omega⟩
          let z : Remaining r := ⟨j, hfree j hku (by change k ≤ _; omega)⟩
          exact (ih z rfl hku (by omega)).trans
            (show G.Adj z w from adjacent_inc s (by change 0 < k; omega) (by change k+1 = w.val.val; exact hw.symm)).reachable
  exact aux v.val.val v rfl huv le_rfl

theorem connected_after_delete {m : ℕ} (s : Finset (Fin m)) (r : Finset (V m))
    (hr : r.card ≤ 2) : ((graph m s).induce ((r : Set (V m))ᶜ)).Connected := by
  classical
  let G := (graph m s).induce ((r : Set (V m))ᶜ)
  change G.Connected
  by_cases hhub : hub m ∈ r
  · have hsmall : (r.erase (hub m)).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hhub]; omega
    have hj : ∀ j k : V m, j ∈ r → k ∈ r → 0 < j.val → 0 < k.val → j = k := by
      intro j k h1 h2 h3 h4
      apply Finset.card_le_one.mp hsmall
      · apply Finset.mem_erase.mpr
        exact ⟨fun H => by have hc : j.val = 0 := congrArg Fin.val H; omega, h1⟩
      · apply Finset.mem_erase.mpr
        exact ⟨fun H => by have hc : k.val = 0 := congrArg Fin.val H; omega, h2⟩
    have nonhub (w : Remaining r) : 0 < w.val.val := by
      by_contra! hn
      have hh : w.val = hub m := Fin.ext (by change _ = 0; omega)
      exact w.property (hh ▸ hhub)
    have path (u v : Remaining r) (huv : u.val.val ≤ v.val.val) : G.Reachable u v := by
      by_cases hp : ∀ j : V m, u.val.val ≤ j.val → j.val ≤ v.val.val → j ∉ r
      · exact reach_interval s r u v (nonhub u) huv hp
      · push Not at hp
        obtain ⟨j, huj, hjv, hjr⟩ := hp
        have hu : u.val.val < j.val := lt_of_le_of_ne huj (fun H => u.property (Fin.ext H ▸ hjr))
        have hv : j.val < v.val.val := lt_of_le_of_ne hjv (fun H => v.property (Fin.ext H ▸ hjr))
        have hjp : 0 < j.val := lt_trans (nonhub u) hu
        have out (k : V m) (hk : 0 < k.val) (hne : k.val ≠ j.val) : k ∉ r :=
          fun hkr => hne (congrArg Fin.val (hj k j hkr hjr hk hjp))
        let lo : Remaining r := ⟨root m, out _ (by change 0 < (1 : ℕ); decide) (by change 1 ≠ _; have := nonhub u; omega)⟩
        let hi : Remaining r := ⟨last m, out _ (by change 0 < m+3; omega)
            (by change m+3 ≠ _; have := v.val.isLt; omega)⟩
        have low : G.Reachable lo u := reach_interval s r lo u (by change 0 < (1 : ℕ); decide) (nonhub u)
          (by intro k hk hk'; exact out k (by change 1 ≤ k.val at hk; omega) (by omega))
        have high : G.Reachable v hi := reach_interval s r v hi (nonhub v)
          (by change _ ≤ m+3; have := v.val.isLt; omega)
          (by intro k hk hk'; exact out k (lt_of_lt_of_le (nonhub v) hk) (by omega))
        exact low.symm.trans ((show G.Adj lo hi from adjacent_wrap m s).reachable.trans high.symm)
    have nonempty : Nonempty (Remaining r) := by
      by_cases h : root m ∈ r
      · exact ⟨last m, fun hh => by
          have he := hj (root m) (last m) h hh (by change 0 < (1 : ℕ); decide) (by change 0 < m+3; omega)
          have H := congrArg Fin.val he
          simp [root, last] at H⟩
      · exact ⟨root m, h⟩
    exact @SimpleGraph.Connected.mk _ G (fun u v =>
      (le_total u.val.val v.val.val).elim (path u v) (fun h => (path v u h).symm)) nonempty
  · let a : Remaining r := ⟨hub m, hhub⟩
    apply SimpleGraph.Connected.of_isUniversal (v := a)
    intro w h
    show (graph m s).Adj (hub m) w.val
    exact ⟨fun eq => h (Subtype.ext eq), Or.inl rfl⟩

theorem threeConnected_of_rotates {m : ℕ} (s : Finset (Fin m)) (M : RotationSystem (m+4))
    (hg : M.graph = graph m s) : M.ThreeConnected := by
  refine ⟨by omega, ?_⟩
  intro r hr
  rw [hg]
  exact connected_after_delete s r hr

end Mo309570.WheelFan

end

section

namespace Mo309570.WheelFan

private def rightEnd {m : ℕ} (v : V m) : V m :=
  ⟨min (v.val + 1) (m + 3), by omega⟩

private def leftEnd {m : ℕ} (v : V m) : V m :=
  ⟨max (v.val - 1) 2, by have := v.isLt; omega⟩

/-- Consecutive cyclic neighbor slots of the plane wheel and its fan. -/
def slots (m : ℕ) (v : V m) : List (V m) :=
  if v = hub m then List.finRange (m+4)
  else if v = root m then (List.finRange (m+4)).reverse
  else [rightEnd v, hub m, leftEnd v, root m]

private theorem pathVertex {m : ℕ} {v : V m}
    (ha : v ≠ hub m) (hb : v ≠ root m) : 2 ≤ v.val := by
  have h0 : v.val ≠ 0 := fun h => ha (Fin.ext h)
  have h1 : v.val ≠ 1 := fun h => hb (Fin.ext h)
  omega

theorem slots_nodup (m : ℕ) (v : V m) : (slots m v).Nodup := by
  unfold slots
  split
  · exact List.nodup_finRange _
  next h =>
    split
    · exact List.nodup_reverse.mpr (List.nodup_finRange _)
    next hb =>
      have hv := pathVertex h hb
      have htop := v.isLt
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, or_false, and_true, not_false_eq_true]
      repeat' constructor
      all_goals intro hx; have hvv := congrArg Fin.val hx
      all_goals simp only [rightEnd, leftEnd, hub, root] at hvv; omega

theorem mem_slots {m : ℕ} (s : Finset (Fin m)) {v w : V m}
    (h : (graph m s).Adj v w) : w ∈ slots m v := by
  unfold slots
  split
  · exact List.mem_finRange _
  next ha =>
    split
    · simp
    next hb =>
      have hv := pathVertex ha hb
      by_cases hw0 : w = hub m
      · simp [hw0]
      by_cases hw1 : w = root m
      · simp [hw1]
      have hw := pathVertex hw0 hw1
      have htop := w.isLt
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases h.2 with h|h|h|h|h|h|h|h
      · contradiction
      · contradiction
      · left
        apply Fin.ext
        change w.val = min _ _
        omega
      · right; right; left
        apply Fin.ext
        change w.val = max _ _
        omega
      · exact False.elim (hb h.1)
      · exact False.elim (hw1 h.1)
      · exact False.elim (hb h.1)
      · exact False.elim (hw1 h.1)

instance graphDecidableAdj (m : ℕ) (s : Finset (Fin m)) : DecidableRel (graph m s).Adj := by
  intro x y
  change Decidable (x ≠ y ∧ _)
  dsimp [graph]
  infer_instance

/-- The counterclockwise orders in the drawing with a=(0,1), b=(0,-1) and pᵢ=(i,0). -/
def orders (m : ℕ) (s : Finset (Fin m)) : RotationSystem.NeighborOrders (graph m s) where
  listing v := (slots m v).filter (fun w => decide ((graph m s).Adj v w))
  nodup v := (slots_nodup m v).filter _
  mem_iff v w := by
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨mem_slots s h, h⟩⟩

def rotation (m : ℕ) (s : Finset (Fin m)) : RotationSystem (m+4) :=
  (orders m s).rotationSystem

theorem rotation_threeConnected (m : ℕ) (s : Finset (Fin m)) :
    (rotation m s).ThreeConnected := threeConnected_of_rotates s _ rfl

theorem face_step {m : ℕ} (s : Finset (Fin m)) (d : (graph m s).Dart) :
    ((rotation m s).nextFaceDart d).toProd =
      (d.snd, ((orders m s).listing d.snd).formPerm d.fst) := rfl

end Mo309570.WheelFan

end

section

namespace Mo309570.WheelFan

private abbrev EdgeCode {m : ℕ} (s : Finset (Fin m)) :=
  Fin (m+3) ⊕ Fin (m+2) ⊕ Unit ⊕ {i // i ∈ s}

private def endpoints {m : ℕ} {s : Finset (Fin m)} : EdgeCode s → V m × V m
  | .inl i => (hub m, ⟨i.val + 1, by omega⟩)
  | .inr (.inl i) => (⟨i.val+1, by omega⟩, ⟨i.val+2, by omega⟩)
  | .inr (.inr (.inl ())) => (root m, last m)
  | .inr (.inr (.inr i)) => (root m, chordEnd i.val)

private theorem endpoints_lt {m : ℕ} {s : Finset (Fin m)} (i : EdgeCode s) :
    (endpoints i).1.val < (endpoints i).2.val := by
  rcases i with i | i | ⟨⟩ | i <;> simp only [endpoints, hub, last, root, chordEnd] <;> omega

private theorem adjacent_endpoints {m : ℕ} {s : Finset (Fin m)} (i : EdgeCode s) :
    (graph m s).Adj (endpoints i).1 (endpoints i).2 := by
  refine ⟨(fun h => (Nat.ne_of_lt (endpoints_lt i)) (congrArg Fin.val h)), ?_⟩
  rcases i with i | i | ⟨⟩ | i
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl ⟨by change 0 < i.val + 1; omega, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, i.val, i.property, rfl⟩))))))

private theorem endpoints_injective {m : ℕ} {s : Finset (Fin m)} :
    Function.Injective (endpoints (s := s)) := by
  intro a b h
  have h₁ := congrArg (fun p : V m × V m => p.1.val) h
  have h₂ := congrArg (fun p : V m × V m => p.2.val) h
  rcases a with a|a|⟨⟩|a <;> rcases b with b|b|⟨⟩|b <;>
    simp only [endpoints, hub, root, last, chordEnd] at h₁ h₂
  all_goals first | rfl | omega | simp only [Sum.inl.injEq, Sum.inr.injEq]
  all_goals first | exact Fin.ext (by omega) | exact Subtype.ext (Fin.ext (by omega))

private def codeEdge {m : ℕ} {s : Finset (Fin m)} (i : EdgeCode s) : (graph m s).edgeSet :=
  ⟨s((endpoints i).1, (endpoints i).2), ((graph m s).mem_edgeSet).mpr (adjacent_endpoints i)⟩

private theorem codeEdge_injective {m : ℕ} {s : Finset (Fin m)} :
    Function.Injective (codeEdge (s := s)) := by
  intro i j he
  have h : s((endpoints i).1, (endpoints i).2) = s((endpoints j).1, (endpoints j).2) :=
    congrArg Subtype.val he
  rcases Sym2.eq_iff.mp h with h|h
  · exact endpoints_injective (Prod.ext h.1 h.2)
  · have ha := endpoints_lt i
    have hb := endpoints_lt j
    rw [h.1,h.2] at ha
    omega

private theorem ordered_adj {m : ℕ} (s : Finset (Fin m)) {x y : V m}
    (hxy : x.val < y.val) (h : (graph m s).Adj x y) :
    ∃ i : EdgeCode s, endpoints i = (x,y) := by
  have hy := y.isLt
  have hx := x.isLt
  rcases h.2 with h|h|h|h|h|h|h|h
  · refine ⟨.inl ⟨y.val-1, by omega⟩, Prod.ext h.symm (Fin.ext ?_)⟩
    change y.val-1+1 = y.val
    omega
  · have hz : y.val = 0 := congrArg Fin.val h
    omega
  · refine ⟨.inr (.inl ⟨x.val-1, by omega⟩), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change x.val-1+1 = x.val
      omega
    · change x.val-1+2 = y.val
      omega
  · omega
  · exact ⟨.inr (.inr (.inl ())), Prod.ext h.1.symm h.2.symm⟩
  · have h₁ : y.val = 1 := congrArg Fin.val h.1
    have h₂ : x.val = m+3 := congrArg Fin.val h.2
    omega
  · obtain ⟨i, hi, he⟩ := h.2
    exact ⟨.inr (.inr (.inr ⟨i,hi⟩)), Prod.ext h.1.symm he.symm⟩
  · obtain ⟨i,hi,he⟩ := h.2
    have h₁ : y.val = 1 := congrArg Fin.val h.1
    have h₂ : x.val = i.val+3 := congrArg Fin.val he
    omega

private theorem codeEdge_surjective {m : ℕ} {s : Finset (Fin m)} :
    Function.Surjective (codeEdge (s := s)) := by
  rintro ⟨e,he⟩
  suffices h : ∀ e : Sym2 (V m), e ∈ (graph m s).edgeSet →
      ∃ i : EdgeCode s, (codeEdge i).val = e by
    obtain ⟨i,hi⟩ := h e he
    exact ⟨i, Subtype.ext hi⟩
  intro a
  induction a using Sym2.inductionOn with
  | _ x y =>
      intro he
      have h := ((graph m s).mem_edgeSet).mp he
      have limit : x.val ≠ y.val := fun z => h.ne (Fin.ext z)
      rcases lt_or_gt_of_ne limit with hxy|hyx
      · obtain ⟨i,hi⟩ := ordered_adj s hxy h
        exact ⟨i, congrArg (fun p : V m × V m => s(p.1,p.2)) hi⟩
      · obtain ⟨i,hi⟩ := ordered_adj s hyx h.symm
        exact ⟨i, (congrArg (fun p : V m × V m => s(p.1,p.2)) hi).trans Sym2.eq_swap⟩

/-- Every wheel has one spoke and one rim edge per rim vertex. Each fan bit adds one edge. -/
theorem edge_card {m : ℕ} (s : Finset (Fin m)) :
    Nat.card (graph m s).edgeSet = 2*(m+3) + s.card := by
  let e : EdgeCode s ≃ (graph m s).edgeSet := Equiv.ofBijective codeEdge
    ⟨codeEdge_injective, codeEdge_surjective⟩
  rw [← Nat.card_congr e]
  simp [EdgeCode, Nat.card_eq_fintype_card]
  omega

end Mo309570.WheelFan

end

section

namespace Mo309570.WheelFan

namespace OrderedTurn

variable {α : Type*} [LinearOrder α] {L : List α}

private theorem idx_lt (hL : L.Pairwise (· < ·)) {x y : α}
    (hx : x ∈ L) (hy : y ∈ L) (hxy : x < y) : L.idxOf x < L.idxOf y := by
  have ix := List.idxOf_lt_length_iff.mpr hx
  have iy := List.idxOf_lt_length_iff.mpr hy
  rcases lt_trichotomy (L.idxOf x) (L.idxOf y) with good|eq|bad
  · exact good
  · have same : x = y := by
      calc x = L[L.idxOf x] := (List.getElem_idxOf ix).symm
           _ = L[L.idxOf y] := by congr 1
           _ = y := List.getElem_idxOf iy
    exact (hxy.ne same).elim
  · have hh := (List.pairwise_iff_getElem.mp hL) _ _ iy ix bad
    rw [List.getElem_idxOf iy, List.getElem_idxOf ix] at hh
    exact (lt_asymm hxy hh).elim

/-- Two consecutive members of a strictly increasing list follow each other in its cyclic order. -/
theorem next (hL : L.Pairwise (· < ·)) {x y : α} (hx : x ∈ L) (hy : y ∈ L)
    (hxy : x < y) (gap : ∀ z ∈ L, x < z → z < y → False) : L.formPerm x = y := by
  have ix := List.idxOf_lt_length_iff.mpr hx
  have iy := List.idxOf_lt_length_iff.mpr hy
  have h := idx_lt hL hx hy hxy
  have e : L.idxOf x + 1 = L.idxOf y := by
    by_contra hn
    have iz : L.idxOf x + 1 < L.length := by omega
    have hxz := (List.pairwise_iff_getElem.mp hL) _ _ ix iz (Nat.lt_succ_self _)
    have hzy := (List.pairwise_iff_getElem.mp hL) _ _ iz iy (by omega)
    rw [List.getElem_idxOf ix] at hxz
    rw [List.getElem_idxOf iy] at hzy
    exact gap _ (List.getElem_mem iz) hxz hzy
  rw [← List.getElem_idxOf ix, L.formPerm_apply_lt_getElem hL.nodup _ (by omega)]
  exact (show L[L.idxOf x + 1] = L[L.idxOf y] by congr 1).trans (List.getElem_idxOf iy)

/-- The greatest list member is followed cyclically by the least member. -/
theorem wrap (hL : L.Pairwise (· < ·)) {x y : α} (hx : x ∈ L) (hy : y ∈ L)
    (hmax : ∀ z ∈ L, z ≤ x) (hmin : ∀ z ∈ L, y ≤ z) : L.formPerm x = y := by
  have ix := List.idxOf_lt_length_iff.mpr hx
  have iy := List.idxOf_lt_length_iff.mpr hy
  have ex : L.idxOf x + 1 = L.length := by
    by_contra hn
    have iz : L.idxOf x + 1 < L.length := by omega
    have hz := (List.pairwise_iff_getElem.mp hL) _ _ ix iz (Nat.lt_succ_self _)
    rw [List.getElem_idxOf ix] at hz
    exact (not_lt_of_ge (hmax _ (List.getElem_mem iz))) hz
  have ey : L.idxOf y = 0 := by
    by_contra hn
    have iz : 0 < L.length := by omega
    have hz := (List.pairwise_iff_getElem.mp hL) _ _ iz iy (by omega)
    rw [List.getElem_idxOf iy] at hz
    exact (not_lt_of_ge (hmin _ (List.getElem_mem iz))) hz
  rw [← List.getElem_idxOf ix, L.formPerm_apply_getElem hL.nodup]
  have ez : (L.idxOf x + 1) % L.length = L.idxOf y := by rw [ex, Nat.mod_self, ey]
  exact (show L[(L.idxOf x + 1) % L.length] = L[L.idxOf y] by congr 1).trans (List.getElem_idxOf iy)

end OrderedTurn

/-- The fan root enumerates its neighbors in descending order. -/
def rootNeighbors {m : ℕ} (s : Finset (Fin m)) : List (V m) :=
  (List.finRange _).filter (fun w => decide ((graph m s).Adj (root m) w))

theorem root_listing {m : ℕ} (s : Finset (Fin m)) :
    (orders m s).listing (root m) = (rootNeighbors s).reverse := by
  have hne : root m ≠ hub m := fun e => by have hh := congrArg Fin.val e; simp [root,hub] at hh
  simp [orders, slots, rootNeighbors, hne, List.filter_reverse]

theorem mem_rootNeighbors {m : ℕ} (s : Finset (Fin m)) (v : V m) :
    v ∈ rootNeighbors s ↔ (graph m s).Adj (root m) v := by simp [rootNeighbors]

theorem turn_root_next {m : ℕ} (s : Finset (Fin m)) {x y : V m}
    (hx : (graph m s).Adj (root m) x) (hy : (graph m s).Adj (root m) y) (hxy : x < y)
    (gap : ∀ z, (graph m s).Adj (root m) z → x < z → z < y → False) :
    ((orders m s).listing (root m)).formPerm y = x := by
  rw [root_listing, List.formPerm_reverse]
  apply (rootNeighbors s).formPerm.injective
  change (rootNeighbors s).formPerm ((rootNeighbors s).formPerm.symm y) = _
  rw [Equiv.apply_symm_apply]
  symm
  apply OrderedTurn.next ((List.pairwise_lt_finRange _).filter _) ((mem_rootNeighbors s x).mpr hx)
    ((mem_rootNeighbors s y).mpr hy) hxy
  exact fun z hz => gap z ((mem_rootNeighbors s z).mp hz)

theorem turn_root_wrap {m : ℕ} (s : Finset (Fin m)) {x y : V m}
    (hx : (graph m s).Adj (root m) x) (hy : (graph m s).Adj (root m) y)
    (hmax : ∀ z, (graph m s).Adj (root m) z → z ≤ x)
    (hmin : ∀ z, (graph m s).Adj (root m) z → y ≤ z) :
    ((orders m s).listing (root m)).formPerm y = x := by
  rw [root_listing, List.formPerm_reverse]
  apply (rootNeighbors s).formPerm.injective
  change (rootNeighbors s).formPerm ((rootNeighbors s).formPerm.symm y) = _
  rw [Equiv.apply_symm_apply]
  symm
  apply OrderedTurn.wrap ((List.pairwise_lt_finRange _).filter _) ((mem_rootNeighbors s x).mpr hx)
    ((mem_rootNeighbors s y).mpr hy)
  · exact fun z hz => hmax z ((mem_rootNeighbors s z).mp hz)
  · exact fun z hz => hmin z ((mem_rootNeighbors s z).mp hz)

theorem adj_hub_pos {m : ℕ} (s : Finset (Fin m)) {v : V m} :
    (graph m s).Adj (hub m) v ↔ 0 < v.val := by
  constructor
  · intro h
    by_contra! hn
    exact h.ne (Fin.ext (by change 0 = v.val; omega))
  · intro hp
    refine ⟨?_, Or.inl rfl⟩
    intro he
    have h0 : 0 = v.val := congrArg Fin.val he
    omega

theorem increasing_hub {m : ℕ} (s : Finset (Fin m)) :
    ((orders m s).listing (hub m)).Pairwise (· < ·) := by
  simpa [orders, slots] using (List.pairwise_lt_finRange (m+4)).filter
    (fun w => decide ((graph m s).Adj (hub m) w))

theorem turn_hub_succ {m : ℕ} (s : Finset (Fin m)) {x y : V m}
    (hx : 0 < x.val) (hh : x.val + 1 = y.val) :
    ((orders m s).listing (hub m)).formPerm x = y := by
  have mem (z : V m) : z ∈ (orders m s).listing (hub m) ↔ 0 < z.val :=
    ((orders m s).mem_iff _ z).trans (adj_hub_pos s)
  apply OrderedTurn.next (increasing_hub s) ((mem x).mpr hx) ((mem y).mpr (by omega))
    (show x.val < y.val by omega)
  intro z hz h1 h2
  change x.val < z.val at h1
  change z.val < y.val at h2
  omega

theorem turn_hub_wrap {m : ℕ} (s : Finset (Fin m)) :
    ((orders m s).listing (hub m)).formPerm (last m) = root m := by
  have mem (z : V m) : z ∈ (orders m s).listing (hub m) ↔ 0 < z.val :=
    ((orders m s).mem_iff _ z).trans (adj_hub_pos s)
  apply OrderedTurn.wrap (increasing_hub s) ((mem _).mpr (by change 0 < m+3; omega))
    ((mem _).mpr (by change 0 < 1; decide))
  · intro z _
    change z.val ≤ m+3
    have := z.isLt
    omega
  · intro z hz
    exact (mem z).mp hz


end Mo309570.WheelFan

end

section

namespace Mo309570.WheelFan

def toRight {m : ℕ} (v : V m) : V m := ⟨min (v.val+1) (m+3), by omega⟩
def toLeft {m : ℕ} (v : V m) : V m := ⟨max (v.val-1) 2, by have := v.isLt; omega⟩
def firstPath (m : ℕ) : V m := ⟨2, by omega⟩

theorem adj_increment {m : ℕ} (s : Finset (Fin m)) {x y : V m}
    (hx : 0 < x.val) (hy : x.val + 1 = y.val) : (graph m s).Adj x y := by
  refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨hx,hy⟩))⟩
  intro h
  subst y
  omega

theorem adj_root_last {m : ℕ} (s : Finset (Fin m)) :
    (graph m s).Adj (root m) (last m) := by
  refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))⟩
  intro h
  have hh := congrArg Fin.val h
  simp [root,last] at hh

theorem adj_root_first {m : ℕ} (s : Finset (Fin m)) :
    (graph m s).Adj (root m) (firstPath m) :=
  adj_increment s (by change 0 < 1; decide) rfl

theorem path_listing {m : ℕ} (s : Finset (Fin m)) {v : V m}
    (hv : 2 ≤ v.val) :
    (orders m s).listing v =
      (if v.val < m+3 then [toRight v] else []) ++ [hub m] ++
      (if 2 < v.val then [toLeft v] else []) ++
      (if (graph m s).Adj v (root m) then [root m] else []) := by
  have h₀ : v ≠ hub m := fun e => by have h : v.val=0 := congrArg Fin.val e; omega
  have h₁ : v ≠ root m := fun e => by have h : v.val=1 := congrArg Fin.val e; omega
  have hz := v.isLt
  have ha := ((adj_hub_pos s).mpr (show 0 < v.val by omega)).symm
  have hr : (graph m s).Adj v (toRight v) ↔ v.val < m+3 := by
    constructor
    · intro g
      by_contra! hn
      apply g.ne
      apply Fin.ext
      change v.val = min (v.val+1) (m+3)
      omega
    · intro h
      apply adj_increment s (by omega)
      change _ = min (v.val+1) (m+3)
      omega
  have hl : (graph m s).Adj v (toLeft v) ↔ 2 < v.val := by
    constructor
    · intro g
      by_contra! hn
      apply g.ne
      apply Fin.ext
      change v.val = max (v.val-1) 2
      omega
    · intro h
      apply SimpleGraph.Adj.symm
      apply adj_increment s
      · change 0 < max (v.val-1) 2
        omega
      · change max (v.val-1) 2 + 1 = v.val
        omega
  change (slots m v).filter _ = _
  have he : slots m v = [toRight v, hub m, toLeft v, root m] := by
    unfold slots
    rw [if_neg h₀, if_neg h₁]
    rfl
  rw [he]
  by_cases R : v.val < m+3 <;> by_cases L : 2 < v.val <;> by_cases Z : (graph m s).Adj v (root m) <;>
    simp [List.filter,hr,hl,ha,R,L,Z]

private theorem distinct_slots {m : ℕ} {v : V m} (hv : 2 ≤ v.val) :
    [toRight v, hub m, toLeft v, root m].Nodup := by
  have hz := v.isLt
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or, or_false,
    and_true, not_false_eq_true]
  repeat' constructor
  all_goals intro eq; have hh := congrArg Fin.val eq
  all_goals simp only [toRight, toLeft, hub, root] at hh; omega


private theorem listTurns {α : Type*} [DecidableEq α] {r a l b : α}
    (H : [r,a,l,b].Nodup) (R L B : Bool) :
    let g := ((if R then [r] else []) ++ [a] ++
      (if L then [l] else []) ++ (if B then [b] else [])).formPerm
    (R = true → g r = a) ∧
      g a = (if L then l else if B then b else if R then r else a) ∧
      (L = true → g l = (if B then b else if R then r else a)) ∧
      (B = true → g b = (if R then r else a)) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or, or_false,
    and_true, not_false_eq_true] at H
  obtain ⟨⟨hra,hrl,hrb⟩,⟨hal,hab⟩,hlb⟩ := H
  cases R <;> cases L <;> cases B <;>
    simp [List.formPerm, Equiv.swap_apply_def, hra, hrl, hrb, hal, hab, hlb,
      Ne.symm hrl, Ne.symm hrb, Ne.symm hal, Ne.symm hab, Ne.symm hlb]

theorem path_turns {m : ℕ} (s : Finset (Fin m)) {v : V m} (hv : 2 ≤ v.val) :
    let g := ((orders m s).listing v).formPerm
    (v.val < m+3 → g (toRight v) = hub m) ∧
      g (hub m) = (if 2 < v.val then toLeft v else root m) ∧
      (2 < v.val → g (toLeft v) =
        (if (graph m s).Adj v (root m) then root m else toRight v)) ∧
      ((graph m s).Adj v (root m) → g (root m) =
        (if v.val < m+3 then toRight v else hub m)) := by
  have allowedFirst (h : ¬2 < v.val) : (graph m s).Adj v (root m) := by
    have he : v = firstPath m := Fin.ext (by change _ = 2; omega)
    rw [he]
    exact (adj_root_first s).symm
  have allowedLast (h : ¬v.val < m+3) : (graph m s).Adj v (root m) := by
    have he : v = last m := Fin.ext (by have := v.isLt; change _ = m+3; omega)
    rw [he]
    exact (adj_root_last s).symm
  rw [path_listing s hv]
  have H := listTurns (distinct_slots hv) (decide (v.val < m+3))
    (decide (2 < v.val)) (decide ((graph m s).Adj v (root m)))
  simp only [decide_eq_true_eq] at H
  by_cases R : v.val < m+3 <;> by_cases L : 2 < v.val <;> by_cases B : (graph m s).Adj v (root m)
  all_goals first | exact (B (allowedFirst L)).elim | exact (B (allowedLast R)).elim |
    simpa only [R,L,B,if_true,if_false, true_implies, false_implies, true_and,
      and_true, and_self] using H

end Mo309570.WheelFan

end

section

namespace Mo309570.WheelFan

/-- The preceding rim vertex, with the first rim vertex following the last. -/
def rimPrev {m : ℕ} (v : V m) : V m :=
  if v = root m then last m else ⟨v.val-1, by have := v.isLt; omega⟩

private theorem hub_ne_root (m : ℕ) : hub m ≠ root m := fun h => by
  have H := congrArg Fin.val h
  simp [hub,root] at H

theorem root_turns_ends {m : ℕ} (s : Finset (Fin m)) :
    ((orders m s).listing (root m)).formPerm (hub m) = last m ∧
    ((orders m s).listing (root m)).formPerm (firstPath m) = hub m := by
  have ha : (graph m s).Adj (root m) (hub m) :=
    ((adj_hub_pos s).mpr (show 0 < (root m).val by change 0 < 1; decide)).symm
  constructor
  · apply turn_root_wrap s (adj_root_last s) ha
    · intro z _
      change z.val ≤ m+3
      have := z.isLt
      omega
    · intro z _
      change 0 ≤ z.val
      omega
  · apply turn_root_next s ha (adj_root_first s) (by change (0 : ℕ) < 2; decide)
    intro z hz lo hi
    change 0 < z.val at lo
    change z.val < 2 at hi
    exact hz.ne (Fin.ext (by change 1 = z.val; omega))

/-- Traversing the three oriented corners of the triangle at the hub. -/
theorem upper_turns {m : ℕ} (s : Finset (Fin m)) {v : V m} (hv : 0 < v.val) :
    ((orders m s).listing v).formPerm (hub m) = rimPrev v ∧
    ((orders m s).listing (rimPrev v)).formPerm v = hub m ∧
    ((orders m s).listing (hub m)).formPerm (rimPrev v) = v := by
  have hz := v.isLt
  by_cases hroot : v = root m
  · subst v
    have hp : rimPrev (root m) = last m := by simp [rimPrev]
    rw [hp]
    refine ⟨(root_turns_ends s).1, ?_, turn_hub_wrap s⟩
    have h := (path_turns s (v := last m) (by change 2 ≤ m+3; omega)).2.2.2 (adj_root_last s).symm
    simpa only [last, lt_self_iff_false, if_false] using h
  · have h1 : v.val ≠ 1 := fun H => hroot (Fin.ext H)
    have hv' : 2 ≤ v.val := by omega
    have hp : (rimPrev v).val = v.val-1 := by simp [rimPrev,hroot]
    have hturn := turn_hub_succ s (x := rimPrev v) (y := v) (by omega) (by omega)
    by_cases first : v.val = 2
    · have eq : v = firstPath m := Fin.ext first
      have hprev : rimPrev v = root m := Fin.ext (by change _ = 1; omega)
      refine ⟨?_, ?_, hturn⟩
      · rw [hprev, (path_turns s hv').2.1, if_neg (by omega)]
      · rw [hprev,eq]
        exact (root_turns_ends s).2
    · have h : 2 < v.val := by omega
      have mid : toLeft v = rimPrev v := Fin.ext (by change max (v.val-1) 2 = _; omega)
      have hr : toRight (rimPrev v) = v := Fin.ext (by change min (_+1) (m+3) = _; omega)
      refine ⟨?_, ?_, hturn⟩
      · rw [(path_turns s hv').2.1, if_pos h, mid]
      · have hh := (path_turns s (v := rimPrev v) (by omega)).1 (by omega)
        rwa [hr] at hh

end Mo309570.WheelFan

end

section

namespace Mo309570.WheelFan
variable {m : ℕ} (s : Finset (Fin m))

def Spoke (x : V m) : Prop := 2 ≤ x.val ∧ (graph m s).Adj (root m) x

theorem spoke_first : Spoke s (firstPath m) := ⟨le_rfl, adj_root_first s⟩
theorem spoke_last : Spoke s (last m) := ⟨by change 2 ≤ m+3; omega, adj_root_last s⟩

structure GapBetween (l r : V m) : Prop where
  leftSpoke : Spoke s l
  rightSpoke : Spoke s r
  lt : l < r
  clear : ∀ z, Spoke s z → l < z → z < r → False

abbrev Gap := {p : V m × V m // GapBetween s p.1 p.2}

theorem gap_around {k : V m} (hk : 2 ≤ k.val) (hk' : k.val < m+3) :
    ∃ g : Gap s, g.val.1 ≤ k ∧ k < g.val.2 := by
  classical
  let L := Finset.univ.filter fun v : V m => Spoke s v ∧ v ≤ k
  let R := Finset.univ.filter fun v : V m => Spoke s v ∧ k < v
  have hL : L.Nonempty := ⟨firstPath m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, spoke_first s,hk⟩⟩
  have hR : R.Nonempty := ⟨last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, spoke_last s,hk'⟩⟩
  let l := L.max' hL
  let r := R.min' hR
  have h₁ : Spoke s l ∧ l ≤ k := (Finset.mem_filter.mp (L.max'_mem hL)).2
  have h₂ : Spoke s r ∧ k < r := (Finset.mem_filter.mp (R.min'_mem hR)).2
  refine ⟨⟨(l,r), h₁.1,h₂.1,lt_of_le_of_lt h₁.2 h₂.2,?_⟩,h₁.2,h₂.2⟩
  intro z hz hlz hzr
  rcases le_or_gt z k with h|h
  · exact (not_lt_of_ge (L.le_max' z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,h⟩))) hlz
  · exact (not_lt_of_ge (R.min'_le z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,h⟩))) hzr

theorem gap_unique {k : V m} {g h : Gap s}
    (gl : g.val.1 ≤ k) (gr : k < g.val.2) (hl : h.val.1 ≤ k) (hr : k < h.val.2) : g = h := by
  have eq₁ : g.val.1 = h.val.1 := by
    rcases lt_trichotomy g.val.1 h.val.1 with lt|he|gt
    · exact False.elim (g.property.clear _ h.property.leftSpoke lt (lt_of_le_of_lt hl gr))
    · exact he
    · exact False.elim (h.property.clear _ g.property.leftSpoke gt (lt_of_le_of_lt gl hr))
  have eq₂ : g.val.2 = h.val.2 := by
    rcases lt_trichotomy g.val.2 h.val.2 with lt|he|gt
    · exact False.elim (h.property.clear _ g.property.rightSpoke (lt_of_le_of_lt hl gr) lt)
    · exact he
    · exact False.elim (g.property.clear _ h.property.rightSpoke (lt_of_le_of_lt gl hr) gt)
  exact Subtype.ext (Prod.ext eq₁ eq₂)

theorem gap_begins {x : V m} (hx : Spoke s x) (hr : x.val < m+3) :
    ∃ g : Gap s, g.val.1 = x := by
  obtain ⟨g,hl,hu⟩ := gap_around s hx.1 hr
  refine ⟨g, hl.eq_of_not_lt (fun h => g.property.clear _ hx h hu)⟩

theorem gap_ends {x : V m} (hx : Spoke s x) (hl : 2 < x.val) :
    ∃ g : Gap s, g.val.2 = x := by
  let k : V m := ⟨x.val-1, by have := x.isLt; omega⟩
  have hk : k.val = x.val-1 := rfl
  obtain ⟨g,h₁,h₂⟩ := gap_around s (k := k) (by omega) (by have := x.isLt; omega)
  have hge : x ≤ g.val.2 := by change k.val < g.val.2.val at h₂; change x.val ≤ _; omega
  refine ⟨g, (hge.eq_of_not_lt ?_).symm⟩
  intro h
  exact g.property.clear _ hx (lt_of_le_of_lt h₁ (show k.val < x.val by omega)) h

theorem spoke_iff {x : V m} :
    Spoke s x ↔ x = firstPath m ∨ x = last m ∨ ∃ i ∈ s, x = chordEnd i := by
  constructor
  · rintro ⟨hx,_,H|H|H|H|H|H|H|H⟩
    · have hh : (1 : ℕ) = 0 := congrArg Fin.val H
      omega
    · have hh : x.val=0 := congrArg Fin.val H
      omega
    · left
      apply Fin.ext
      have e : (1:ℕ) + 1 = x.val := H.2
      exact e.symm
    · have hh : x.val+1=1 := H.2
      omega
    · exact Or.inr (Or.inl H.2)
    · have hh : x.val=1 := congrArg Fin.val H.1
      omega
    · exact Or.inr (Or.inr H.2)
    · have hh : x.val=1 := congrArg Fin.val H.1
      omega
  · rintro (rfl|rfl|⟨i,hi,rfl⟩)
    · exact spoke_first s
    · exact spoke_last s
    · exact ⟨by change 2 ≤ i.val+3; omega, (adj_root_chordEnd s i).mpr hi⟩

private abbrev Start (s : Finset (Fin m)) := {v : V m // Spoke s v ∧ v.val < m+3}

private noncomputable def whereStarts : Gap s ≃ Start s :=
  Equiv.ofBijective
    (fun g => ⟨g.val.1, g.property.leftSpoke, by
      have h : g.val.1.val < g.val.2.val := g.property.lt
      have := g.val.2.isLt
      omega⟩) ⟨by
      intro g h he
      have eq : g.val.1 = h.val.1 := congrArg Subtype.val he
      exact gap_unique s (k := g.val.1) le_rfl g.property.lt eq.symm.le (eq ▸ h.property.lt), by
      intro x
      obtain ⟨g,hg⟩ := gap_begins s x.property.1 x.property.2
      exact ⟨g,Subtype.ext hg⟩⟩

private noncomputable def countStarts : (Unit ⊕ s) ≃ Start s := by
  let f : Unit ⊕ s → Start s
    | .inl () => ⟨firstPath m,spoke_first s,by change 2 < m+3; omega⟩
    | .inr i => ⟨chordEnd i.val, (spoke_iff s).mpr (Or.inr (Or.inr ⟨i.val,i.property,rfl⟩)),
        by change i.val.val+3 < m+3; omega⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have he := congrArg (fun z : Start s => z.val.val) h
    rcases i with ⟨⟩|i <;> rcases j with ⟨⟩|j <;> simp only [f,firstPath,chordEnd] at he
    all_goals first | rfl | omega | exact congrArg Sum.inr (Subtype.ext (Fin.ext (by omega)))
  · intro x
    rcases (spoke_iff s).mp x.property.1 with h|h|⟨i,hi,h⟩
    · exact ⟨.inl (),Subtype.ext h.symm⟩
    · have h' : x.val.val = m+3 := congrArg Fin.val h
      have := x.property.2
      omega
    · exact ⟨.inr ⟨i,hi⟩,Subtype.ext h.symm⟩

theorem gap_card : Nat.card (Gap s) = s.card + 1 := by
  rw [Nat.card_congr (whereStarts s), ← Nat.card_congr (countStarts s)]
  simp [Nat.card_eq_fintype_card, Nat.add_comm]

end Mo309570.WheelFan

end

section

namespace Mo309570.WheelFan
variable {m : ℕ} (s : Finset (Fin m))

def advance (p : V m × V m) : V m × V m :=
  (p.2, ((orders m s).listing p.2).formPerm p.1)

theorem advance_dart (d : (graph m s).Dart) :
    ((rotation m s).nextFaceDart d).toProd = advance s d.toProd := rfl

/-- A finite closed word of oriented edges, with its first dart specified. -/
structure FaceWord where
  start : (graph m s).Dart
  span : ℕ
  boundary : ℕ → V m × V m
  initial : boundary 0 = start.toProd
  step : ∀ j, j < span → advance s (boundary j) = boundary (j+1)
  close : advance s (boundary span) = boundary 0

theorem FaceWord.sameCycle_iff (w : FaceWord s) (d : (graph m s).Dart) :
    ((rotation m s).nextFaceDart).SameCycle w.start d ↔
      ∃ j ≤ w.span, d.toProd = w.boundary j := by
  let p : Equiv.Perm (graph m s).Dart := (rotation m s).nextFaceDart
  change p.SameCycle w.start d ↔ _
  have move (k : ℕ) : ((p ^ (k+1)) w.start).toProd = advance s (((p^k) w.start).toProd) := by
    rw [pow_succ']
    rfl
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    have iter (n : ℕ) : ∃ j ≤ w.span, (((p^n) w.start)).toProd = w.boundary j := by
      induction n with
      | zero => exact ⟨0,Nat.zero_le _,w.initial.symm⟩
      | succ n ih =>
          obtain ⟨j,hj,he⟩ := ih
          rw [move,he]
          rcases hj.lt_or_eq with hl|rfl
          · exact ⟨j+1,hl,w.step _ hl⟩
          · exact ⟨0,Nat.zero_le _,w.close⟩
    simpa only [hk] using iter k
  · rintro ⟨j,hj,he⟩
    have iter (n : ℕ) (hn : n ≤ w.span) : ((p^n) w.start).toProd = w.boundary n := by
      induction n with
      | zero => exact w.initial.symm
      | succ n ih => rw [move,ih (by omega),w.step _ (by omega)]
    exact ⟨(j : ℤ), by rw [zpow_natCast]; exact SimpleGraph.Dart.ext _ _ ((iter j hj).trans he.symm)⟩

abbrev Rim (m : ℕ) := {v : V m // 0 < v.val}

def upperWord (v : Rim m) : FaceWord s where
  start := ⟨(hub m,v.val),(adj_hub_pos s).mpr v.property⟩
  span := 2
  boundary
    | 0 => (hub m,v.val)
    | 1 => (v.val,rimPrev v.val)
    | _ => (rimPrev v.val,hub m)
  initial := rfl
  step j hj := by
    obtain hh := upper_turns s v.property
    match j with
    | 0 => exact Prod.ext rfl hh.1
    | 1 => exact Prod.ext rfl hh.2.1
    | k+2 => omega
  close := Prod.ext rfl (upper_turns s v.property).2.2

end Mo309570.WheelFan

end

section

namespace Mo309570.WheelFan

variable {m : ℕ} {s : Finset (Fin m)}

def gapSize (g : Gap s) : ℕ := g.val.2.val - g.val.1.val

theorem gap_size_pos (g : Gap s) : 0 < gapSize g := by
  have h : g.val.1.val < g.val.2.val := g.property.lt
  unfold gapSize
  omega

def shifted (l : V m) (k : ℕ) : V m :=
  ⟨min (l.val+k) (m+3),by omega⟩

theorem shifted_val (g : Gap s) {k : ℕ} (hk : k ≤ gapSize g) :
    (shifted g.val.1 k).val = g.val.1.val+k := by
  have hz := g.val.2.isLt
  have hl : g.val.1.val < g.val.2.val := g.property.lt
  change k ≤ _ - _ at hk
  change min _ _ = _
  omega

theorem shifted_size (g : Gap s) : shifted g.val.1 (gapSize g) = g.val.2 := by
  apply Fin.ext
  rw [shifted_val g le_rfl]
  have hl : g.val.1.val < g.val.2.val := g.property.lt
  unfold gapSize
  omega

def lowerBoundary (g : Gap s) : ℕ → V m × V m
  | 0 => (root m,g.val.1)
  | k+1 => if k < gapSize g then (shifted g.val.1 k, shifted g.val.1 (k+1))
      else (g.val.2,root m)

private theorem path_advance {x y : V m} (hx : 2 ≤ x.val) (hxy : x.val+1 = y.val) :
    advance s (x,y) = (y, if (graph m s).Adj y (root m) then root m else toRight y) := by
  have h : toLeft y = x := Fin.ext (by change max (y.val-1) 2 = _; omega)
  exact Prod.ext rfl (h ▸ (path_turns s (v := y) (by omega)).2.2.1 (by omega))

private theorem lower_step (g : Gap s) (j : ℕ) (hj : j < gapSize g + 1) :
    advance s (lowerBoundary g j) = lowerBoundary g (j+1) := by
  have pos := gap_size_pos g
  have gl : 2 ≤ g.val.1.val := g.property.leftSpoke.1
  have hz := g.val.2.isLt
  have hd : g.val.1.val + gapSize g = g.val.2.val := by
    have ht : g.val.1.val < g.val.2.val := g.property.lt
    unfold gapSize
    omega
  cases j with
  | zero =>
      rw [lowerBoundary,lowerBoundary,if_pos pos]
      apply Prod.ext
      · apply Fin.ext
        rw [shifted_val g (Nat.zero_le _)]
        simp [advance]
      · change ((orders m s).listing g.val.1).formPerm (root m) = _
        rw [(path_turns s gl).2.2.2 g.property.leftSpoke.2.symm, if_pos (by omega)]
        rfl
  | succ k =>
      have klt : k < gapSize g := by omega
      have h₁ := shifted_val g (k := k) (by omega)
      have h₂ := shifted_val g (k := k+1) (by omega)
      rw [lowerBoundary, if_pos klt, path_advance (by omega) (by omega), lowerBoundary]
      by_cases short : k+1 < gapSize g
      · rw [if_pos short]
        have hbad : ¬(graph m s).Adj (shifted g.val.1 (k+1)) (root m) := by
          intro H
          apply g.property.clear _ ⟨by omega,H.symm⟩
          · change g.val.1.val < _
            omega
          · change _ < g.val.2.val
            omega
        rw [if_neg hbad]
        congr 1
        apply Fin.ext
        rw [shifted_val g (by omega)]
        change min (_+1) (m+3) = _
        omega
      · rw [if_neg short]
        have he : k+1 = gapSize g := by omega
        rw [he, shifted_size, if_pos g.property.rightSpoke.2.symm]

private theorem lower_close (g : Gap s) :
    advance s (lowerBoundary g (gapSize g+1)) = lowerBoundary g 0 := by
  simp only [lowerBoundary, lt_self_iff_false, if_false]
  change (root m, ((orders m s).listing (root m)).formPerm g.val.2) = (root m,g.val.1)
  congr 1
  apply turn_root_next s g.property.leftSpoke.2 g.property.rightSpoke.2 g.property.lt
  intro z hz hl hr
  apply g.property.clear z ⟨?_,hz⟩ hl hr
  have h := g.property.leftSpoke.1
  change g.val.1.val < z.val at hl
  omega

def lowerWord (g : Gap s) : FaceWord s where
  start := ⟨(root m,g.val.1), g.property.leftSpoke.2⟩
  span := gapSize g + 1
  boundary := lowerBoundary g
  initial := rfl
  step := lower_step g
  close := lower_close g

end Mo309570.WheelFan

end

section

namespace Mo309570.WheelFan

variable {m : ℕ} {s : Finset (Fin m)}

private theorem rimPrev_val_pos {v : V m} (hv : 0 < v.val) : 0 < (rimPrev v).val := by
  unfold rimPrev
  split
  · change 0 < m+3
    omega
  next h =>
    have h₁ : v.val ≠ 1 := fun e => h (Fin.ext e)
    change 0 < v.val-1
    omega

private theorem rimPrev_onto {x : V m} (hx : 0 < x.val) : ∃ v : Rim m, rimPrev v.val = x := by
  by_cases h : x.val = m+3
  · refine ⟨⟨root m, by change (0 : ℕ)<1; decide⟩, ?_⟩
    rw [rimPrev,if_pos rfl]
    exact Fin.ext h.symm
  · let u : V m := ⟨x.val+1,by have := x.isLt; omega⟩
    have hne : u ≠ root m := fun e => by
      have H : x.val+1=1 := congrArg Fin.val e
      omega
    refine ⟨⟨u, by change 0 < x.val+1; omega⟩, ?_⟩
    change rimPrev u = x
    rw [rimPrev,if_neg hne]
    apply Fin.ext
    change x.val+1-1 = x.val
    omega

abbrev FaceIndex (s : Finset (Fin m)) := (Rim m) ⊕ (Gap s)

def indexedWord : FaceIndex s → FaceWord s
  | .inl i => upperWord s i
  | .inr j => lowerWord j

private def Covers (p : V m × V m) : Prop :=
  ∃ i : FaceIndex s, ∃ k ≤ (indexedWord i).span, p = (indexedWord i).boundary k

private theorem upper_covered (v : Rim m) (k : ℕ) (hk : k ≤ 2) :
    Covers (s := s) ((upperWord s v).boundary k) :=
  ⟨.inl v,k,hk,rfl⟩

private theorem lower_covered (g : Gap s) (k : ℕ) (hk : k ≤ gapSize g + 1) :
    Covers (s := s) (lowerBoundary g k) :=
  ⟨.inr g,k,hk,rfl⟩

private theorem increasing_covered {x y : V m} (hx : 2 ≤ x.val) (hxy : x.val+1 = y.val) :
    Covers (s := s) (x,y) := by
  have ht := y.isLt
  obtain ⟨g,hl,hr⟩ := gap_around s (k := x) hx (by omega)
  change g.val.1.val ≤ x.val at hl
  change x.val < g.val.2.val at hr
  let j := x.val-g.val.1.val
  have hj : j < gapSize g := by unfold j gapSize; omega
  have eq₁ : shifted g.val.1 j = x := Fin.ext (by rw [shifted_val g (by omega)]; unfold j; omega)
  have eq₂ : shifted g.val.1 (j+1) = y := Fin.ext (by rw [shifted_val g (by omega)]; unfold j; omega)
  have h := lower_covered g (j+1) (by omega)
  simpa only [lowerBoundary,if_pos hj,eq₁,eq₂] using h

private theorem all_covered {x y : V m} (h : (graph m s).Adj x y) :
    Covers (s := s) (x,y) := by
  by_cases hx₀ : x = hub m
  · subst x
    exact upper_covered ⟨y,(adj_hub_pos s).mp h⟩ 0 (by decide)
  by_cases hy₀ : y = hub m
  · subst y
    obtain ⟨v,hv⟩ := rimPrev_onto ((adj_hub_pos s).mp h.symm)
    rw [← hv]
    exact upper_covered v 2 le_rfl
  have hxp : 0 < x.val := Nat.pos_of_ne_zero (fun he => hx₀ (Fin.ext he))
  have hyp : 0 < y.val := Nat.pos_of_ne_zero (fun he => hy₀ (Fin.ext he))
  by_cases hx₁ : x = root m
  · subst x
    have hy₁ : y.val ≠ 1 := fun he => h.ne (Fin.ext he.symm)
    have hy : Spoke s y := ⟨by omega,h⟩
    by_cases hl : y = last m
    · subst y
      have e : rimPrev (root m) = last m := by simp [rimPrev]
      rw [← e]
      exact upper_covered ⟨root m,by change (0 : ℕ)<1; decide⟩ 1 (by decide)
    · have hylt : y.val < m+3 := by
        have hne : y.val ≠ m+3 := fun he => hl (Fin.ext he)
        have hz := y.isLt
        omega
      obtain ⟨g,hg⟩ := gap_begins s hy hylt
      rw [← hg]
      exact lower_covered g 0 (Nat.zero_le _)
  have hxn : x.val ≠ 1 := fun he => hx₁ (Fin.ext he)
  have hx : 2 ≤ x.val := by omega
  by_cases hy₁ : y = root m
  · subst y
    have hs : Spoke s x := ⟨hx,h.symm⟩
    by_cases hf : x = firstPath m
    · have hp : rimPrev x = root m := by
        rw [rimPrev,if_neg hx₁]
        exact Fin.ext (by change x.val - 1 = 1; rw [hf]; rfl)
      rw [← hp]
      exact upper_covered ⟨x,hxp⟩ 1 (by decide)
    · have hgt : 2 < x.val := by
        have hne : x.val ≠ 2 := fun he => hf (Fin.ext he)
        omega
      obtain ⟨g,hg⟩ := gap_ends s hs hgt
      have hh := lower_covered g (gapSize g+1) le_rfl
      simpa only [lowerBoundary,lt_self_iff_false,if_false,hg] using hh
  have hstep : x.val+1 = y.val ∨ y.val+1 = x.val := by
    rcases h.2 with hh|hh|hh|hh|hh|hh|hh|hh
    · contradiction
    · contradiction
    · exact Or.inl hh.2
    · exact Or.inr hh.2
    · exact False.elim (hx₁ hh.1)
    · exact False.elim (hy₁ hh.1)
    · exact False.elim (hx₁ hh.1)
    · exact False.elim (hy₁ hh.1)
  rcases hstep with inc|dec
  · exact increasing_covered hx inc
  · have hp : rimPrev x = y := by
      rw [rimPrev,if_neg hx₁]
      apply Fin.ext
      change x.val-1 = y.val
      omega
    rw [← hp]
    exact upper_covered ⟨x,hxp⟩ 1 (by decide)

private theorem upper_separate {v w : Rim m}
    (h : ((rotation m s).nextFaceDart).SameCycle (upperWord s v).start (upperWord s w).start) :
    v = w := by
  obtain ⟨k,_,eq⟩ := ((upperWord s v).sameCycle_iff s _).mp h
  have h₁ := congrArg (fun p : V m × V m => p.1.val) eq
  have h₂ := congrArg Prod.snd eq
  cases k with
  | zero => exact Subtype.ext h₂.symm
  | succ k =>
      cases k with
      | zero =>
          change 0 = v.val.val at h₁
          have := v.property
          omega
      | succ k =>
          change 0 = (rimPrev v.val).val at h₁
          have := rimPrev_val_pos v.property
          omega

private theorem lower_mark {g : Gap s} {k : ℕ} {source : V m}
    (hv : source.val ≤ 1) (eq : source = (lowerBoundary g k).1) :
    k = 0 ∧ source = root m := by
  cases k with
  | zero => exact ⟨rfl,eq⟩
  | succ k =>
      have he := congrArg Fin.val eq
      have hl := g.property.leftSpoke.1
      have hr := g.property.rightSpoke.1
      by_cases h : k < gapSize g
      · simp only [lowerBoundary, if_pos h, shifted_val g (Nat.le_of_lt h)] at he
        omega
      · simp only [lowerBoundary, if_neg h] at he
        omega

private theorem lower_separate {g h : Gap s}
    (hh : ((rotation m s).nextFaceDart).SameCycle (lowerWord g).start (lowerWord h).start) :
    g = h := by
  obtain ⟨k,_,eq⟩ := ((lowerWord g).sameCycle_iff s _).mp hh
  obtain ⟨rfl,_⟩ := lower_mark (source := root m) (g := g) (k := k) le_rfl (congrArg Prod.fst eq)
  have he : h.val.1 = g.val.1 := congrArg Prod.snd eq
  exact gap_unique s (k := g.val.1) le_rfl g.property.lt he.le (he ▸ h.property.lt)

private theorem no_mixed {g : Gap s} {v : Rim m}
    (h : ((rotation m s).nextFaceDart).SameCycle (lowerWord g).start (upperWord s v).start) : False := by
  obtain ⟨k,_,eq⟩ := ((lowerWord g).sameCycle_iff s _).mp h
  have he := (lower_mark (source := hub m) (g := g) (k := k) (by change (0:ℕ) ≤ 1; decide)
    (congrArg Prod.fst eq)).2
  have ff : (0:ℕ) = 1 := congrArg Fin.val he
  omega

private def markFace (s : Finset (Fin m)) (i : FaceIndex s) : (rotation m s).Face :=
  Quotient.mk _ (indexedWord i).start

private theorem marks_bijective (s : Finset (Fin m)) : Function.Bijective (markFace s) := by
  constructor
  · intro i j he
    have hh : ((rotation m s).nextFaceDart).SameCycle (indexedWord i).start (indexedWord j).start :=
      Quotient.exact he
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (upper_separate hh)
    · exact False.elim (no_mixed hh.symm)
    · exact False.elim (no_mixed hh)
    · exact congrArg Sum.inr (lower_separate hh)
  · intro f
    induction f using Quotient.inductionOn with
    | _ d =>
        obtain ⟨i,k,hk,he⟩ := all_covered (s := s) d.adj
        exact ⟨i, Quotient.sound (((indexedWord i).sameCycle_iff s _).mpr ⟨k,hk,he⟩)⟩

private def rimEquiv (m : ℕ) : Fin (m+3) ≃ Rim m where
  toFun i := ⟨⟨i.val+1,by omega⟩,by change 0 < i.val+1; omega⟩
  invFun v := ⟨v.val.val-1,by have := v.val.isLt; omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv v := Subtype.ext (Fin.ext (by have := v.property; change v.val.val-1+1 = _; omega))

theorem face_card (s : Finset (Fin m)) :
    Nat.card (rotation m s).Face = m + 4 + s.card := by
  rw [← Nat.card_congr (Equiv.ofBijective (markFace s) (marks_bijective s))]
  change Nat.card (Rim m ⊕ Gap s) = _
  rw [Nat.card_sum, gap_card, ← Nat.card_congr (rimEquiv m)]
  simp
  omega

/-- The explicit rotation of every wheel with an arbitrary fan is spherical. -/
theorem sphere (s : Finset (Fin m)) : (rotation m s).Sphere := by
  refine ⟨rotation_threeConnected m s, ?_⟩
  change m+4 + Nat.card (rotation m s).Face = Nat.card (graph m s).edgeSet + 2
  rw [face_card,edge_card]
  omega

end Mo309570.WheelFan

end

section

namespace Mo309570.WheelFan

def markedPathStart (m : ℕ) : V m := ⟨2, by omega⟩

theorem adj_path_iff {m : ℕ} {s : Finset (Fin m)} {x y : V m}
    (hx : 2 ≤ x.val) (hy : 2 ≤ y.val) :
    (graph m s).Adj x y ↔ x.val + 1 = y.val ∨ y.val + 1 = x.val := by
  have nonhub (v : V m) (hv : 2 ≤ v.val) : v ≠ hub m := by
    intro he
    have hn := congrArg Fin.val he
    change v.val = 0 at hn
    omega
  have nonroot (v : V m) (hv : 2 ≤ v.val) : v ≠ root m := by
    intro he
    have hn := congrArg Fin.val he
    change v.val = 1 at hn
    omega
  change (x ≠ y ∧ (x = hub m ∨ y = hub m ∨
    (0 < x.val ∧ x.val + 1 = y.val) ∨ (0 < y.val ∧ y.val + 1 = x.val) ∨
    (x = root m ∧ y = last m) ∨ (y = root m ∧ x = last m) ∨
    (x = root m ∧ ∃ i ∈ s, y = chordEnd i) ∨
    (y = root m ∧ ∃ i ∈ s, x = chordEnd i))) ↔ _
  simp only [nonhub x hx, nonhub y hy, nonroot x hx, nonroot y hy,
    false_and, false_or, or_false, true_and,
    show 0 < x.val by omega, show 0 < y.val by omega]
  exact ⟨And.right, fun hs => ⟨fun e => by subst y; omega, hs⟩⟩

theorem image_path {m : ℕ} {s t : Finset (Fin m)} (e : graph m s ≃g graph m t)
    (eh : e (hub m) = hub m) (er : e (root m) = root m) {v : V m} (hv : 2 ≤ v.val) :
    2 ≤ (e v).val := by
  by_contra! hn
  have hp : (e v).val = 0 ∨ (e v).val = 1 := by omega
  rcases hp with hh | hr
  · have h := e.injective ((Fin.ext hh).trans eh.symm)
    rw [h] at hv
    change 2 ≤ (0 : ℕ) at hv
    omega
  · have h := e.injective ((Fin.ext hr).trans er.symm)
    rw [h] at hv
    change 2 ≤ (1 : ℕ) at hv
    omega

private theorem path_neighbor_of_first {m : ℕ} {s : Finset (Fin m)} {w : V m}
    (hw : 2 ≤ w.val) (h : (graph m s).Adj (markedPathStart m) w) : w.val = 3 := by
  have ha := (adj_path_iff (show 2 ≤ (markedPathStart m).val by change 2 ≤ (2 : ℕ); omega) hw).mp h
  change 2 + 1 = w.val ∨ w.val + 1 = 2 at ha
  omega

/-- After fixing the two hubs, an isomorphism sends the first path vertex to one of the two ends. -/
theorem image_first_path {m : ℕ} {s t : Finset (Fin m)} (e : graph m s ≃g graph m t)
    (eh : e (hub m) = hub m) (er : e (root m) = root m) :
    e (markedPathStart m) = markedPathStart m ∨ e (markedPathStart m) = last m := by
  let v := e (markedPathStart m)
  have hv : 2 ≤ v.val := image_path e eh er (v := markedPathStart m) (by change 2 ≤ (2 : ℕ); omega)
  by_cases hlo : v.val = 2
  · exact Or.inl (Fin.ext hlo)
  by_cases hhi : v.val = m + 3
  · exact Or.inr (Fin.ext hhi)
  have hvb := v.isLt
  let p : V m := ⟨v.val - 1, by omega⟩
  let q : V m := ⟨v.val + 1, by omega⟩
  have hp : 2 ≤ p.val := by dsimp [p]; omega
  have hq : 2 ≤ q.val := by dsimp [q]; omega
  have hAdjp : (graph m t).Adj v p :=
    (adj_path_iff hv hp).2 (Or.inr (by dsimp [p]; omega))
  have hAdjq : (graph m t).Adj v q :=
    (adj_path_iff hv hq).2 (Or.inl rfl)
  have eh' : e.symm (hub m) = hub m := by
    simpa only [RelIso.symm_apply_apply] using congrArg e.symm eh.symm
  have er' : e.symm (root m) = root m := by
    simpa only [RelIso.symm_apply_apply] using congrArg e.symm er.symm
  have hPreP : (graph m s).Adj (markedPathStart m) (e.symm p) := by
    simpa only [v, RelIso.symm_apply_apply] using e.symm.map_adj_iff.mpr hAdjp
  have hPreQ : (graph m s).Adj (markedPathStart m) (e.symm q) := by
    simpa only [v, RelIso.symm_apply_apply] using e.symm.map_adj_iff.mpr hAdjq
  have hP := path_neighbor_of_first (image_path e.symm eh' er' hp) hPreP
  have hQ := path_neighbor_of_first (image_path e.symm eh' er' hq) hPreQ
  have hEq := e.symm.injective (Fin.ext (hP.trans hQ.symm))
  have hVals := congrArg Fin.val hEq
  dsimp [p, q] at hVals
  omega

/-- The two hubs and the first path vertex determine the labels throughout the path. -/
theorem eq_of_preserves_marks {m : ℕ} {s t : Finset (Fin m)} (e : graph m s ≃g graph m t)
    (eh : e (hub m) = hub m) (er : e (root m) = root m)
    (ef : e (markedPathStart m) = markedPathStart m) : s = t := by
  have hfix : ∀ k : ℕ, ∀ x : V m, x.val = k → 2 ≤ k → e x = x := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hx h₂
      by_cases he : k = 2
      · have h : x = markedPathStart m := Fin.ext (hx.trans he)
        simpa only [h] using ef
      have hx₂ : 2 ≤ x.val := hx.symm ▸ h₂
      have hk := x.isLt
      let u : V m := ⟨k - 1, by omega⟩
      have hu₂ : 2 ≤ u.val := by dsimp [u]; omega
      have hu : e u = u := ih u.val (by dsimp [u]; omega) u rfl hu₂
      have hadd : u.val + 1 = x.val := by dsimp [u]; omega
      have hAdj : (graph m s).Adj u x := (adj_path_iff hu₂ hx₂).2 (Or.inl hadd)
      have hE : (graph m t).Adj u (e x) := by
        simpa only [hu] using e.map_adj_iff.mpr hAdj
      have hxE : 2 ≤ (e x).val := image_path e eh er hx₂
      rcases (adj_path_iff hu₂ hxE).mp hE with hnext | hprev
      · exact Fin.ext (hnext.symm.trans hadd)
      · let z := e x
        have hz : z.val < k := by change (e x).val < k; omega
        have h₀ : e z = z := ih z.val hz z rfl hxE
        have heq : x = z := e.injective h₀.symm
        have hv := congrArg Fin.val heq
        omega
  ext i
  have hi : e (chordEnd i) = chordEnd i :=
    hfix (chordEnd i).val (chordEnd i) rfl (by change 2 ≤ i.val + 3; omega)
  rw [← adj_root_chordEnd s i, ← adj_root_chordEnd t i]
  have h := e.map_adj_iff (v := root m) (w := chordEnd i)
  rw [er, hi] at h
  exact h.symm

end Mo309570.WheelFan

end

section

open scoped BigOperators

namespace Mo309570

private theorem card_eq_sum_fibers {A B : Type*} [Finite A] [Fintype B] (f : A → B) :
    Nat.card A = ∑ b : B, Nat.card {a : A // f a = b} := by
  rw [← Nat.card_sigma]
  apply Nat.card_congr
  exact {
    toFun := fun a => ⟨f a, a, rfl⟩
    invFun := fun a => a.2.1
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨b, a, h⟩
      subst b
      rfl
  }

namespace WheelFan

/-- Graph isomorphism constrains each fiber of the wheel family, independently of its target. -/
theorem family_fiber_le (m : ℕ) {C : Type*} (f : Finset (Fin m) → C)
    (hop : ∀ s t : Finset (Fin m), f s = f t → Nonempty (graph m s ≃g graph m t))
    (c : C) : Nat.card {s : Finset (Fin m) // f s = c} ≤ 2 * (m + 4) * (m + 3) := by
  classical
  let Fiber := {s : Finset (Fin m) // f s = c}
  by_cases h₀ : Nonempty Fiber
  · let r₀ : Fiber := Classical.choice h₀
    let e (s : Fiber) : graph m s.val ≃g graph m r₀.val :=
      Classical.choice (hop s.val r₀.val (s.property.trans r₀.property.symm))
    let pairs := (Finset.univ : Finset (V m)).offDiag
    have hne : hub m ≠ root m := by
      intro h
      have hp := congrArg Fin.val h
      change (0 : ℕ) = 1 at hp
      omega
    let mark (s : Fiber) : ↥pairs :=
      ⟨((e s) (hub m), (e s) (root m)),
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
          fun he => hne ((e s).injective he)⟩⟩
    have hs (p : ↥pairs) : Nat.card {s : Fiber // mark s = p} ≤ 2 := by
      let Slot := {s : Fiber // mark s = p}
      by_cases hp : Nonempty Slot
      · let r : Slot := Classical.choice hp
        let between (s t : Slot) : graph m s.val.val ≃g graph m t.val.val :=
          RelIso.trans (e s.val) (e t.val).symm
        have hpair (s t : Slot) : ((e s.val) (hub m), (e s.val) (root m)) =
            ((e t.val) (hub m), (e t.val) (root m)) :=
          congrArg Subtype.val (s.property.trans t.property.symm)
        have hh (s t : Slot) : between s t (hub m) = hub m := by
          change (e t.val).symm ((e s.val) (hub m)) = _
          have hv : (e s.val) (hub m) = (e t.val) (hub m) := congrArg Prod.fst (hpair s t)
          rw [hv]
          simp
        have hr (s t : Slot) : between s t (root m) = root m := by
          change (e t.val).symm ((e s.val) (root m)) = _
          have hv : (e s.val) (root m) = (e t.val) (root m) := congrArg Prod.snd (hpair s t)
          rw [hv]
          simp
        let terminal : Finset (V m) := {markedPathStart m, last m}
        let position (s : Slot) : ↥terminal :=
          ⟨between s r (markedPathStart m), by
            simpa only [terminal, Finset.mem_insert, Finset.mem_singleton] using
              image_first_path (between s r) (hh s r) (hr s r)⟩
        have hi : Function.Injective position := by
          intro s t h
          have he : (e s.val) (markedPathStart m) = (e t.val) (markedPathStart m) :=
            (e r.val).symm.injective (congrArg Subtype.val h)
          have hf : between s t (markedPathStart m) = markedPathStart m := by
            change (e t.val).symm ((e s.val) (markedPathStart m)) = _
            rw [he]
            simp
          apply Subtype.ext
          apply Subtype.ext
          exact eq_of_preserves_marks (between s t) (hh s t) (hr s t) hf
        have hterminal : Nat.card ↥terminal ≤ 2 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]
          have hd : markedPathStart m ≠ last m := by
            intro he
            have hv := congrArg Fin.val he
            change (2 : ℕ) = m + 3 at hv
            omega
          simp [terminal, hd]
        exact (Nat.card_le_card_of_injective position hi).trans hterminal
      · let _ : IsEmpty Slot := not_nonempty_iff.mp hp
        change Nat.card Slot ≤ _
        rw [Nat.card_of_isEmpty]
        omega
    have hpair : Fintype.card ↥pairs = (m + 4) * (m + 3) := by
      rw [Fintype.card_coe]
      change (Finset.univ : Finset (V m)).offDiag.card = _
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      simpa only [Nat.mul_one, show (m + 4) - 1 = m + 3 by omega] using
        (Nat.mul_sub_left_distrib (m + 4) (m + 4) 1).symm
    change Nat.card Fiber ≤ _
    calc
      _ = ∑ p : ↥pairs, Nat.card {s : Fiber // mark s = p} := card_eq_sum_fibers mark
      _ ≤ ∑ _ : ↥pairs, (2 : ℕ) := Finset.sum_le_sum (fun p _ => hs p)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, hpair, Nat.nsmul_eq_mul]
        ac_rfl
  · let _ : IsEmpty Fiber := not_nonempty_iff.mp h₀
    change Nat.card Fiber ≤ _
    rw [Nat.card_of_isEmpty]
    omega

theorem family_exponential_lower_bound (m : ℕ) {C : Type*} [Finite C] (f : Finset (Fin m) → C)
    (hop : ∀ s t : Finset (Fin m), f s = f t → Nonempty (graph m s ≃g graph m t)) :
    2 ^ m ≤ 2 * (m + 4) * (m + 3) * Nat.card C := by
  classical
  let _ : Fintype C := Fintype.ofFinite _
  calc
    2 ^ m = Nat.card (Finset (Fin m)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
    _ = ∑ c : C, Nat.card {s : Finset (Fin m) // f s = c} := card_eq_sum_fibers f
    _ ≤ ∑ _ : C, 2 * (m + 4) * (m + 3) :=
      Finset.sum_le_sum (fun c _ => family_fiber_le m f hop c)
    _ = _ := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

end WheelFan

/-- Count the classes whose entire degree-pair fiber has at most K elements. -/
noncomputable def fiberCountFor {C D : Type*} (signature : C → D) (K : ℕ) : ℕ :=
  Nat.card {g : C // Nat.card {h : C // signature h = signature g} ≤ K}

theorem fiberCountFor_le {C : Type*} [Finite C] {n : ℕ}
    (sig : C → DegreeMultisets (6 * n) × DegreeMultisets (6 * n)) (K : ℕ) :
    fiberCountFor sig K ≤ (6 * n + 1) ^ (4 * Nat.sqrt (6 * n)) * K := by
  classical
  let _ : Fintype (C) := Fintype.ofFinite _
  let _ : Fintype (DegreeMultisets (6 * n) × DegreeMultisets (6 * n)) := Fintype.ofFinite _
  let _ : DecidableEq (DegreeMultisets (6 * n) × DegreeMultisets (6 * n)) := Classical.decEq _
  have hcount (g : C) : Nat.card {h : C // sig h = sig g} =
      (Finset.univ.filter (fun h : C => sig h = sig g)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard : (Finset.univ.image (sig)).card ≤
        Nat.card (DegreeMultisets (6 * n) × DegreeMultisets (6 * n)) := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have hsig := degreePairs_card_le (Nat.lt_succ_sqrt' (6 * n))
  unfold fiberCountFor
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [hcount]
  exact (smallFiber_card_le (sig) K).trans
    (Nat.mul_le_mul_right K (hcard.trans hsig))

end Mo309570

end

section

open Filter Asymptotics
open scoped Topology

namespace Mo309570

/-- The share of all equally likely classes whose complete signature has at most K realizations. -/
noncomputable def shareFor (C : ℕ → Type*)
    (sig : ∀ n, C n → DegreeMultisets (6 * n) × DegreeMultisets (6 * n))
    (n K : ℕ) : ℝ :=
  (fiberCountFor (sig n) K : ℝ) / (Nat.card (C n) : ℝ)

private noncomputable def rarityFactor (n : ℕ) : ℝ :=
  16 * (2 * (n : ℝ) * ((n : ℝ) - 1)) *
    (6 * (n : ℝ) + 1) ^ (4 * Nat.sqrt (6 * n))

private theorem growth_bound (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, rarityFactor n ≤ Real.exp (eps * (n : ℝ)) := by
  have hlog : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => Real.sqrt x) := by
    simpa only [← Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (show 0 < (1 / 2 : ℝ) by norm_num))
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hxT : Tendsto (fun n : ℕ => 6 * (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono' _ (Eventually.of_forall fun n => by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      linarith) hnat
  filter_upwards [hxT.eventually (hlog.bound (show 0 < eps / 42 by positivity)),
    eventually_ge_atTop (1 : ℕ)] with n hL hn
  let x : ℝ := 6 * (n : ℝ) + 1
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hx : 0 < x := by linarith
  have hroot : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1
  have hcast : ((Nat.sqrt (6 * n) : ℕ) : ℝ) ≤ Real.sqrt x := by
    have hc : ((Nat.sqrt (6 * n) : ℕ) : ℝ) ^ 2 ≤ 6 * (n : ℝ) := by
      exact_mod_cast Nat.sqrt_le' (6 * n)
    exact (Real.le_sqrt (Nat.cast_nonneg _) hx.le).mpr (hc.trans (by dsimp [x]; linarith))
  have hlog' : Real.log x ≤ eps / 42 * Real.sqrt x := by
    change ‖Real.log x‖ ≤ eps / 42 * ‖Real.sqrt x‖ at hL
    exact (le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x)] using hL)
  have hcoeff : 16 * (2 * (n : ℝ) * ((n : ℝ) - 1)) ≤ x ^ 2 := by
    dsimp [x]
    nlinarith [sq_nonneg (n : ℝ)]
  have hE : (↑(4 * Nat.sqrt (6 * n) + 2) : ℝ) ≤ 6 * Real.sqrt x := by
    push_cast
    linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  calc
    rarityFactor n ≤ x ^ 2 * x ^ (4 * Nat.sqrt (6 * n)) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = x ^ (4 * Nat.sqrt (6 * n) + 2) := by
      rw [pow_add, mul_comm]
    _ = Real.exp ((↑(4 * Nat.sqrt (6 * n) + 2) : ℝ) * Real.log x) := by
      rw [Real.exp_nat_mul, Real.exp_log hx]
    _ ≤ Real.exp ((6 * Real.sqrt x) * (eps / 42 * Real.sqrt x)) :=
      Real.exp_le_exp.mpr (mul_le_mul hE hlog' hlog0 (by positivity))
    _ = Real.exp ((eps / 7) * x) := by
      congr 1
      calc
        _ = (eps / 7) * (Real.sqrt x) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hx.le]
    _ ≤ Real.exp (eps * (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (eps / 7) * (7 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by dsimp [x]; linarith) (by positivity)
        _ = _ := by ring

private theorem shareFor_le (C : ℕ → Type*) [∀ n, Finite (C n)]
    (sig : ∀ n, C n → DegreeMultisets (6 * n) × DegreeMultisets (6 * n))
    (hLower : ∀ m : ℕ, 2 ^ m ≤ 2 * (m + 4) * (m + 3) * Nat.card (C (m + 4)))
    {n K : ℕ} (hn : 4 ≤ n) :
    shareFor C sig n K ≤ rarityFactor n * (K : ℝ) / (2 : ℝ) ^ n := by
  have h₄ : n - 4 + 4 = n := by omega
  have h₃ : n - 4 + 3 = n - 1 := by omega
  have hbound := Nat.mul_le_mul (fiberCountFor_le (sig (n - 4 + 4)) K) (hLower (n - 4))
  rw [h₄, h₃] at hbound
  have hclass := hLower (n - 4)
  rw [h₄, h₃] at hclass
  have hncard : 0 < Nat.card (C n) := by
    by_contra! h
    have hz : Nat.card (C n) = 0 := by omega
    rw [hz, mul_zero] at hclass
    have hp : 0 < (2 : ℕ) ^ (n - 4) := by positivity
    omega
  have hcard : 0 < (Nat.card (C n) : ℝ) := by exact_mod_cast hncard
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    exact_mod_cast (Nat.cast_sub (show 1 ≤ n by omega) :
      ((n - 1 : ℕ) : ℝ) = (n : ℝ) - ((1 : ℕ) : ℝ))
  have hreal : (fiberCountFor (sig n) K : ℝ) * (2 : ℝ) ^ (n - 4) ≤
      ((6 * (n : ℝ) + 1) ^ (4 * Nat.sqrt (6 * n)) * (K : ℝ)) *
        (2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (Nat.card (C n) : ℝ)) := by
    exact_mod_cast hbound
  rw [hsub] at hreal
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 4) * 16 := by
    nth_rw 1 [← h₄]
    rw [pow_add]
    norm_num
  let a : ℝ := (6 * (n : ℝ) + 1) ^ (4 * Nat.sqrt (6 * n))
  let b : ℝ := 2 * (n : ℝ) * ((n : ℝ) - 1)
  change _ ≤ ((16 * b) * a) * (K : ℝ) / (2 : ℝ) ^ n
  rw [hpow]
  calc
    shareFor C sig n K ≤ ((a * (K : ℝ)) * b) / (2 : ℝ) ^ (n - 4) := by
      unfold shareFor
      apply (div_le_div_iff₀ hcard (by positivity)).mpr
      change (fiberCountFor (sig n) K : ℝ) * (2 : ℝ) ^ (n - 4) ≤
        (a * (K : ℝ)) * (b * (Nat.card (C n) : ℝ)) at hreal
      simpa only [mul_assoc] using hreal
    _ = _ := by
      field_simp [show (2 : ℝ) ^ (n - 4) ≠ 0 by positivity]

/-- An explicit exponential bound holds uniformly for every threshold K below exp(c n). -/
theorem rarity_at_exponential_threshold_for
    (C : ℕ → Type*) [∀ n, Finite (C n)]
    (sig : ∀ n, C n → DegreeMultisets (6 * n) × DegreeMultisets (6 * n))
    (hLower : ∀ m : ℕ, 2 ^ m ≤ 2 * (m + 4) * (m + 3) * Nat.card (C (m + 4)))
    (c : ℝ) (hc : c < Real.log 2) :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℕ, (K : ℝ) ≤ Real.exp (c * (n : ℝ)) →
      shareFor C sig n K ≤ Real.exp (-((Real.log 2 - c) / 2) * (n : ℝ)) := by
  let eps := (Real.log 2 - c) / 2
  have heps : 0 < eps := by dsimp [eps]; linarith
  filter_upwards [growth_bound eps heps, eventually_ge_atTop (4 : ℕ)] with n hb hn
  intro K hK
  have hD : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  calc
    shareFor C sig n K ≤ rarityFactor n * (K : ℝ) / (2 : ℝ) ^ n := shareFor_le C sig hLower hn
    _ ≤ Real.exp (eps * (n : ℝ)) * Real.exp (c * (n : ℝ)) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right
        (mul_le_mul hb hK (Nat.cast_nonneg _) (Real.exp_pos _).le) (by positivity)
    _ = _ := by
      rw [hD, ← Real.exp_add, ← Real.exp_sub]
      congr 1
      dsimp [eps]
      ring

/-- Take K to be the greatest natural number at most exp(c n). -/
theorem rarity_at_floor_for
    (C : ℕ → Type*) [∀ n, Finite (C n)]
    (sig : ∀ n, C n → DegreeMultisets (6 * n) × DegreeMultisets (6 * n))
    (hLower : ∀ m : ℕ, 2 ^ m ≤ 2 * (m + 4) * (m + 3) * Nat.card (C (m + 4)))
    (c : ℝ) (hc : c < Real.log 2) :
    ∀ᶠ n : ℕ in atTop, shareFor C sig n ⌊Real.exp (c * (n : ℝ))⌋₊ ≤
      Real.exp (-((Real.log 2 - c) / 2) * (n : ℝ)) :=
  (rarity_at_exponential_threshold_for C sig hLower c hc).mono fun _ h =>
    h _ (Nat.floor_le (Real.exp_pos _).le)
theorem uniqueness_for_tendsto_zero (C : ℕ → Type*) [∀ n, Finite (C n)]
    (sig : ∀ n, C n → DegreeMultisets (6 * n) × DegreeMultisets (6 * n))
    (hLower : ∀ m : ℕ, 2 ^ m ≤ 2 * (m + 4) * (m + 3) * Nat.card (C (m + 4))) :
    Tendsto (fun n : ℕ => shareFor C sig n 1) atTop (𝓝 0) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hneg : -((Real.log 2 - 0) / 2) < 0 := by linarith
  have hexp : Tendsto
      (fun n : ℕ => Real.exp (-((Real.log 2 - 0) / 2) * (n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hn.const_mul_atTop_of_neg hneg)
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hexp
  · unfold shareFor
    positivity
  · exact (rarity_at_exponential_threshold_for C sig hLower 0 hlog).mono
      fun _ h => h 1 (by simp)

end Mo309570

end

section

open Filter
open scoped Topology

namespace Mo309570

instance graphClassFinite (n : ℕ) : Finite (GraphClass n) := by
  exact Finite.of_surjective (Quotient.mk (graphMapSetoid n)) Quotient.exists_rep

theorem graphRepresentative_eq {n : ℕ} (g : GraphClass n) :
    Quotient.mk (graphMapSetoid n) (graphRepresentative g) = g :=
  Classical.choose_spec (Quotient.exists_rep g)

noncomputable def graphBoundedSignature (n : ℕ) (g : GraphClass n) :
    DegreeMultisets (6 * n) × DegreeMultisets (6 * n) :=
  (graphRepresentative g).val.boundedSignature (graphRepresentative g).property

theorem graphDegreeData_eq_iff {n : ℕ} (g h : GraphClass n) :
    graphDegreeData g = graphDegreeData h ↔ graphBoundedSignature n g = graphBoundedSignature n h := by
  constructor
  · intro hEq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hEq)) (Subtype.ext (congrArg Prod.snd hEq))
  · intro hEq
    exact Prod.ext (congrArg (fun v => v.1.val) hEq) (congrArg (fun v => v.2.val) hEq)

theorem graphRarityShare_eq (n K : ℕ) :
    graphRarityShare n K = shareFor GraphClass graphBoundedSignature n K := by
  have hCard (g : GraphClass n) :
      Nat.card {h : GraphClass n // graphDegreeData h = graphDegreeData g} =
        Nat.card {h : GraphClass n // graphBoundedSignature n h = graphBoundedSignature n g} := by
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun h => graphDegreeData_eq_iff h g)
  have hNum : Nat.card {g : GraphClass n //
      Nat.card {h : GraphClass n // graphDegreeData h = graphDegreeData g} ≤ K} =
      fiberCountFor (graphBoundedSignature n) K := by
    unfold fiberCountFor
    apply Nat.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro g
    simpa only [Equiv.refl_apply] using (show
      Nat.card {h : GraphClass n // graphDegreeData h = graphDegreeData g} ≤ K ↔
      Nat.card {h : GraphClass n // graphBoundedSignature n h = graphBoundedSignature n g} ≤ K
      from by rw [hCard g])
  simpa only [graphRarityShare, shareFor] using
    congrArg (fun j : ℕ => (j : ℝ) / (Nat.card (GraphClass n) : ℝ)) hNum

theorem graphCard_lower_bound (m : ℕ) :
    2 ^ m ≤ 2 * (m + 4) * (m + 3) * Nat.card (GraphClass (m + 4)) :=
  WheelFan.family_exponential_lower_bound m
    (fun s => Quotient.mk (graphMapSetoid (m + 4)) ⟨WheelFan.rotation m s, WheelFan.sphere s⟩)
    (fun _ _ h => Quotient.exact h)

/-- Uniformly sampled unlabelled graphs rarely have only a small degree-pair fiber. -/
theorem graph_exponential_nonuniqueness (c : ℝ) (hc : c < Real.log 2) :
    ∀ᶠ n : ℕ in atTop, graphRarityShare n ⌊Real.exp (c * (n : ℝ))⌋₊ ≤
      Real.exp (-((Real.log 2 - c) / 2) * (n : ℝ)) :=
  (rarity_at_floor_for GraphClass graphBoundedSignature graphCard_lower_bound c hc).mono
    fun n hn => by rw [graphRarityShare_eq]; exact hn

theorem graph_uniqueness_tends_to_zero :
    Tendsto (fun n : ℕ => graphRarityShare n 1) atTop (𝓝 0) := by
  simpa only [graphRarityShare_eq] using
    uniqueness_for_tendsto_zero GraphClass graphBoundedSignature graphCard_lower_bound

end Mo309570

end

section

namespace Mo309570.Realization

variable {n : ℕ}

abbrev Edge (n : ℕ) := Fin n × Fin n

/-- The finite list of all unordered pairs, with the smaller index written first. -/
def possibleEdges (n : ℕ) : List (Edge n) :=
  ((List.finRange n).product (List.finRange n)).filter (fun p => decide (p.1 < p.2))

theorem mem_possibleEdges (u v : Fin n) : (u,v) ∈ possibleEdges n ↔ u < v := by
  simp [possibleEdges]

/-- An edge list gives a simple graph. -/
def edgeGraph (edges : List (Edge n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u,v) ∈ edges ∨ (v,u) ∈ edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (edges : List (Edge n)) : DecidableRel (edgeGraph edges).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u,v) ∈ edges ∨ (v,u) ∈ edges)))

theorem exists_edgeList (G : SimpleGraph (Fin n)) :
    ∃ e ∈ (possibleEdges n).sublists, edgeGraph e = G := by
  classical
  let e := (possibleEdges n).filter (fun p => decide (G.Adj p.1 p.2))
  refine ⟨e, List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext u v
  change (u ≠ v ∧ ((u,v) ∈ e ∨ (v,u) ∈ e)) ↔ G.Adj u v
  simp only [e, List.mem_filter, mem_possibleEdges, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨h.ne, (lt_or_gt_of_ne h.ne).imp (fun hv => ⟨hv,h⟩) (fun hv => ⟨hv,h.symm⟩)⟩

/-- Darts starting at vertex u, in increasing order of their targets. -/
def outgoing (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : List G.Dart :=
  (List.finRange n).filterMap (fun v => if h : G.Adj u v then some ⟨(u,v),h⟩ else none)

theorem mem_outgoing (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) (d : G.Dart) :
    d ∈ outgoing G u ↔ d.fst = u := by
  constructor
  · intro hd
    obtain ⟨v, _, h⟩ := List.mem_filterMap.mp hd
    split at h
    · cases h
      rfl
    · contradiction
  · intro h
    obtain ⟨⟨a,b⟩,hab⟩ := d
    change a = u at h
    subst a
    apply List.mem_filterMap.mpr
    exact ⟨b,List.mem_finRange b,by simp [hab]⟩

private abbrev faceDecide (M : RotationSystem n) [DecidableRel M.graph.Adj] :
    DecidableRel (Equiv.Perm.SameCycle.setoid M.nextFaceDart).r :=
  inferInstanceAs (DecidableRel M.nextFaceDart.SameCycle)

private def facesEq (M : RotationSystem n) [DecidableRel M.graph.Adj] : DecidableEq M.Face :=
  @Quotient.decidableEq _ _ (faceDecide M)

private abbrev facesType (M : RotationSystem n) [DecidableRel M.graph.Adj] : Fintype M.Face :=
  @Quotient.fintype _ _ _ (faceDecide M)

/-- Computable form of the facial signature, counting darts in each permutation orbit. -/
def faceMultiset (M : RotationSystem n) [DecidableRel M.graph.Adj] : Multiset ℕ :=
  letI : DecidableEq M.Face := facesEq M
  letI : Fintype M.Face := facesType M
  (Finset.univ : Finset M.Face).val.map
    (fun f => Fintype.card {d : M.graph.Dart // Quotient.mk _ d = f})

/-- Computable form of the degree multiset. -/
def vertexMultiset (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Multiset ℕ :=
  (Finset.univ : Finset (Fin n)).val.map (fun v => G.degree v)

theorem faceMultiset_eq (M : RotationSystem n) [DecidableRel M.graph.Adj] :
    faceMultiset M = M.faceDegrees := by
  unfold faceMultiset RotationSystem.faceDegrees RotationSystem.faceLength
  let _ : DecidableEq M.Face := facesEq M
  let _ : Fintype M.Face := facesType M
  rw [show M.faceFintype = facesType M from Subsingleton.elim _ _]
  congr 1
  funext f
  exact Nat.card_eq_fintype_card.symm

theorem vertexMultiset_eq (M : RotationSystem n) [d : DecidableRel M.graph.Adj] :
    vertexMultiset M.graph = M.vertexDegrees := by
  unfold vertexMultiset RotationSystem.vertexDegrees
  rw [show d = Classical.decRel M.graph.Adj from Subsingleton.elim _ _]

/-- Connectivity as a finite cut test. Every nonempty vertex set closed under
adjacency must contain every vertex. -/
def connectedByCuts {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Bool :=
  decide ((Finset.univ : Finset V).Nonempty ∧ ∀ s : Finset V,
    (∀ a ∈ s, ∀ b, G.Adj a b → b ∈ s) → ∀ a ∈ s, ∀ b, b ∈ s)

theorem connectedByCuts_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : connectedByCuts G = true ↔ G.Connected := by
  unfold connectedByCuts
  rw [decide_eq_true_eq, SimpleGraph.connected_iff, Finset.univ_nonempty_iff]
  constructor
  · rintro ⟨hne,test⟩
    refine ⟨?_,hne⟩
    intro a b
    classical
    let s := Finset.univ.filter (fun x => G.Reachable a x)
    have hs (x : V) : x ∈ s ↔ G.Reachable a x := by simp [s]
    have hc : ∀ x ∈ s, ∀ y, G.Adj x y → y ∈ s := by
      intro x hx y hxy
      exact (hs y).mpr (((hs x).mp hx).trans hxy.reachable)
    exact (hs b).mp (test s hc a ((hs a).mpr .rfl) b)
  · rintro ⟨hconn,hne⟩
    refine ⟨hne,?_⟩
    intro s hc a ha b
    obtain ⟨p⟩ := hconn a b
    induction p with
    | nil => exact ha
    | cons hadj q ih => exact ih (hc _ ha _ hadj)

def threeConnectedTest (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Bool :=
  decide (4 ≤ n ∧ ∀ r : Finset (Fin n), r.card ≤ 2 →
    connectedByCuts (G.induce ((↑r : Set (Fin n))ᶜ)) = true)

theorem threeConnectedTest_eq (M : RotationSystem n) [DecidableRel M.graph.Adj] :
    threeConnectedTest M.graph = true ↔ M.ThreeConnected := by
  simp [threeConnectedTest, RotationSystem.ThreeConnected, connectedByCuts_eq]

def eulerTest (M : RotationSystem n) [DecidableRel M.graph.Adj] : Bool :=
  letI : Fintype M.Face := facesType M
  decide (n + Fintype.card M.Face = Fintype.card M.graph.edgeSet + 2)

theorem eulerTest_eq (M : RotationSystem n) [DecidableRel M.graph.Adj] :
    eulerTest M = true ↔ n + Nat.card M.Face = Nat.card M.graph.edgeSet + 2 := by
  let _ : Fintype M.Face := facesType M
  simp [eulerTest, Nat.card_eq_fintype_card]

end Mo309570.Realization

end

section

namespace Mo309570.Realization

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Restrict a vertex-preserving dart permutation to darts starting in the listed vertices. -/
private def onStarts (r : Equiv.Perm G.Dart) (hr : ∀ d, (r d).fst = d.fst)
    (vertices : List (Fin n)) : Equiv.Perm G.Dart :=
  Equiv.Perm.ofSubtype (p := fun d : G.Dart => d.fst ∈ vertices)
    (r.subtypePerm (fun d => by rw [hr]))

private theorem onStarts_apply (r : Equiv.Perm G.Dart) (hr : ∀ d, (r d).fst = d.fst)
    (vertices : List (Fin n)) (d : G.Dart) :
    onStarts r hr vertices d = if d.fst ∈ vertices then r d else d := by
  unfold onStarts
  by_cases h : d.fst ∈ vertices
  · rw [if_pos h, Equiv.Perm.ofSubtype_apply_of_mem (a := d) (p := fun t : G.Dart => t.fst ∈ vertices) _ h]
    rfl
  · rw [if_neg h, Equiv.Perm.ofSubtype_apply_of_not_mem (a := d) (p := fun t : G.Dart => t.fst ∈ vertices) _ h]

/-- Enumerate independent permutations of the darts at each vertex. -/
def rotations (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin n) → List (Equiv.Perm G.Dart)
  | [] => [1]
  | v :: vs =>
    let rest := rotations G vs
    (permsOfList (outgoing G v)).flatMap (fun q => rest.map (fun p => q * p))

private theorem onStarts_mem [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d, (r d).fst = d.fst) (vertices : List (Fin n)) (hn : vertices.Nodup) :
    onStarts r hr vertices ∈ rotations G vertices := by
  induction vertices with
  | nil =>
    change onStarts r hr [] ∈ [1]
    apply List.mem_singleton.mpr
    apply Equiv.ext
    intro d
    simp [onStarts_apply]
  | cons v vs ih =>
    obtain ⟨hv, hn⟩ := List.nodup_cons.mp hn
    apply List.mem_flatMap.mpr
    refine ⟨onStarts r hr [v], mem_permsOfList_of_mem ?_, List.mem_map.mpr ?_⟩
    · intro d hd
      apply (mem_outgoing G v d).mpr
      by_contra h
      exact hd (by simp [onStarts_apply,h])
    · refine ⟨onStarts r hr vs, ih hn, ?_⟩
      apply Equiv.ext
      intro d
      rw [Equiv.Perm.mul_apply,onStarts_apply r hr vs d]
      by_cases hmem : d.fst ∈ vs
      · have hne : d.fst ≠ v := fun h => hv (h ▸ hmem)
        simp [onStarts_apply,hmem,hr,hne]
      · simp [onStarts_apply,hmem]

theorem rotation_mem [DecidableRel G.Adj] (r : Equiv.Perm G.Dart)
    (hr : ∀ d, (r d).fst = d.fst) : r ∈ rotations G (List.finRange n) := by
  have h := onStarts_mem r hr (List.finRange n) (List.nodup_finRange n)
  have he : onStarts r hr (List.finRange n) = r := by
    apply Equiv.ext
    intro d
    simp [onStarts_apply]
  rwa [he] at h

end Mo309570.Realization

end

section

namespace Mo309570.Realization

variable {n : ℕ}

/-- The edges and cyclic orders constitute an explicit realization certificate. -/
structure Witness (n : ℕ) where
  edges : List (Edge n)
  rotation : Equiv.Perm (edgeGraph edges).Dart
  sameVertex : ∀ a b, rotation.SameCycle a b ↔ a.fst = b.fst

def Witness.toMap (w : Witness n) : RotationSystem n :=
  ⟨edgeGraph w.edges,w.rotation,w.sameVertex⟩

instance (w : Witness n) : DecidableRel w.toMap.graph.Adj :=
  inferInstanceAs (DecidableRel (edgeGraph w.edges).Adj)

/-- Check that the chosen permutation defines a rotation system, then test its faces. -/
def testRotation (e : List (Edge n)) (faces : Multiset ℕ)
    (r : Equiv.Perm (edgeGraph e).Dart) : Option (Witness n) :=
  if h : ∀ a b, r.SameCycle a b ↔ a.fst = b.fst then
    let w : Witness n := ⟨e,r,h⟩
    if eulerTest w.toMap && decide (faceMultiset w.toMap = faces) then some w else none
  else none

/-- Check the underlying graph once before enumerating rotations. -/
def searchGraph (vertices faces : Multiset ℕ) (e : List (Edge n)) : Option (Witness n) :=
  if decide (vertexMultiset (edgeGraph e) = vertices) && threeConnectedTest (edgeGraph e) then
    (rotations (edgeGraph e) (List.finRange n)).findSome? (testRotation e faces)
  else none

/-- Search all edge subsets and choices of local dart rotations for a labeled witness. -/
def search (vertices faces : Multiset ℕ) : Option (Witness vertices.card) :=
  (possibleEdges vertices.card).sublists.findSome? (searchGraph vertices faces)

/-- Compatibility in the same spherical rotation-system model used for the degree signatures. -/
def Compatible (vertices faces : Multiset ℕ) : Prop :=
  ∃ M : RotationSystem vertices.card, M.Sphere ∧ M.signature = (vertices,faces)

private theorem findSome_member {α β : Type*} {xs : List α} {f : α → Option β} {w : β}
    (h : xs.findSome? f = some w) : ∃ x ∈ xs, f x = some w := by
  obtain ⟨l,x,t,rfl,hx,_⟩ := List.findSome?_eq_some_iff.mp h
  exact ⟨x,by simp,hx⟩

private theorem rotation_sound {e : List (Edge n)} {faces : Multiset ℕ}
    {r : Equiv.Perm (edgeGraph e).Dart} {w : Witness n} (h : testRotation e faces r = some w) :
    w.edges = e ∧ (n + Nat.card w.toMap.Face = Nat.card w.toMap.graph.edgeSet + 2) ∧
      w.toMap.faceDegrees = faces := by
  unfold testRotation at h
  split at h
  · rename_i hv
    dsimp only at h
    split at h
    · rename_i hc
      cases Option.some.inj h
      let w : Witness n := ⟨e,r,hv⟩
      have t : eulerTest w.toMap = true ∧ faceMultiset w.toMap = faces := by simpa [w] using hc
      exact ⟨rfl, (eulerTest_eq w.toMap).mp t.1, (faceMultiset_eq w.toMap).symm.trans t.2⟩
    · contradiction
  · contradiction

private theorem graph_sound {vertices faces : Multiset ℕ} {e : List (Edge n)}
    {w : Witness n} (h : searchGraph vertices faces e = some w) :
    w.toMap.Sphere ∧ w.toMap.signature = (vertices,faces) := by
  unfold searchGraph at h
  split at h
  · rename_i hc
    obtain ⟨r,_,hr⟩ := findSome_member h
    obtain ⟨he,heul,hf⟩ := rotation_sound hr
    subst e
    have t : vertexMultiset (edgeGraph w.edges) = vertices ∧ threeConnectedTest (edgeGraph w.edges) = true := by simpa using hc
    refine ⟨⟨(threeConnectedTest_eq w.toMap).mp t.2,heul⟩,?_⟩
    apply Prod.ext _ hf
    exact (vertexMultiset_eq w.toMap).symm.trans t.1
  · contradiction

theorem search_sound (vertices faces : Multiset ℕ) {w : Witness vertices.card}
    (h : search vertices faces = some w) :
    w.toMap.Sphere ∧ w.toMap.signature = (vertices,faces) := by
  obtain ⟨_,_,he⟩ := findSome_member h
  exact graph_sound he

private theorem graph_accepts (vertices faces : Multiset ℕ) (M : RotationSystem n)
    (hs : M.Sphere) (hsig : M.signature = (vertices,faces)) (e : List (Edge n))
    (he : edgeGraph e = M.graph) : searchGraph vertices faces e ≠ none := by
  obtain ⟨G,r,hr⟩ := M
  dsimp at he
  subst G
  let w : Witness n := ⟨e,r,hr⟩
  change w.toMap.Sphere at hs
  change w.toMap.signature = (vertices,faces) at hsig
  have hv : vertexMultiset (edgeGraph e) = vertices :=
    (vertexMultiset_eq w.toMap).trans (congrArg Prod.fst hsig)
  have hf : faceMultiset w.toMap = faces :=
    (faceMultiset_eq w.toMap).trans (congrArg Prod.snd hsig)
  have hc := (threeConnectedTest_eq w.toMap).mpr hs.1
  change threeConnectedTest (edgeGraph e) = true at hc
  have heu := (eulerTest_eq w.toMap).mpr hs.2
  intro hnone
  have h := (List.findSome?_eq_none_iff.mp (by simpa [searchGraph,hv,hc] using hnone))
    r (rotation_mem r w.toMap.rotation_start)
  have hw : testRotation e faces r = some w := by
    unfold testRotation
    simp only [dif_pos hr]
    change (if eulerTest w.toMap && decide (faceMultiset w.toMap = faces) then some w else none) = _
    simp [heu,hf]
  rw [hw] at h
  contradiction

/-- Rejection proves nonexistence for the requested multisets. -/
theorem search_none_iff (vertices faces : Multiset ℕ) :
    search vertices faces = none ↔ ¬ Compatible vertices faces := by
  constructor
  · intro h
    rintro ⟨M,hs,hsig⟩
    obtain ⟨e,he,heG⟩ := exists_edgeList M.graph
    exact graph_accepts vertices faces M hs hsig e heG (List.findSome?_eq_none_iff.mp h e he)
  · intro h
    cases he : search vertices faces with
    | none => rfl
    | some w => exact (h ⟨w.toMap,search_sound vertices faces he⟩).elim

/-- Compatibility is equivalent to receipt of a checked realization certificate. -/
theorem search_complete (vertices faces : Multiset ℕ) :
    Compatible vertices faces ↔ ∃ w, search vertices faces = some w := by
  cases h : search vertices faces with
  | none => simp [(search_none_iff _ _).mp h]
  | some w => simp [show Compatible vertices faces from ⟨w.toMap,search_sound _ _ h⟩]

/-- Return a spherical rotation system with its proof, in the public map type. -/
def realize (vertices faces : Multiset ℕ) : Option (SphereMap vertices.card) :=
  match h : search vertices faces with
  | none => none
  | some w => some ⟨w.toMap,(search_sound vertices faces h).1⟩

theorem realize_sound (vertices faces : Multiset ℕ) (M : SphereMap vertices.card)
    (h : realize vertices faces = some M) : M.val.signature = (vertices,faces) := by
  unfold realize at h
  split at h
  · contradiction
  · rename_i w hw
    cases Option.some.inj h
    exact (search_sound vertices faces hw).2

theorem realize_none_iff (vertices faces : Multiset ℕ) :
    realize vertices faces = none ↔
      ¬ ∃ M : SphereMap vertices.card, M.val.signature = (vertices,faces) := by
  have hnone : realize vertices faces = none ↔ search vertices faces = none := by
    unfold realize
    split <;> simp_all
  rw [hnone,search_none_iff]
  apply not_congr
  constructor
  · rintro ⟨M,hs,hd⟩
    exact ⟨⟨M,hs⟩,hd⟩
  · rintro ⟨⟨M,hs⟩,hd⟩
    exact ⟨M,hs,hd⟩

end Mo309570.Realization

end

open Mo309570

theorem OMA.solution : type_of% @OMA.S_mo_309570.main := by
  refine ⟨⟨Realization.realize, ?_⟩, graph_uniqueness_tends_to_zero, ?_⟩
  · intro vertices faces
    exact ⟨Realization.realize_sound vertices faces,
      Realization.realize_none_iff vertices faces⟩
  · intro c _ hc
    exact graph_exponential_nonuniqueness c hc
