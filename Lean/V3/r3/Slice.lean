import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace Slice
open Finset
variable {D I A : Type} [Zero D] [DecidableEq D] [Fintype D]
  [Fintype I] [DecidableEq I] [CommRing A]

/-- Symbol zero on the scan side is the all-sum. There is no raw zero point. -/
def enc (c x : D) : A := if c = 0 then 1 else if c = x then 1 else 0

def dec (u c : D) : A :=
  if c = u then 1 else if u = 0 then -1 else 0

theorem inv (x u : D) :
    (∑ c : D, (dec u c:A) * enc c x) = if u=x then 1 else 0 := by
  by_cases hx : x = 0
  · subst x
    have one (c : D) : (enc c 0:A) = if c = 0 then 1 else 0 := by
      by_cases h : c = 0 <;> simp [enc,h]
    simp_rw [one]
    by_cases hu : u = 0 <;> simp [mul_ite, dec, hu, Ne.symm]
  · have two (c : D) : (enc c x:A) =
        (if c = 0 then 1 else 0) + (if c = x then 1 else 0) := by
      by_cases h : c = 0
      · simp [h, enc, Ne.symm hx]
      · simp [h, enc]
    simp_rw [two, mul_add]
    rw [sum_add_distrib]
    by_cases hu : u = 0
    · simp [mul_ite, dec, hu, hx, Ne.symm hx]
    · simp [mul_ite, dec, hu, eq_comm]

def allowed (F : Finset I) (i : I) : Finset D :=
  if i ∈ F then {0} else univ

def use (F : Finset I) (i : I) (u c : D) : A :=
  if i ∈ F then 1 else dec u c

def scan (a : (I → D) → A) (c : I → D) : A :=
  ∑ x, (∏ i, enc (c i) (x i)) * a x

def recover (F : Finset I) (u : I → D) (z : (I → D) → A) : A :=
  ∑ c ∈ Fintype.piFinset (allowed F), (∏ i, use F i (u i) (c i)) * z c

theorem enoughZero (F : Finset I) {c : I → D}
    (hc : c ∈ Fintype.piFinset (allowed F)) :
    F.card ≤ (univ.filter fun i => c i = 0).card := by
  apply card_le_card
  intro i hi
  have h := Fintype.mem_piFinset.mp hc i
  simp [allowed,hi] at h
  exact mem_filter.mpr ⟨mem_univ _, h⟩

theorem coefficient (F : Finset I) (u x : I → D) :
    (∑ c ∈ Fintype.piFinset (allowed F),
       (∏ i, (use F i (u i) (c i):A)) * (∏ i, enc (c i) (x i))) =
     if ∀ i, i ∉ F → u i = x i then 1 else 0 := by
  simp_rw [← prod_mul_distrib]
  rw [← prod_univ_sum (allowed F) (fun i c => (use F i (u i) c:A) * enc c (x i))]
  have per (i : I) : (∑ c ∈ allowed F i, (use F i (u i) c:A) * enc c (x i)) =
      if i ∉ F → u i = x i then 1 else 0 := by
    by_cases hi : i ∈ F
    · simp [allowed, use, hi, enc]
    · simpa [allowed, use, hi] using (inv (A:=A) (x i) (u i))
  simp_rw [per]
  split
  next h => exact prod_eq_one (fun i _ => ite_eq_left (h i))
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- End to end: coefficients outside the available scan are set to zero.
The result sums raw inputs over exactly the free coordinates. -/
def kept (q : ℕ) (a : (I → D) → A) (c : I → D) : A :=
  if q ≤ (univ.filter fun i => c i = 0).card then scan a c else 0

theorem exactSlice (q : ℕ) (F : Finset I) (u : I → D) (a : (I → D) → A)
    (h : q ≤ F.card) :
    recover F u (kept q a) =
    ∑ x : I → D, if ∀ i, i ∉ F → u i = x i then a x else 0 := by
  unfold recover
  have t : ∀ c ∈ Fintype.piFinset (allowed F), kept q a c = scan a c :=
    fun c hc => ite_eq_left (h.trans (enoughZero F hc))
  rw [sum_congr rfl (fun c hc => congrArg (_ * ·) (t c hc))]
  unfold scan
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul, coefficient]
  simp [ite_mul]

#check @exactSlice
#print axioms inv
#print axioms enoughZero
#print axioms coefficient
#print axioms exactSlice
end Slice

namespace Slice
open Finset
variable {D I A : Type} [Zero D] [DecidableEq D] [Fintype D]
  [Fintype I] [DecidableEq I] [CommRing A]

def mask (F : Finset I) (x : I → D) : I → D :=
  fun i => if i ∈ F then 0 else x i

omit [DecidableEq D] in
theorem mask_allowed (F : Finset I) (x : I → D) :
    mask F x ∈ Fintype.piFinset (allowed F) := by
  rw [Fintype.mem_piFinset]
  intro i
  by_cases hi : i ∈ F <;> simp [mask, allowed, hi]

omit [DecidableEq D] in
theorem sliceSize (F : Finset I) :
    (Fintype.piFinset (allowed (D:=D) F)).card =
    Fintype.card D ^ (Fintype.card I - F.card) := by
  rw [Fintype.card_piFinset]
  have z : ∀ i, (allowed (D:=D) F i).card =
      if i ∉ F then Fintype.card D else 1 := by
    intro i
    by_cases hi : i ∈ F <;> simp [allowed, hi]
  simp_rw [z]
  rw [← prod_filter, prod_const]
  have p : (univ.filter fun i => i ∉ F) = univ \ F := by ext; simp
  rw [p,card_sdiff_of_subset (subset_univ _),card_univ]

/-- Free set J minus H. The test uses only the complement of J (output)
and H (vector). Its projections are encoded as functions with zero padding. -/
def term (J H : Finset I) (row vec : (I → D) → A) (x : I → D) : A :=
  row (mask J x) * vec (mask (univ \ H) x)

omit [Fintype D] [DecidableEq D] in
theorem preserved (J H : Finset I) (row vec : (I → D) → A) (x : I → D) :
    term J H row vec (mask (J \ H) x) = term J H row vec x := by
  have eq (W : Finset I) (sub : J \ H ⊆ W) :
      mask W (mask (J \ H) x) = mask W x := by
    funext i
    by_cases hi : i ∈ W
    · simp [mask,hi]
    · have hh : i ∉ J \ H := fun h => hi (sub h)
      simp only [mask,ite_eq_right hi,ite_eq_right hh]
  unfold term
  rw [eq J sdiff_subset,eq (univ \ H) (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))]

def correction (q : ℕ) (J H : Finset I) (row vec a : (I → D) → A) : A :=
  ∑ u ∈ Fintype.piFinset (allowed (J \ H)),
    term J H row vec u * recover (J \ H) u (kept q a)

theorem cross (q : ℕ) (J H : Finset I) (row vec a : (I → D) → A)
    (ok : q ≤ (J \ H).card) :
    correction q J H row vec a = ∑ x, term J H row vec x * a x := by
  unfold correction
  simp_rw [exactSlice _ _ _ _ ok, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (mask (J \ H) x) (mask_allowed _ _)]
  · rw [ite_eq_left (by intro i hi; simp only [mask,ite_eq_right hi]),preserved]
  · intro y hy ne
    have no : ¬ ∀ i, i ∉ J \ H → y i = x i := by
      intro ha
      apply ne
      funext i
      by_cases h : i ∈ J \ H
      · have e := Fintype.mem_piFinset.mp hy i
        simp [allowed,h] at e
        simp only [mask,ite_eq_left h,e]
      · simp only [mask,ite_eq_right h,ha i h]
    rw [ite_eq_right no,mul_zero]

/-- The test on the output may in particular indicate one row. -/
theorem isolate {T : Type} [DecidableEq T] [Fintype T]
    (q : ℕ) (j : T) (C : T → Finset I) (row a : (I → D) → A)
    (v : T → (I → D) → A)
    (ok : ∀ h, h ≠ j → q ≤ (C j \ C h).card) :
    (∑ x, row (mask (C j) x) * (∑ h, v h (mask (univ \ C h) x)) * a x)
    - (∑ h ∈ univ.erase j, correction q (C j) (C h) row (v h) a) =
    ∑ x, term (C j) (C j) row (v j) x * a x := by
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  have hr : ∀ h ∈ (univ : Finset T).erase j,
      correction q (C j) (C h) row (v h) a =
        ∑ x, term (C j) (C h) row (v h) x * a x :=
    fun h hh => cross _ _ _ _ _ _ (ok h (mem_erase.mp hh).1)
  rw [sum_congr rfl hr]
  apply sub_eq_iff_eq_add.mpr
  exact (add_sum_erase _ (fun h => ∑ x, term (C j) (C h) row (v h) x * a x)
    (mem_univ j)).symm

#check @sliceSize
#check @isolate
#print axioms sliceSize
#print axioms preserved
#print axioms cross
#print axioms isolate
end Slice

namespace Slice
open Finset
variable {D I A : Type} [Zero D] [DecidableEq D] [Fintype D]
  [Fintype I] [DecidableEq I] [CommRing A]

def marginal (a : (I → D) → A) (F : Finset I) (u : I → D) : A :=
  ∑ x : I → D, if ∀ i, i ∉ F → u i = x i then a x else 0

/-- A universal encoding supporting all masks of size q has to distinguish
    exactly the same inputs as the kept coefficient family. -/
theorem equivalent (q : ℕ) (a b : (I → D) → A) :
    kept q a = kept q b ↔
    ∀ F : Finset I, F.card = q → marginal a F = marginal b F := by
  constructor
  · intro h F hf
    funext u
    exact (exactSlice q F u a hf.ge).symm.trans
      ((congrArg (recover F u) h).trans (exactSlice q F u b hf.ge))
  intro h
  funext c
  unfold kept
  split
  next hc =>
    obtain ⟨F,hF,hq⟩ := exists_subset_card_eq hc
    let r : (I → D) → A := fun x => ∏ i, enc (c i) (x i)
    let v : (I → D) → A := fun _ => 1
    have hh (x : I → D) : term F ∅ r v x = r x := by
      simp only [term,v,mul_one]
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ F
      · have h0 := (mem_filter.mp (hF hi)).2
        simp [enc,h0]
      · simp [mask,hi]
    have he (x : (I → D) → A) : correction q F ∅ r v x = scan x c := by
      rw [cross _ _ _ _ _ _ (by simpa using hq.ge)]
      simp_rw [hh]
      rfl
    rw [← he a, ← he b]
    unfold correction
    rw [sdiff_empty]
    apply sum_congr rfl
    intro i _
    rw [exactSlice q F i a hq.ge, exactSlice q F i b hq.ge]
    exact congrArg (_ * ·) (congrFun (h F hq) i)
  next => rfl

theorem allCodes [Fintype A] : Function.Surjective (scan (D:=D) (I:=I) (A:=A)) := by
  apply Finite.surjective_of_injective
  intro a b h
  have hz : kept 0 a = kept 0 b := by funext c; simp [kept,h]
  have hh := (equivalent _ _ _).mp hz ∅ rfl
  have idm (x : (I → D) → A) : marginal x ∅ = x := by
    funext u
    simp [marginal, ← funext_iff]
  rwa [idm,idm] at hh

#check @equivalent
#print axioms equivalent
#print axioms allCodes
end Slice
