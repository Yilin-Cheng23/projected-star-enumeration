import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card

set_option autoImplicit false
namespace CompactWitness
open Finset

/-- The first h labels in the fixed order on natural numbers. -/
def front (h : ℕ) (U : Finset ℕ) : Finset ℕ :=
  U.filter fun x => (U.filter fun y => y < x).card < h

theorem front_size (h : ℕ) (U : Finset ℕ) :
    (front h U).card = min h U.card := by
  induction U using Finset.induction_on_max with
  | empty => simp [front]
  | insert a s ha ih =>
    have na : a ∉ s := fun h' => (Nat.lt_irrefl a) (ha a h')
    have nf : a ∉ front h s := fun h' => na (mem_filter.mp h').1
    have share (x : ℕ) (hx : x ∈ s) :
        x ∈ front h (insert a s) ↔ x ∈ front h s := by
      have eq : (insert a s).filter (fun y => y < x) = s.filter (fun y => y < x) := by
        ext y
        by_cases e : y = a
        · subst y
          simp [not_lt.mpr (ha x hx).le]
        · simp [e]
      simp [front, hx, eq]
    have own : a ∈ front h (insert a s) ↔ s.card < h := by
      have eq : (insert a s).filter (fun y => y < a) = s := by
        ext y
        constructor
        · intro hyd
          obtain ⟨hy, hlt⟩ := mem_filter.mp hyd
          exact (mem_insert.mp hy).resolve_left (ne_of_lt hlt)
        · intro hy
          exact mem_filter.mpr ⟨mem_insert_of_mem hy, ha y hy⟩
      simp [front, eq]
    have eq : front h (insert a s) =
        if s.card < h then insert a (front h s) else front h s := by
      ext x
      by_cases ex : x = a
      · subst x
        split <;> simp_all only [mem_insert, true_or, eq_self]
      by_cases hx : x ∈ s
      · split <;> simp [share x hx, ex]
      · split <;> simp [front, ex, hx]
    rw [eq, card_insert_of_notMem na]
    split
    · rw [card_insert_of_notMem nf, ih]
      omega
    · rw [ih]
      omega

theorem keep {V U : Finset ℕ} {x h : ℕ} (sub : V ⊆ U) (hv : x ∈ V)
    (hx : x ∈ front h U) : x ∈ front h V := by
  refine mem_filter.mpr ⟨hv, lt_of_le_of_lt (card_le_card ?_) (mem_filter.mp hx).2⟩
  intro y hy
  obtain ⟨hyv,hyx⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨sub hyv,hyx⟩

/-- For every finite witness family in a prefix there is a submask keeping
the family in its own prefix, with at most one table per witness. -/
theorem retain (K : ℕ → Finset ℕ) (X F : Finset ℕ) (h : ℕ)
    (hf : F ⊆ front h (X.biUnion K)) :
    ∃ S ⊆ X, S.card ≤ F.card ∧ F ⊆ front h (S.biUnion K) := by
  classical
  have hit (x : ℕ) (hx : x ∈ F) : ∃ z ∈ X, x ∈ K z :=
    mem_biUnion.mp (mem_filter.mp (hf hx)).1
  let owner (x : ℕ) := if hx : x ∈ F then Classical.choose (hit x hx) else 0
  have spec (x : ℕ) (hx : x ∈ F) : owner x ∈ X ∧ x ∈ K (owner x) := by
    simp only [owner, dite_eq_left hx]
    exact Classical.choose_spec (hit x hx)
  have sub : F.image owner ⊆ X := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact (spec x hx).1
  refine ⟨F.image owner, sub, card_image_le, ?_⟩
  intro x hx
  refine keep ?_ ?_ (hf hx)
  · intro y hy
    obtain ⟨z,hz,hyz⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨z,sub hz,hyz⟩
  · exact mem_biUnion.mpr ⟨owner x, mem_image_of_mem owner hx, (spec x hx).2⟩

/-- P denotes the deleted labels. The two cardinality premises are the
numerical overflow test and the minimum-degree consequence respectively.
There is no premise bounding the full union size. -/
theorem witness (K : ℕ → Finset ℕ) (X P : Finset ℕ) (h u : ℕ)
    (test : P.card + 3*u ≤ h) (core : 3*u ≤ (X.biUnion K \ P).card) :
    ∃ S ⊆ X, S.card ≤ 3*u ∧ ∃ F ⊆ front h (S.biUnion K),
      F.card = 3*u ∧ F ⊆ X.biUnion K \ P := by
  have sz := front_size h (X.biUnion K)
  have bound : 3*u ≤ (front h (X.biUnion K) \ P).card := by
    by_cases hh : h ≤ (X.biUnion K).card
    · rw [min_eq_left hh] at sz
      have gap := card_le_card_sdiff_add_card (s := front h (X.biUnion K)) (t := P)
      omega
    · have sub : front h (X.biUnion K) ⊆ X.biUnion K := filter_subset _ _
      rw [min_eq_right (le_of_not_ge hh)] at sz
      have he := eq_of_subset_of_card_le sub sz.ge
      rwa [he]
  obtain ⟨F, hf, hsz⟩ := exists_subset_card_eq bound
  have inside : F ⊆ front h (X.biUnion K) := fun _ hx => (mem_sdiff.mp (hf hx)).1
  obtain ⟨S, hs, hcount, hkeep⟩ := retain K X F h inside
  refine ⟨S, hs, hcount.trans hsz.le, F, hkeep, hsz, ?_⟩
  intro x hx
  exact mem_sdiff.mpr ⟨(mem_filter.mp (inside hx)).1, (mem_sdiff.mp (hf hx)).2⟩

/-- If every nonempty unflagged core satisfies the strict threshold, its
per-row verification cost is at most h. -/
theorem price (t h l r : ℕ) (base : 0 < h) (scale : t*t ≤ h)
    (good : l*r = 0 ∨ h*max l r*max l r < t*t*t) :
    t * min h (l*r) ≤ h := by
  rcases good with none | small
  · simp [none]
  have pack := Nat.mul_le_mul (le_max_left l r) (le_max_right l r)
  apply Nat.le_of_mul_le_mul_left _ base
  calc
    h * (t * min h (l*r)) ≤ h * (t * (max l r * max l r)) :=
      Nat.mul_le_mul_left h (Nat.mul_le_mul_left t ((min_le_right h _).trans pack))
    _ = t * (h * max l r * max l r) := by ring
    _ ≤ t * (t*t*t) := Nat.mul_le_mul_left t small.le
    _ = (t*t) * (t*t) := by ring
    _ ≤ h*h := Nat.mul_le_mul scale scale

/-- I is any set of at most h unflagged rows. -/
theorem total (I : Finset ℕ) (t h : ℕ) (l r : ℕ → ℕ)
    (base : 0 < h) (scale : t*t ≤ h) (rows : I.card ≤ h)
    (good : ∀ i ∈ I, l i*r i = 0 ∨ h * max (l i) (r i) * max (l i) (r i) < t*t*t) :
    t * (∑ i ∈ I, min h (l i * r i)) ≤ h*h := by
  rw [mul_sum]
  calc
    _ ≤ ∑ _i ∈ I, h := sum_le_sum fun i hi => price t h _ _ base scale (good i hi)
    _ = I.card * h := by simp
    _ ≤ h*h := Nat.mul_le_mul_right h rows

#print axioms price
#print axioms total
#print axioms front_size
#print axioms keep
#print axioms retain
#print axioms witness
end CompactWitness
