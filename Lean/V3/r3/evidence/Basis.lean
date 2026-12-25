import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace Basis
open Finset
variable {P A I J : Type} [Zero P] [Fintype P] [DecidableEq P] [CommRing A]

def K (s x : P) : A := if s = 0 then 1 else if s = x then 1 else 0
def L (y s : P) : A := if y = 0 then (if s = 0 then 1 else -1) else if s = y then 1 else 0

theorem single (y x : P) :
    (∑ s : P, (L y s : A) * K s x) = if y = x then 1 else 0 := by
  by_cases h : y = 0
  · subst y
    have entry (s : P) : (L 0 s : A) * K s x =
        (if s = 0 then 1 else 0) - (if s = x then (if x = 0 then 0 else 1) else 0) := by
      by_cases a : s = 0 <;> by_cases b : s = x <;> simp_all [L, K]
    simp_rw [entry, sum_sub_distrib]
    by_cases hx : x = 0 <;> simp [hx, eq_comm]
  · simp only [L, ite_eq_right h, ite_mul, one_mul, zero_mul]
    simp only [sum_ite_eq', mem_univ, ite_true, K, ite_eq_right h]

variable [Fintype I] [DecidableEq I] [Fintype J]

/-- I indexes the complement axes, J the free-axis assignments. -/
theorem tensor (y x : I → P) :
    (∑ s : I → P, (∏ i, (L (y i) (s i) : A)) * ∏ i, K (s i) (x i)) =
    if y = x then 1 else 0 := by
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : P) => (L (y i) b : A) * K b (x i))]
  simp_rw [single]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff]

theorem recover (y : I → P) (f : (I → P) → J → A) :
    (∑ s : I → P, (∏ i, (L (y i) (s i) : A)) *
      ∑ x : I → P, (∏ i, (K (s i) (x i) : A)) * ∑ j, f x j) =
    ∑ j, f y j := by
  conv_lhs =>
    arg 2
    ext s
    rw [mul_sum]
  simp_rw [← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, tensor]
  simp

#print axioms single
#print axioms tensor
#print axioms recover
end Basis
