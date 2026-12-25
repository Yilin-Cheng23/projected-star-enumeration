import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option exponentiation.threshold 1000000
namespace Budget

def base : ℕ := 2^65536 * 11^212480

set_option exponentiation.threshold 1000000 in
theorem bits : 2^65512 ≤ base ∧ base < 2^800717 := by
  unfold base
  decide +kernel

theorem room : 4*800717 + 7220 = 49*65512 := by decide

theorem slopeCode : 8191*65521 = 8192*(65512+1)+15 := by decide

/-- The first ceiling determines L. The second pads L to whole tensor axes.
    m need not be a power of two. -/
theorem pad (m L j b : ℕ) (h : m ≤ 2^(65512*L))
    (minL : 2^(65512*L) ≤ 2^65512 * m)
    (lo : L ≤ j*b) (hi : j*b ≤ L+j) :
    m ≤ base^L ∧
    m ≤ (2^(65512*b))^j ∧
    base^L ≤ (base^b)^j ∧
    (base^b)^j ≤ base^L * base^j ∧
    (2^(65512*b))^j ≤ (2^65512 * m)*2^(65512*j) ∧
    (base^L)^65512 ≤ (2^65512 * m)^800717 := by
  have hB : 1 ≤ base := le_trans (Nat.one_le_pow 65512 2 (by decide) : 1 ≤ (2:ℕ)^65512) bits.1
  have hl : (2:ℕ)^(65512*L) ≤ base^L := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left bits.1 L
  refine ⟨h.trans hl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [←pow_mul, show 65512*b*j = 65512*(j*b) by ring]
    exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 65512 lo))
  · rw [←pow_mul, Nat.mul_comm b j]
    exact Nat.pow_le_pow_right hB lo
  · rw [←pow_mul, Nat.mul_comm b j, ←pow_add]
    exact Nat.pow_le_pow_right hB hi
  · rw [←pow_mul, show 65512*b*j = 65512*(j*b) by ring]
    apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 65512 hi))
    rw [Nat.mul_add, pow_add]
    exact Nat.mul_le_mul_right _ minL
  · calc
      _ ≤ (((2:ℕ)^800717)^L)^65512 := Nat.pow_le_pow_left
        (Nat.pow_le_pow_left (Nat.le_of_lt bits.2) L) 65512
      _ = (2^(65512*L))^800717 := by
        simp only [←pow_mul]
        rw [show 800717*L*65512=65512*L*800717 by ring]
      _ ≤ _ := Nat.pow_le_pow_left minL _


theorem contraction : (1090:ℕ)^109*99^10 < 1089^109*100^10 := by decide +kernel
theorem deletion : (125:ℕ)^500 < 2^345*23^92*102^408 := by decide +kernel
theorem weight : (500:ℕ)^2 < 11*151^2 ∧ 651^500 < 500^500*2^191 := by decide +kernel
theorem margin (l : ℕ) :
    100*131072*l+66500*l ≤ 31*424960*l ∧
    500*(2*131072*l+481*l) ≤ 309*424960*l ∧
    424960*l ≤ 7*(65512*l) := by omega

theorem poly (l : ℕ) : 424960*l+1 ≤ 2^(19*l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ 19, pow_add]
    apply le_trans _ (Nat.mul_le_mul_right (2^19) ih)
    rw [show (2:ℕ)^19 = 524288 by decide]
    omega

theorem volume (l : ℕ) : 4*(424960*l+1)^2*2^(443*l) ≤ 4*2^(481*l) := by
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (poly l) 2)))
  rw [← pow_mul, Nat.mul_assoc, ← pow_add, show 19*l*2+443*l=481*l by ring]

theorem capacity (l : ℕ) (hl : 0 < l) : 2*(424960*l+1) ≤ 2^(665*l) := by
  apply le_trans (Nat.mul_le_mul_left 2 (poly l))
  rw [Nat.mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms contraction
#print axioms deletion
#print axioms weight
#print axioms margin
#print axioms poly
#print axioms volume
#print axioms capacity
#print axioms bits
#print axioms pad
#print axioms room
#print axioms slopeCode
end Budget
