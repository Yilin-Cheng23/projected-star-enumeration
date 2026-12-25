import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Int.Order.Basic

set_option autoImplicit false
namespace Cyclic49

/-- Minimum of scores at prefix lengths i through i+g, inclusive. -/
def bottom (S : ℕ → ℤ) (i : ℕ) : ℕ → ℤ
  | 0 => S i
  | g + 1 => min (bottom S i g) (S (i+(g+1)))

theorem lower (S : ℕ → ℤ) (i : ℕ) {t g : ℕ} (h : t ≤ g) :
    bottom S i g ≤ S (i+t) := by
  induction g with
  | zero =>
    have : t = 0 := by omega
    simp [this, bottom]
  | succ g ih =>
    rw [bottom]
    by_cases h' : t = g+1
    · subst t
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih (by omega))

theorem attained (S : ℕ → ℤ) (i g : ℕ) :
    ∃ t ≤ g, bottom S i g = S (i+t) := by
  induction g with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ g ih =>
    obtain ⟨t,ht,he⟩ := ih
    rw [bottom]
    rcases le_total (bottom S i g) (S (i+(g+1))) with h|h
    · exact ⟨t, by omega, (min_eq_left h).trans he⟩
    · exact ⟨g+1, le_rfl, min_eq_right h⟩

def starts (S : ℕ → ℤ) (g n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun i => S i ≤ bottom S i g)

theorem good_iff (S : ℕ → ℤ) (g n i : ℕ) :
    i ∈ starts S g n ↔ i < n ∧ ∀ t ≤ g, S i ≤ S (i+t) := by
  simp only [starts, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun ⟨hi,h⟩ => ⟨hi,fun t ht => h.trans (lower S i ht)⟩
  · intro h
    obtain ⟨t,ht,he⟩ := attained S i g
    exact ⟨h.1, he.symm ▸ h.2 t ht⟩

theorem rises (S : ℕ → ℤ) (g : ℕ) (step : ∀ i, S (i+1) ≤ S i + 8192)
    (n : ℕ) :
    bottom S n g ≤ bottom S 0 g + 8192 * ((starts S g n).card : ℤ) := by
  induction n with
  | zero => simp [starts]
  | succ n ih =>
    have h0 : bottom S (n+1) g ≤ S (n+1) := lower S (n+1) (Nat.zero_le g)
    have hn : n ∉ starts S g n := by simp [starts]
    by_cases h : S n ≤ bottom S n g
    · have he : starts S g (n+1) = insert n (starts S g n) := by
        simp [starts, Finset.range_add_one, Finset.filter_insert, h]
      rw [he, Finset.card_insert_of_notMem hn]
      have h' := step n
      omega
    · have he : starts S g (n+1) = starts S g n := by
        simp [starts, Finset.range_add_one, Finset.filter_insert, h]
      rw [he]
      obtain ⟨t,ht,heq⟩ := attained S n g
      cases t with
      | zero => simp at heq; omega
      | succ t =>
        have hb := lower S (n+1) (t:=t) (g:=g) (by omega)
        rw [show n + 1 + t = n + (t+1) by omega] at hb
        omega

/-- For a periodic prefix score, at least one in 67108864 of starts survive
    when a step adds at most 8192 and the total score is at least g/8192. -/
theorem enough (S : ℕ → ℤ) (g : ℕ) (T : ℤ)
    (step : ∀ i, S (i+1) ≤ S i + 8192)
    (period : ∀ i, S (i+g) = S i + T)
    (total : (g : ℤ) ≤ 8192*T) :
    g ≤ 67108864 * (starts S g g).card := by
  have h := rises S g step g
  obtain ⟨t,ht,he⟩ := attained S g g
  rw [Nat.add_comm g t, period] at he
  have h0 := lower S 0 ht
  rw [Nat.zero_add] at h0
  omega

theorem cell_score (g z : ℕ) (h : 23*g ≤ 250*z) :
    (g : ℤ) ≤ 8192 * (109*(z:ℤ) - 10*g) := by omega

theorem block_score (l z : ℕ) (h : l ≤ 8192*z) :
    (l : ℤ) ≤ 8192 * (8193*(z:ℤ) - l) := by omega

#print axioms cell_score
#print axioms block_score
#print axioms good_iff
#print axioms rises
#print axioms enough
end Cyclic49
