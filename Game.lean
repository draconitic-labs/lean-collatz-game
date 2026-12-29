import Std

/-!
Finite play for the 3n ± 1 game. The player just sent to 1 loses.
An unknown result at depth d means neither player can yet force
a decision within that many moves.
-/

namespace ThreeGame

def strip (n : Nat) : Nat :=
  if n ≠ 0 ∧ n % 2 = 0 then strip (n / 2) else n
termination_by n
decreasing_by omega

theorem strip_odd {n : Nat} (h : n % 2 = 1) : strip n = n := by
  rw [strip, ite_eq_right]
  omega

theorem strip_double (n : Nat) : strip (2*n) = strip n := by
  by_cases hn : n = 0
  · subst n; rfl
  rw [strip, ite_eq_left (by omega)]
  congr 1
  omega

inductive Status
| lost
| unknown
| won
deriving Repr, DecidableEq

open Status

def play : Status → Status → Status
  | lost, _ => won
  | _, lost => won
  | won, won => lost
  | _, _ => unknown

theorem play_comm (x y : Status) : play x y = play y x := by
  cases x <;> cases y <;> rfl

theorem three_layers (a b c d : Status) :
    play (play (play a b) (play b c)) (play (play b c) (play c d)) =
    play b c := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def value : Nat → Nat → Status
  | 0, n   => if strip n = 1 then lost else unknown
  | d+1, n =>
    let k := strip n
    if k = 1 then lost else play (value d (3*k-1)) (value d (3*k+1))

theorem double (d n : Nat) : value d (2*n) = value d n := by
  cases d <;> simp only [value, strip_double]

theorem move (d : Nat) {n : Nat} (h : n % 2 = 1) (hn : n > 1) :
    value (d+1) n = play (value d (3*n-1)) (value d (3*n+1)) := by
  rw [value]
  simp only [strip_odd h, ite_eq_right (show n ≠ 1 by omega)]

theorem persistent (d n : Nat) (h : value d n ≠ unknown) :
    value (d+1) n = value d n := by
  induction d generalizing n with
  | zero =>
    by_cases h1 : strip n = 1
    · simp [value, h1]
    · simp [value, h1] at h
  | succ d ih =>
    by_cases h1 : strip n = 1
    · simp [value, h1]
    have step (i : Nat) :
        value (i+1) n =
          play (value i (3*strip n-1)) (value i (3*strip n+1)) := by
      rw [value]
      exact ite_eq_right h1
    rw [step (d+1), step d]
    rw [step d] at h
    have keep (x y u v : Status)
        (h : play x y ≠ unknown) (l : x ≠ unknown → u = x)
        (r : y ≠ unknown → v = y) : play u v = play x y := by
      cases x <;> cases y <;> cases u <;> cases v <;> first | rfl | contradiction | simp_all [play]
    exact keep _ _ _ _ h (ih _) (ih _)

def side (s : Bool) (x : Nat) := if s then x+1 else x-1

def side2 (s : Bool) (x : Nat) := if s then x+2 else x-2

theorem pair (d : Nat) (s : Bool) {k : Nat} (hk : k ≥ 2) :
    value (d+1) (side s (2*k)) =
      play (value d (side s (3*k))) (value d (side2 s (3*k))) := by
  cases s <;> simp only [side, side2, Bool.false_eq_true, ite_false, ite_true] <;>
    rw [move d (by omega) (by omega)]
  · rw [show 3*(2*k-1)-1 = 2*(3*k-2) by omega,
        show 3*(2*k-1)+1 = 2*(3*k-1) by omega,
        double, double, play_comm]
  · rw [show 3*(2*k+1)-1 = 2*(3*k+1) by omega,
        show 3*(2*k+1)+1 = 2*(3*k+2) by omega,
        double, double]

theorem split (d : Nat) (s : Bool) {k : Nat} (hk : k ≥ 1) :
    value (d+1) (side s (4*k)) =
      play (value d (side s (6*k))) (value d (side s (3*k))) := by
  rw [show 4*k = 2*(2*k) by omega, pair d s (by omega),
      show 3*(2*k) = 6*k by omega,
      show side2 s (6*k) = 2*side s (3*k) by
        cases s <;> simp [side2, side] <;> omega,
      double]

theorem diamond (d : Nat) (s : Bool) {x : Nat} (hx : x ≥ 1) :
    value (d+2) (side s (8*x)) =
      play (play (value d (side s (18*x))) (value d (side s (9*x))))
           (play (value d (side s (9*x))) (value d (side2 s (9*x)))) := by
  have h := split (d+1) s (k := 2*x) (by omega)
  rw [show 4*(2*x)=8*x by omega, show 6*(2*x)=4*(3*x) by omega,
      show 3*(2*x)=2*(3*x) by omega, split d s (by omega), pair d s (by omega),
      show 6*(3*x)=18*x by omega, show 3*(3*x)=9*x by omega] at h
  exact h

private theorem shortcut_pos (d : Nat) (s : Bool) {x : Nat} (hx : x ≥ 1) :
    value (d+3) (side s (32*x)) = value (d+1) (side s (36*x)) := by
  have h := split (d+2) s (k := 8*x) (by omega)
  rw [show 4*(8*x)=32*x by omega, show 6*(8*x)=8*(6*x) by omega,
      show 3*(8*x)=8*(3*x) by omega,
      diamond d s (by omega), diamond d s (by omega),
      show 18*(3*x)=9*(6*x) by omega,
      show side2 s (9*(6*x))=2*side s (9*(3*x)) by
        cases s <;> simp [side2, side] <;> omega,
      double, three_layers] at h
  rw [h, show 36*x=4*(9*x) by omega, split d s (by omega),
      show 6*(9*x)=9*(6*x) by omega, show 3*(9*x)=9*(3*x) by omega]

theorem forever {d n : Nat} (h : value d n ≠ unknown) (t : Nat) :
    value (d+t) n = value d n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have keep : value (d+t) n ≠ unknown := ih.symm ▸ h
    rw [← Nat.add_assoc, persistent _ _ keep, ih]

private theorem start (s : Bool) {x : Nat} (h : x%2 = 0) (hx : 2 < x) :
    value 0 (side s x) = unknown := by
  have ho : side s x % 2 = 1 := by cases s <;> simp [side] <;> omega
  have hn : side s x ≠ 1 := by cases s <;> simp [side] <;> omega
  rw [value, strip_odd ho, ite_eq_right hn]

theorem shortcut (d : Nat) (s : Bool) {x : Nat} (hx : 0 < x) :
    value (d+2) (side s (32*x)) = value d (side s (36*x)) := by
  cases d with
  | succ d => exact shortcut_pos d s hx
  | zero =>
    rw [show 32*x = 8*(4*x) by omega, diamond 0 s (by omega),
        show side2 s (9*(4*x)) = 2*side s (18*x) by
          cases s <;> simp [side2,side] <;> omega,
        double]
    repeat rw [start s (by omega) (by omega)]
    rfl

/-- The outcome can be forced in d+1 moves and in no smaller number. -/
def first (n d : Nat) : Prop :=
  value (d+1) n ≠ unknown ∧ value d n = unknown

theorem first_shift (d : Nat) (s : Bool) {x : Nat} (hx : 0 < x) :
    first (side s (32*x)) (d+2) ↔ first (side s (36*x)) d := by
  unfold first
  rw [show d+2+1 = d+1+2 by omega, shortcut (d+1) s hx, shortcut d s hx]

theorem iterate (k d : Nat) (s : Bool) {x : Nat} (hx : 0 < x) :
    value (d+2*k) (side s (4*(8^k*x))) =
    value d (side s (4*(9^k*x))) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have h := shortcut (d+2*k) s (x := 8^k*x) (Nat.mul_pos (Nat.pow_pos (by decide)) hx)
    rw [show d+2*(k+1)=d+2*k+2 by omega,
        show 4*(8^(k+1)*x) = 32*(8^k*x) by
          rw [Nat.pow_succ, Nat.mul_right_comm (8^k), ← Nat.mul_assoc, Nat.mul_right_comm 4], h]
    have e := ih (x := 9*x) (Nat.mul_pos (by decide) hx)
    rw [show 4*(8^k*(9*x)) = 36*(8^k*x) by
        rw [Nat.mul_left_comm (8^k), ← Nat.mul_assoc]] at e
    rw [e, Nat.pow_succ, Nat.mul_assoc (9^k)]

def settles (n : Nat) (r : Status) := r ≠ unknown ∧ ∃ d, value d n = r
def draw (n : Nat) := ∀ d, value d n = unknown

theorem unique {n : Nat} {r t : Status} (h : settles n r) (g : settles n t) : r = t := by
  obtain ⟨hr, d, hd⟩ := h
  obtain ⟨ht, e, he⟩ := g
  have u := forever (n := n) (d := d) (by rwa [hd]) e
  have v := forever (n := n) (d := e) (by rwa [he]) d
  rw [Nat.add_comm] at u
  exact hd.symm.trans (u.symm.trans (v.trans he))

theorem same_result (s : Bool) {x : Nat} (hx : 0 < x) (r : Status) :
    settles (side s (32*x)) r ↔ settles (side s (36*x)) r := by
  constructor
  · rintro ⟨hr, d, hd⟩
    refine ⟨hr, d+1, ?_⟩
    rw [← shortcut_pos d s hx, forever (d:=d) (by rwa [hd]) 3, hd]
  · rintro ⟨hr, d, hd⟩
    refine ⟨hr, d+3, ?_⟩
    rw [shortcut_pos d s hx, persistent d _ (by rwa [hd]), hd]

theorem draw_iff (s : Bool) {x : Nat} (hx : 0 < x) :
    draw (side s (32*x)) ↔ draw (side s (36*x)) := by
  constructor
  · intro h d
    apply Classical.byContradiction
    intro g
    have e := persistent d _ g
    rw [← shortcut_pos d s hx, h] at e
    exact g e.symm
  · intro h d
    apply Classical.byContradiction
    intro g
    have e := forever g 3
    rw [shortcut_pos d s hx, h] at e
    exact g e.symm

theorem least_exclusion {n : Nat} (bad : draw n)
    (least : ∀ m, 0 < m → m % 2 = 1 → m < n → ¬draw m)
    (s : Bool) {x : Nat} (hx : 0 < x) :
    n ≠ side s (36*x) := by
  rintro rfl
  exact least (side s (32*x)) (by cases s <;> simp [side] <;> omega)
    (by cases s <;> simp [side] <;> omega)
    (by cases s <;> simp [side] <;> omega) ((draw_iff s hx).mpr bad)

end ThreeGame
