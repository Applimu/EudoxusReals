


/--
  A better induction principle for the integers than the default one in relation to the natural numbers
-/
def Int.better_ind {motive: Int → Prop} (n: Int) (zero: motive 0)
    (ind_succ: ∀n, 0 ≤ n → motive n → motive (n + 1))
    (ind_pred: ∀n, n ≤ 0 → motive n → motive (n - 1)): motive n := by
  induction n
  case ofNat i =>
    induction i
    case zero => exact zero
    case succ i' ih =>
      apply ind_succ (Int.ofNat i') ?_ ih
      exact zero_le_ofNat i'
  case negSucc i =>
    induction i
    case zero =>
      exact ind_pred 0 (Int.le_refl _) zero
    case succ i' ih =>
      apply ind_pred (Int.negSucc i') ?_ ih
      omega




-- Auxiliary function for a computable well ordering principle
def computable_founded_aux {P: Nat → Prop} [DecidablePred P] (h: ∃n, P n) (n: Nat) (le: n ≤ h.choose): {n // P n} :=
  if h': P n
  then ⟨n, h'⟩
  else
    have : h.choose - (n + 1) < h.choose - n := by
      have : h.choose ≠ n := by
        intro eq
        subst n
        exact h' (h.choose_spec)
      generalize h.choose = k at *
      refine Nat.sub_succ_lt_self k n ?_
      omega
    computable_founded_aux h (n + 1) (by omega)
termination_by h.choose - n

def computable_founded {P: Nat → Prop} [DecidablePred P] (h: ∃n, P n): {n // P n} :=
  computable_founded_aux h 0 (Nat.zero_le _)



theorem sizeOf_int : (i: Int) → sizeOf i = i.natAbs + if 0 ≤ i then 1 else 0
  | Int.ofNat n => by
    simp [sizeOf, Int._sizeOf_1]
    exact Nat.add_comm 1 n
  | Int.negSucc n => by
    simp [sizeOf, Int._sizeOf_1]
    exact Nat.add_comm 1 n

/--
  Given a function `f` with a decidable image and a known lower bound `lb`,
  this function computes the minimum value of the function `f`

  This could be improved to say that it only needs to be
  decidable whether any *lower bound* is the minimum element.
-/
def minimum_of_lower_bound (f: Int → Int) [∀y: Int, Decidable (∃x, f x = y)] (lb: Int) (hb: ∀x, lb ≤ f x): {b: Int // (∀x, b ≤ f x) ∧ ∃x, f x = b} :=
  if h: ∃x, f x = lb then ⟨lb, hb, h⟩
  else
    minimum_of_lower_bound f (lb + 1) (by
      intro x
      replace h := not_exists.mp h x
      replace hb := hb x
      omega
    )
termination_by f 0 - lb
decreasing_by {
  rw [sizeOf_int, sizeOf_int]
  grind
}


/--
  Returns the least number which is greater than or equal to `bound` and a multiple of `x`
-/
def Int.least_multiple (x bound: Int) : Int := x * (bound / x + if x ∣ bound then 0 else x.sign)

theorem Int.least_multiple_dvd {x bound: Int}: ↑x ∣ Int.least_multiple x bound := by
  unfold Int.least_multiple
  exact Int.dvd_mul_right x _

theorem Int.least_multiple_le {x bound: Int} (hneq: x ≠ 0): bound ≤ Int.least_multiple x bound := by
  unfold Int.least_multiple
  split
  case isTrue h =>
    rw [Int.add_zero, Int.mul_ediv_cancel' h]
    exact Int.le_refl bound
  case isFalse h =>
    rw [Int.mul_add, Int.mul_ediv_self, Int.mul_sign_self]
    suffices bound % x < (↑x: Int).natAbs by omega
    refine emod_lt bound hneq


theorem Int.least_multiple_eq_neg : Int.least_multiple x bound = Int.least_multiple (-x) bound := by
  unfold Int.least_multiple
  simp
  split
  case isTrue =>
    simp [Int.neg_mul_neg]
  case isFalse =>
    simp [← Int.neg_add, Int.neg_mul_neg]

theorem Int.least_multiple_least {x bound: Int} (hneq: x ≠ 0) (n: Int) (h_dvd: ↑x ∣ n) (h_le: bound ≤ n): Int.least_multiple x bound ≤ n := by
  revert x
  suffices ∀x, 0 < x → x ∣ n → Int.least_multiple x bound ≤ n by
    intro x hneq h_dvd
    cases Int.lt_or_gt_of_ne hneq
    case inl h_neg =>
      rw [Int.least_multiple_eq_neg]
      replace h_neg : 0 < -x := by exact Int.neg_pos_of_neg h_neg
      replace h_dvd : (-x) ∣ n := by exact Int.neg_dvd.mpr h_dvd
      exact this (-x) h_neg h_dvd
    case inr h_pos =>
      exact this x h_pos h_dvd

  intro x hlt h_dvd

  unfold Int.least_multiple
  split
  case isTrue h =>
    rw [Int.add_zero, Int.mul_ediv_cancel' h]
    exact h_le
  case isFalse h =>
    replace h_le : bound < n := by
      cases Int.lt_or_eq_of_le h_le
      next => assumption
      next heq =>
        subst heq
        exfalso
        exact h h_dvd
    obtain ⟨k, rfl⟩ := h_dvd
    apply (Int.mul_le_mul_left (by omega)).mpr
    have : bound / x < k := by
      refine (Int.ediv_lt_iff_lt_mul ?_).mpr ?_
      omega
      rw [Int.mul_comm]
      exact h_le
    have : Int.sign x ≤ 1 := by
      unfold Int.sign
      split <;> omega
    omega
