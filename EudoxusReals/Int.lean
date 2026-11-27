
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

/--
`max_between f l u _` returns the maximum natural number in the image of the range `[l u]` under `f`
-/
def max_between (f: Int → Nat) (l u: Int) (h: l ≤ u): Nat :=
  if h₂: l = u then
    f l
  else
  max (f u) (max_between f l (u - 1) (by omega))
termination_by Int.natAbs (u - l)

@[simp]
theorem max_between_self (f: Int → Nat) (u: Int): max_between f u u (Int.le_refl u) = f u := by
  unfold max_between
  rw [dif_pos]
  rfl

/--
  Proves that for any `i` in the interval `[l u]`, `f i ≤ max_between f l u _`

  Should I include multiple versions for the proof of `l ≤ u`?
-/
theorem le_max_between (f: Int → Nat) (l u i: Int) (hl: l ≤ i) (hu: i ≤ u): f i ≤ max_between f l u (Int.le_trans hl hu) :=
  if h₂: l = u then by
    subst h₂
    rw [max_between_self, Int.le_antisymm hl hu]
    exact Nat.le_refl _
  else by
    unfold max_between
    rw [dif_neg h₂]
    if h₃ : u = i then
      subst h₃
      exact Nat.le_max_left (f u) (max_between f l (u - 1) _)
    else
      apply Nat.le_trans ?_ (Nat.le_max_right _ _)
      refine le_max_between f l (u - 1) ?_ ?_ ?_
      assumption
      omega
termination_by Int.natAbs (u - l)

theorem max_between_le (f: Int → Nat) (l u: Int) (hlu: l ≤ u) (m: Nat): (∀i, l ≤ i → i ≤ u → f i ≤ m) → max_between f l u hlu ≤ m := by
  if h₂: l = u then
    subst h₂
    intro h
    have : f l ≤ m := h l (Int.le_refl l) (Int.le_refl l)
    rw [max_between_self]
    exact this
  else
    unfold max_between
    rw [dif_neg h₂]
    intro h
    have hu: f u ≤ m := h u (by omega) (by omega)
    have h_rest := max_between_le f l (u - 1) (by omega) m ?_
    exact Nat.max_le_of_le_of_le hu h_rest
    intro i hli hiu
    refine h i hli ?_
    omega
termination_by Int.natAbs (u - l)

-- theorem max_between_eq (f: Int → Nat) (l u: Int) (hlu: l ≤ u): max_between f l u hlu = (List.foldl (Nat.max) 0 <| List.map (fun (x: Nat) => f ((x: Int) + l)) <| List.range (u - l + 1).natAbs) := by
--   generalize h_len: u - l = len
--   obtain rfl : u = l + len := by omega
--   replace h_len : 0 ≤ len := by omega
--   obtain ⟨len, rfl⟩ : ∃len': Nat, len = len' := by exact Int.eq_ofNat_of_zero_le h_len

--   induction len
--   case zero =>
--     simp
--   case succ len' ih =>
--     clear h_len


/--
  Binary analog of `max_between`, returns the maximum natural number in the image of the square
  `[xl, xu] × [yl × yu]` under `f`.
-/
def max_between₂ (f: Int → Int → Nat) (xl xu yl yu: Int) (hx: xl ≤ xu) (hy: yl ≤ yu): Nat :=
  if h₂: xl = xu then
    max_between (f xl) yl yu hy
  else
    max (
      max_between (f xu) yl yu hy
    ) (
      max_between₂ f xl (xu - 1) yl yu (by omega) hy
    )
termination_by Int.natAbs (xu - xl)

def le_max_between₂ (f: Int → Int → Nat) (xl xu yl yu: Int) (i j: Int) (hxli: xl ≤ i)
  (hixu: i ≤ xu) (hylj: yl ≤ j) (hjyu: j ≤ yu): f i j ≤ max_between₂ f xl xu yl yu (Int.le_trans hxli hixu) (Int.le_trans hylj hjyu) := by
    if h₂: xl = xu then
      unfold max_between₂
      rw [dif_pos h₂]
      subst h₂
      have := Int.le_antisymm hxli hixu
      subst this; clear hxli hixu
      exact le_max_between (f xl) yl yu j hylj hjyu
    else
      unfold max_between₂
      rw [dif_neg h₂]
      if h₃: xu = i then
        subst h₃
        apply Nat.le_trans ?_ (Nat.le_max_left _ _)
        exact le_max_between (f xu) yl yu j hylj hjyu
      else
        apply Nat.le_trans ?_ (Nat.le_max_right _ _)
        refine le_max_between₂ f xl (xu - 1) yl yu i j ?_ ?_ ?_ ?_
        assumption
        omega
        assumption
        assumption
termination_by Int.natAbs (xu - xl)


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
