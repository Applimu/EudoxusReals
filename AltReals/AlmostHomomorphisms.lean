
import AltReals.Bounded

/-- Two functions are said to be almost equal if their pointwise difference is bounded-/
def AlmostEqual (f g: Int → Int): Prop := Bounded (fun x => f x - g x)

theorem AlmostEqual_refl (f: Int → Int): AlmostEqual f f := by
  exists 0
  intro x
  dsimp
  rw [Int.sub_self (f x), Int.natAbs_zero]
  exact Nat.le_refl 0

theorem AlmostEqual_symm {f g: Int → Int}: AlmostEqual f g → AlmostEqual g f := by
  intro ⟨k, hk⟩
  exists k
  intro x
  rw [← Int.natAbs_neg, Int.neg_sub]
  exact hk x

theorem AlmostEqual_trans {f g h: Int → Int}: AlmostEqual f g → AlmostEqual g h → AlmostEqual f h := by
  rintro ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
  exists b₁ + b₂
  intro x
  replace h₁ := h₁ x
  replace h₂ := h₂ x
  dsimp only at *
  omega

-- Almost Equality is an equivalence relation on `Int → Int` but it isn't really
-- relevant here
instance : Equivalence AlmostEqual where
  refl := AlmostEqual_refl
  symm := AlmostEqual_symm
  trans := AlmostEqual_trans

def AlmostHomo (f: Int → Int): Prop :=
  (∃bound: Nat, ∀x: Int, ∀y:Int, (f (x + y) - f x - f y).natAbs ≤ bound)

@[simp]
def homomorphizer (f: Int → Int) (p q: Int): Int :=
  f (p + q) - f p - f q

theorem fun_add_eq_add_homomorphizer (f: Int → Int) (p q: Int): f (p + q) = f p + f q + homomorphizer f p q := by
  unfold homomorphizer
  omega


theorem AlmostHomo_int (n: Int): AlmostHomo (fun x => n * x) := by
  exists 0
  intro x y
  simp [Int.mul_add, Int.add_comm (n*x)]


theorem AlmostHomo_of_Bounded₂_homomorphizer (f: Int → Int) (h: Bounded₂ (homomorphizer f)): AlmostHomo f := by
  exact h

theorem AlmostHomo_add_AlmostHomo (f g: Int → Int) (hf: AlmostHomo f) (hg: AlmostHomo g): AlmostHomo (fun x => f x + g x) := by
    rcases hf with ⟨bf, hf⟩
    rcases hg with ⟨bg, hg⟩
    exists bf + bg
    intro x y
    replace hf := hf x y
    replace hg := hg x y
    dsimp
    omega

theorem AlmostHomo_neg (f: Int → Int) (hf: AlmostHomo f): AlmostHomo (fun x => -f x) := by
  rcases hf with ⟨k, hk⟩
  exists k
  intro x y
  replace hk := hk x y
  simp only
  omega


theorem homomorphizer_comp (f g: Int → Int): homomorphizer (f ∘ g) = fun x y => homomorphizer f (g x) (g y) + f (homomorphizer g x y) + homomorphizer f (g x + g y) (homomorphizer g x y) := by
  funext x y
  unfold homomorphizer
  simp +arith


theorem AlmostHomo_comp_AlmostHomo (f g: Int → Int) (hf: AlmostHomo f) (hg: AlmostHomo g): AlmostHomo (f ∘ g) := by
  apply AlmostHomo_of_Bounded₂_homomorphizer
  unfold AlmostHomo at *
  replace hf: Bounded₂ (homomorphizer f) := hf
  replace hg: Bounded₂ (homomorphizer g) := hg
  rw [homomorphizer_comp]
  apply Bounded₂_add_Bounded₂
  apply Bounded₂_add_Bounded₂
  exact Bounded₂_comp (homomorphizer f) g g hf
  exact comp_Bounded₂ f (homomorphizer g) hg
  apply Bounded₂_comp₂ (homomorphizer f) _ _ hf


theorem Almost_Homo_rat (n m: Int) (h: m ≠ 0): AlmostHomo (fun x => (n * x) / m) := by
  exists 1
  intro x y
  simp [Int.mul_add]
  rw [Int.add_ediv h]
  have : ((n * x / m + n * y / m + if ↑m.natAbs ≤ n * x % m + n * y % m then m.sign else 0) - n * x / m - n * y / m)
    = if ↑m.natAbs ≤ n * x % m + n * y % m then m.sign else 0 := by
    omega
  rw [this]; clear this
  by_cases hle: ↑m.natAbs ≤ n * x % m + n * y % m
  case pos =>
    rw [if_pos hle]
    clear hle
    cases m
    case ofNat m' =>
      cases m'
      case zero =>
        exact False.elim (h rfl)
      case succ m' =>
        clear h
        exact Nat.le_of_ble_eq_true rfl
    case negSucc m' =>
      clear h
      exact Nat.le_of_ble_eq_true rfl
  case neg =>
    rw [if_neg hle]
    exact Nat.zero_le 1

--- Lemmas for commutativity

theorem AlmostHomo_add_of_neg (f: Int → Int) (hf: AlmostHomo f) (q: Int): (f q + f (-q)).natAbs ≤ 2 * hf.choose := by
  calc
    (f q + f (-q)).natAbs = (f 0 + (-f 0 + f q + f (-q))).natAbs := by
      simp [← Int.add_assoc, Int.add_neg_eq_sub]
    _ ≤ (f 0).natAbs + (-f 0 + f q + f (-q)).natAbs := by
      exact Int.natAbs_add_le (f 0) (-f 0 + f q + f (-q))
    _ = (f (0 + 0) - f 0 - f 0).natAbs + (f 0 - f q - f (-q)).natAbs := by
      simp
      rw [← Int.natAbs_neg]
      simp only [Int.neg_add, Int.neg_neg, Int.add_neg_eq_sub]
    _ ≤ hf.choose + hf.choose := by
      apply Nat.add_le_add ?_ ?_
      exact hf.choose_spec 0 0
      rw [← Int.sub_self q, ← @Int.add_neg_eq_sub q q]
      exact hf.choose_spec q (-q)
    _ = 2 * hf.choose := by
      exact Eq.symm (Nat.two_mul _)

-- |f (1 * q) - f q| = 0 ≤ 0 * hf.choose
-- |f (2 * q) - f q - f q| ≤ hf.choose
-- |f (3 * q) - f (2 * q) - f q| ≤ hf.choose
--> |f (3 * q) - 3 * f q| ≤ 2 * hf.choose


-- |f (0 * q) - 0 * f q| = |f 0| ≤ hf.choose
-- |f (-1 * q) + 1 * f q| ≤ 2 * hf.choose


-- |f (-1 * q) - f (-2 * q) - f q| ≤ hf.choose


-- |f (n * q) - n * f q| ≤ max (n - 1) (-n + 1) * hf.choose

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


#check Nat.strongRecOn

theorem sublemma_7 (f: Int → Int) (hf: AlmostHomo f): ∀p q, (f (p * q) - p * f q).natAbs ≤ (p - 1).natAbs * hf.choose := by
  intro p q
  induction p using Int.better_ind
  case zero =>
    simp
    calc
      (f 0).natAbs = (f (0 + 0) - f 0 - f 0).natAbs := by
        simp
      _ ≤ hf.choose := by
        exact hf.choose_spec 0 0
  case ind_succ p hle ih =>
    have hq := hf.choose_spec (p * q) q
    by_cases hp: p = 0
    case pos => subst hp; simp
    case neg =>
      calc
        (f ((↑p + 1) * q) - (↑p + 1) * f q).natAbs = (f (↑p * q) - ↑p * f q + (f (↑p * q + q) - f (↑p * q) - f q)).natAbs := by
          simp +arith [Int.add_mul]
        (f (↑p * q) - ↑p * f q + (f (↑p * q + q) - f (↑p * q) - f q)).natAbs ≤ (f (↑p * q) - ↑p * f q).natAbs + (f (↑p * q + q) - f (↑p * q) - f q).natAbs := by
          apply Int.natAbs_add_le
        _ ≤ (↑p - 1: Int).natAbs * hf.choose + hf.choose := by
          exact Nat.add_le_add ih hq
        _ ≤ _ := by
          clear ih hq
          rw (occs := .pos [2]) [← Nat.one_mul hf.choose]
          rw [← Nat.add_mul _ _ hf.choose]
          refine Nat.mul_le_mul ?_ (Nat.le_refl _)
          omega
  case ind_pred i hle ih =>
    have fq_add_fnq := AlmostHomo_add_of_neg f hf q
    have hq := hf.choose_spec ((i - 1) * q) q
    calc
      -- rearrange terms
      (f ((i - 1) * q) - (i - 1) * f q).natAbs = (-(f ((i - 1) * q + q) - f ((i - 1) * q) - f q) + (f (i * q) - i * f q)).natAbs := by
        apply congrArg Int.natAbs
        clear hq ih fq_add_fnq
        simp +arith [Int.add_mul, Int.sub_eq_add_neg]
      -- triangle inequalities
      _ ≤ (f ((i - 1) * q + q) - f ((i - 1) * q) - f q).natAbs + (f (i * q) - i * f q).natAbs := by
        rw (occs := .pos [2]) [← Int.natAbs_neg]
        exact Int.natAbs_add_le _ _
      -- Apply known bounds
      _ ≤ hf.choose + (i - 1).natAbs * hf.choose := by
        apply Nat.add_le_add _ _
        exact hq
        exact ih
      _ ≤ (i - 1 - 1).natAbs * hf.choose := by
        rw (occs := .pos [1]) [← Nat.one_mul hf.choose, ← Nat.add_mul]
        apply Nat.mul_le_mul ?_ (Nat.le_refl _)
        omega


theorem lemma_7 (f: Int → Int) (hf: AlmostHomo f): ∀p q, Int.natAbs (p * f q - q * f p) ≤ ((p - 1).natAbs + (q - 1).natAbs) * hf.choose := by
  intro p q
  have h1 := sublemma_7 f hf p q
  have h2 := sublemma_7 f hf q p
  rw [← Int.natAbs_neg, Int.neg_sub] at h1
  rw [Int.mul_comm] at h2
  calc
    (p * f q - q * f p).natAbs = ((p * f q - f (p * q)) + (f (p * q) - q * f p)).natAbs := by
      apply congrArg
      omega
    _ ≤ (p * f q - f (p * q)).natAbs + (f (p * q) - q * f p).natAbs := Int.natAbs_add_le _ _
    _ ≤ (p - 1).natAbs * hf.choose + (q - 1).natAbs * hf.choose := by
      refine Nat.add_le_add ?_ ?_ <;> assumption
    _ = ((p-1).natAbs + (q-1).natAbs) * hf.choose := by exact Eq.symm (Nat.add_mul _ _ _)

theorem AlmostHomo_linearly_bounded_above (f: Int → Int) (hf: AlmostHomo f): ∃A B, ∀x, Int.natAbs (f x) ≤ A * x.natAbs + B := by
  exists (Int.natAbs (f 1)) + hf.choose
  exists hf.choose
  intro p
  have := lemma_7 f hf p 1
  simp at this
  calc
    (f p).natAbs = (p * f 1 - (p * f 1 - f p)).natAbs := by
      congr
      simp +arith
    (p * f 1 - (p * f 1 - f p)).natAbs ≤ (p * f 1).natAbs + (p * f 1 - f p).natAbs := by
      exact Int.natAbs_sub_le _ _
    _ ≤ (f 1).natAbs * p.natAbs + (p-1).natAbs * hf.choose := by
      rw [Int.natAbs_mul, Nat.mul_comm]
      exact Nat.add_le_add_iff_left.mpr this
    _ ≤ (f 1).natAbs * p.natAbs + p.natAbs * hf.choose + hf.choose := by
      rw [Nat.add_assoc]
      apply Nat.add_le_add_iff_left.mpr
      rw (occs := .pos [3]) [← Nat.one_mul hf.choose]
      rw [← Nat.add_mul]
      refine Nat.mul_le_mul_right (Exists.choose hf) ?_
      exact Int.natAbs_sub_le p 1
    _ = _ := by
      simp [Nat.add_mul]
      exact Nat.mul_comm _ _

/--
  This is the magic that proves that the real numbers are commutative under multiplication.

  It is incredibly hard to prove, and i am unsure if this is the best name for it.
-/
theorem AlmostHomo_comp_left_AlmostEqual_comp_right (f g: Int → Int) (hf: AlmostHomo f) (hg: AlmostHomo g): AlmostEqual (f ∘ g) (g ∘ f) := by
  change Bounded (fun v => f (g v) - g (f v))

  have h1 p := lemma_7 f hf (g p) p
  have h2 p := lemma_7 g hg (f p) p

  have h p : p.natAbs * (f (g p) - (g (f p))).natAbs ≤ (2 * (p-1).natAbs + (f p-1).natAbs + (g p-1).natAbs) * max hf.choose hg.choose := by
    replace h1 := h1 p
    replace h2 := h2 p
    calc
      p.natAbs * (f (g p) - (g (f p))).natAbs = (p * f (g p) - g p * f p + (f p * g p - p * g (f p))).natAbs := by
        rw [← Int.natAbs_mul, Int.mul_sub]
        apply congrArg
        rw [Int.mul_comm (f p) (g p)]
        simp +arith
      _ ≤ (p * f (g p) - g p * f p).natAbs + (f p * g p - p * g (f p)).natAbs := by
        exact Int.natAbs_add_le _ _
      _ ≤ ((g p - 1).natAbs + (p - 1).natAbs) * hf.choose + ((f p - 1).natAbs + (p - 1).natAbs) * hg.choose := by
        apply Nat.add_le_add
        rw [← Int.natAbs_neg, Int.neg_sub]
        exact h1
        exact h2
      _ ≤ ((g p - 1).natAbs + (p - 1).natAbs) * max hf.choose hg.choose + ((f p - 1).natAbs + (p - 1).natAbs) * max hf.choose hg.choose := by
        apply Nat.add_le_add
        refine Nat.mul_le_mul ?_ ?_
        exact Nat.le_refl _
        exact Nat.le_max_left (Exists.choose hf) (Exists.choose hg)
        refine Nat.mul_le_mul ?_ ?_
        exact Nat.le_refl _
        exact Nat.le_max_right (Exists.choose hf) (Exists.choose hg)
      _ = _ := by
        rw [← Nat.add_mul]
        apply congrArg (fun x => x * max _ _)
        simp +arith

  clear h1 h2
  have ⟨A₁, A₂, h3⟩ := AlmostHomo_linearly_bounded_above f hf
  have ⟨B₁, B₂, h4⟩ := AlmostHomo_linearly_bounded_above g hg
  have : ∀p, (2 * (p-1).natAbs + (f p -1).natAbs + (g p - 1).natAbs) ≤ (2 + A₁ + B₁) * p.natAbs + (A₂ + B₂ + 4) := by
    intro p
    replace h3 := h3 p
    replace h4 := h4 p
    simp [Nat.add_mul]
    omega

  let D := ((2 + A₁ + B₁) * max hf.choose hg.choose)
  let E := (A₂ + B₂ + 4) * max hf.choose hg.choose

  replace h p: p.natAbs * (f (g p) - g (f p)).natAbs ≤ D * p.natAbs + E := by
    calc
      _ ≤ (2 * (p - 1).natAbs + (f p - 1).natAbs + (g p - 1).natAbs) * max hf.choose hg.choose := h p
      _ ≤ ((2 + A₁ + B₁) * p.natAbs + (A₂ + B₂ + 4)) * max hf.choose hg.choose := by
        apply Nat.mul_le_mul_right
        exact this p
      _ = _ := by
        rw [Nat.mul_right_comm, ← Nat.add_mul]
  clear h3 h4 this

  exact mul_linearly_bounded_imp_constant_bounded _ D E h

#print axioms AlmostHomo_comp_left_AlmostEqual_comp_right


/-
Want:
given an almost homomorphism f

find a g where g (f x) - x bounded and g is an almost homomorphism

or a g where f (g x) - x bounded and g is an almost homomorphism

the bound should measure how non-injective or non-surjective f is


-/

-- f (x + y) - f y - bound ≤ f x ≤ f (x + y) - f y + bound

-- given x find the minimum or maximum of f (x + y) - f y

theorem AlmostHomo_diff_bounded (f: Int → Int) (hf: AlmostHomo f) (x: Int): Bounded fun y => f (x + y) - f y := by
  change Bounded₂ fun x y => (f (x + y) - f x - f y) at hf
  rcases hf with ⟨bound, h⟩
  exists bound + (f x).natAbs
  intro y
  replace h := h x y
  simp_all
  omega

theorem sizeOf_int : (i: Int) → sizeOf i = i.natAbs + if 0 ≤ i then 1 else 0
  | Int.ofNat n => by
    simp [sizeOf, Int._sizeOf_1]
    exact Nat.add_comm 1 n
  | Int.negSucc n => by
    simp [sizeOf, Int._sizeOf_1]
    exact Nat.add_comm 1 n

/--
  Given a function `f` with a known lower bound `lb`, if we can decide whether any `y`
  is in the image of `f`, then this function computes the minimum value of
  the function `f`

  In the future this might be able to be improved if we can say that it only needs to be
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






def UnboundedAbove (f: Int → Int): Prop := ∀b: Int, ∃x, b ≤ f x

def UnboundedBelow (f: Int → Int): Prop := ∀b: Int, ∃x, f x ≤ b

def Unbounded (f: Int → Int): Prop := ∀b: Nat, ∃x, b ≤ Int.natAbs (f x)

theorem Unbounded_iff_not_Bounded (f: Int → Int): Unbounded f ↔ ¬Bounded f := by
  constructor
  intro hu hb
  unfold Unbounded at hu
  unfold Bounded at hb
  rcases hb with ⟨bound, hb⟩
  replace hu := hu bound.succ
  rcases hu with ⟨x, hx⟩
  replace hb := hb x
  omega
  intro hnb
  intro b
  simp [Bounded] at hnb
  replace hnb := hnb b
  rcases hnb with ⟨x, hx⟩
  exists x
  exact Nat.le_of_succ_le hx

theorem Unbounded_iff_UnboundedAbove_or_UnboundedBelow (f: Int → Int): Unbounded f ↔ (UnboundedAbove f ∨ UnboundedBelow f) := by
  constructor
  intro hf
  apply Classical.byContradiction
  intro h
  simp [UnboundedAbove, UnboundedBelow] at h
  rcases h with ⟨⟨b₁, h₁⟩, ⟨b₂, h₂⟩⟩
  have ⟨k, hk⟩ := hf (max b₁.natAbs b₂.natAbs)
  replace h₁ := h₁ k
  replace h₂ := h₂ k
  omega

  intro h
  cases h
  case inl h =>
    intro b
    exists (h b).choose
    have := (h b).choose_spec
    omega
  case inr h =>
    intro b
    exists (h (-b)).choose
    have := (h (-b)).choose_spec
    omega

/-
theorem AlmostHomo_exists_le_multiple (f: Int → Int) (hf: AlmostHomo f) (hu: Unbounded f) (x: Int): ∃m: Int, f x ≤ f (m * x) := by
  apply Classical.byContradiction
  intro h; simp_all
  rw [Unbounded_iff_not_Bounded] at hu
  apply hu; clear hu
  let M := max_between (fun i => (f i).natAbs) (-x.natAbs) x.natAbs (by exact Int.neg_natCast_le_natCast x.natAbs x.natAbs)
  have hM : ∀i, i.natAbs ≤ x.natAbs → f i ≤ M := by
    intro i hi
    unfold M
    let M' := le_max_between (fun i => (f i).natAbs) (-x.natAbs) x.natAbs i (by omega) (by omega)
    omega
  exists x.natAbs * M * hf.choose
  intro r
  replace h := h (r / x)
  --have hr := sublemma_7 f hf x (r / x)
  --have hs := sublemma_7 f hf (r / x) x
  rw [Int.mul_comm _ x] at h -- hs
  calc
    (f r).natAbs = (f (x * (r / x) + r % x)).natAbs := by
      rw (occs := .pos [1]) [← Int.emod_add_ediv_mul r x]
      rw [Int.add_comm, Int.mul_comm]
    _ = (f (x * (r / x)) + f (r % x) + homomorphizer f (x * (r / x)) (r % x)).natAbs := by
      unfold homomorphizer
      simp +arith
    _ ≤ (f (x * (r / x)) + f (r % x)).natAbs + hf.choose := by
      unfold homomorphizer
      omega





theorem AlmostHomo_UnboundedAbove_of_Unbounded (f: Int → Int) (hf: AlmostHomo f) (hu: Unbounded f): UnboundedAbove f := by
  intro bound
  have ⟨x, hx⟩ := hu bound.natAbs
  by_cases bound ≤ f x
  case pos hpos =>
    exists x
  case neg hneg =>
    simp_all
    rcases hf with ⟨k, hk⟩
    replace hx : bound.natAbs ≤ -f x := by omega
    have := sublemma_7 f ⟨k, hk⟩ (-1) x
    simp [Exists.choose, Classical.choose, Classical.indefiniteDescription] at this

    omega
-/
