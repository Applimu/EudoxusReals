
import EudoxusReals.AlmostHomomorphisms
import EudoxusReals.Order

/-
  This file contains the actual implementation of the Eudoxus Reals

  Current Formalization Status:
  Field axioms:
    - [x] Zero
    - [x] One
    - [x] +
    - [x] -
    - [x] *
    - [ ] ⁻¹
    - [x] x + 0 = x
    - [x] x + y = y + x
    - [x] x * 1 = 1 * x = x
    - [x] x * y = y * x
    - [x] x + (-x) = 0
    - [ ] x ≠ 0 → x * (x⁻¹) = 1
    - [x] x * (y + z) = x * y + x * z
    - [x] (x + y) * z = x * z + y * z
  Order Axioms:
    - [ ] ≤
    - [X] <
    - [X] ¬ a < a
    - [X] a < b → b < c → a < c
    - [X] a < b → b < a → False
    - [X] a ≠ b → a < b ∨ b < a
    - [X] 0 ≤ 1
    - [X] 0 ≠ 1
    - [X] a < b → c < d → a + c < b + d
    - [X] 0 < a → 0 < b → 0 < a * b
    - [ ] Completeness
-/


/-- A `PreReal` is a function `f: Int → Int` which is an almost homomorphism.-/
structure PreReal where
  eval : Int → Int
  almost_homo: AlmostHomo eval

@[ext]
def PreReal.eq {a b: PreReal}: a.eval = b.eval → a = b := by
  induction a
  induction b
  case mk.mk a ha b hb =>
  dsimp
  intro rfl
  rfl

instance : CoeFun PreReal (fun _ => Int → Int) where
  coe := PreReal.eval

instance PreReal.eqv : Equivalence fun x y: PreReal => AlmostEqual x y where
  refl r := AlmostEqual.refl r
  symm := AlmostEqual.symm
  trans := AlmostEqual.trans

instance : Setoid PreReal where
  r x y := AlmostEqual x y
  iseqv := PreReal.eqv


theorem AlmostEqual.of_eq (x y: PreReal) (h: x = y): x ≈ y := by
  subst h
  exact Setoid.refl x

theorem AlmostEqual_def (x y: PreReal): x ≈ y ↔ Bounded (fun i => x i - y i) := by
  rfl

/--
  The Real numbers, defined as the type of equivalence classes of almost homomorphisms (`PreReal`s)
-/
abbrev Real: Type := Quotient instSetoidPreReal

namespace Real

/-- Lifts a `PreReal` into it's equivalence class of real numbers-/
def mk (a: PreReal): Real := Quotient.mk instSetoidPreReal a

def liftOn.{u} {β: Sort u} (r: Real) (f: PreReal → β) (h: ∀x y: PreReal, x ≈ y → f x = f y): β :=
  Quotient.liftOn r f h

def liftOn₂.{u} {β: Sort u} (x y: Real) (f: PreReal → PreReal → β) (h: ∀x₁ y₁ x₂ y₂, x₁ ≈ x₂ → y₁ ≈ y₂ → f x₁ y₁ = f x₂ y₂): β :=
  Quotient.liftOn₂ x y f h

def exact {x y: PreReal} (h: mk x = mk y): x ≈ y := Quotient.exact h

def sound {x y: PreReal} (h: x ≈ y): mk x = mk y := Quotient.sound h

theorem ind {motive : Real → Prop} (F: (f: Int → Int) → (hf: AlmostHomo f) → motive (Real.mk ⟨f, hf⟩)) (r: Real): motive r := by
  induction r using Quotient.ind
  case a r =>
  exact F r r.almost_homo

def add (a b: Real): Real := liftOn₂ a b (
  fun a' b' => mk ⟨(fun x => a' x + b' x), (
    AlmostHomo_add_AlmostHomo a' b' a'.almost_homo b'.almost_homo
  )⟩
) (by
  intro a₁ b₁ a₂ b₂ ha hb
  apply Real.sound
  rcases ha with ⟨a_bound, a_prop⟩
  rcases hb with ⟨b_bound, b_prop⟩
  exists a_bound + b_bound
  intro x
  replace a_prop := a_prop x
  replace b_prop := b_prop x
  dsimp at *
  omega
)

instance : Add Real where
  add := Real.add

def ofNat (n: Nat): Real := Real.mk ⟨fun x => n * x, by
  exists 0
  intro x y
  simp [Int.mul_add]
  omega
⟩

instance : OfNat Real n where
  ofNat := ofNat n

theorem zero_def : 0 = Real.mk ⟨fun _ => 0, by
  exists 0
  intro _ _
  simp
⟩ := by
  apply Real.sound
  exists 0
  simp [BoundedBy]

theorem one_def : 1 = Real.mk ⟨fun x => x, by
  exists 0
  simp +arith [AlmostHomoBy]
⟩ := by
  apply Real.sound
  exists 0
  simp [BoundedBy]

theorem zero_neq_one : (0 : Real) ≠ 1 := by
  intro heq
  replace heq := Real.exact heq
  simp at heq
  obtain ⟨N, hN⟩ := heq
  simp at hN
  replace hN := hN (N + 1)
  dsimp at hN
  omega

@[simp]
theorem add_def (f g: Int → Int) (hf: AlmostHomo f) (hg: AlmostHomo g): mk ⟨f, hf⟩ + mk ⟨g, hg⟩ = mk ⟨fun x => f x + g x, AlmostHomo_add_AlmostHomo f g hf hg⟩ := by
  apply Real.sound
  apply AlmostEqual.of_eq
  rfl

@[simp]
theorem zero_add (r: Real): 0 + r = r := by
  induction r using ind
  unfold OfNat.ofNat instOfNat Real.ofNat
  simp

@[simp]
theorem add_zero (r: Real): r + 0 = r := by
  induction r using ind
  unfold OfNat.ofNat instOfNat Real.ofNat
  simp

theorem add_comm (x y: Real): x + y = y + x := by
  induction x using ind
  case F f hf =>
  induction y using ind
  case F g hg =>
  simp [Real.add_def]
  apply Real.sound
  apply AlmostEqual.of_eq
  apply PreReal.eq
  funext x
  dsimp
  exact Int.add_comm (f x) (g x)


theorem add_assoc (x y z: Real): (x + y) + z = x + (y + z) := by
  induction x using ind
  induction y using ind
  induction z using ind
  case F.F.F fx _ fy _ fz _ =>
  simp [Real.add_def]
  apply Real.sound
  apply AlmostEqual.of_eq
  ext x
  exact Int.add_assoc (fx x) (fy x) (fz x)

def neg (r: Real): Real :=
  Quotient.liftOn r (fun r' => Real.mk ⟨(fun x => -r' x), (
    AlmostHomo_neg r' r'.almost_homo
  )⟩) (by
    intro a b hab
    dsimp
    apply Real.sound
    rcases hab with ⟨bound, hab⟩
    exists bound
    intro x
    simp
    rw [← Int.natAbs_neg, Int.neg_add, Int.neg_neg, ← Int.sub_eq_add_neg]
    exact hab x
  )

instance : Neg Real where
  neg := Real.neg

def sub (x y: Real): Real := x + (-y)

instance : Sub Real where
  sub := sub

theorem sub_eq_add_neg (x y: Real): x - y = x + -y := rfl

@[simp]
theorem add_right_neg (r: Real): r + -r = 0 := by
  induction r using ind
  case F f _ =>
  apply Real.sound
  exists 0
  intro x
  simp
  exact Int.add_right_neg (f x)

@[simp]
theorem neg_zero: -(0: Real) = 0 := by
  rw [← zero_add (-0), add_right_neg]

@[simp]
theorem sub_zero (x: Real): x - 0 = x := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

@[simp]
theorem zero_sub (x: Real): 0 - x = - x := by
  rw [sub_eq_add_neg, zero_add]

@[simp]
theorem add_left_neg (r: Real): -r + r = 0 := by
  rw [add_comm, add_right_neg]

theorem add_right_inj (x y z: Real): x + z = y + z → x = y := by
  intro heq
  suffices x + 0 = y + 0 by
    rw [add_zero, add_zero] at this
    exact this
  rw [← add_right_neg z, ← add_assoc, ← add_assoc, heq]


@[simp]
theorem neg_add (x y: Real) : -(x + y) = -x + -y := by
  apply add_right_inj _ _ (x + y)
  rw [add_left_neg, add_assoc, add_comm, add_comm x y, ← add_assoc, add_left_neg, zero_add, add_right_neg]

@[simp]
theorem neg_neg (x: Real): - - x = x := by
  apply add_right_inj _ _ (-x)
  simp

@[simp]
theorem neg_sub (x y: Real) : -(y - x) = x - y := by
  simp [sub_eq_add_neg]
  rw [add_comm]

def ofInt (n: Int): Real := Real.mk ⟨fun x => n * x, AlmostHomo_int n⟩

theorem ofInt_zero_eq_zero: ofInt 0 = 0 := by
  apply sound
  exists 0
  intro x
  simp

@[simp]
theorem sub_self_eq_zero (x: Real): x - x = 0 := by
  rw [sub_eq_add_neg, add_right_neg]

theorem eq_iff_sub_eq_zero (x y: Real): x = y ↔ x - y = 0 := by
  constructor
  intro heq
  subst heq
  exact sub_self_eq_zero x
  intro heq
  rw [sub_eq_add_neg] at heq
  replace heq := congrArg (· + y) heq
  simp at heq
  rw [add_assoc, add_comm (-y), add_right_neg, add_zero] at heq
  exact heq

@[simp]
theorem sub_eq_zero_iff (x y: Real): x - y = 0 ↔ x = y := by
  exact Iff.symm (eq_iff_sub_eq_zero x y)


def mul (x y: Real): Real := liftOn₂ x y (fun a b =>
  Real.mk ⟨fun x => a (b x), by
    apply AlmostHomo_comp_AlmostHomo
    exact a.almost_homo
    exact b.almost_homo
  ⟩
) (by
  intro ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ ⟨x₂, hx₂⟩ ⟨y₂, hy₂⟩ hxeq hyeq
  dsimp
  refine sound ?_
  rw [AlmostEqual_def]
  change Bounded (fun v => x₁ (y₁ v) - x₂ (y₂ v))
  change Bounded (fun v => x₁ v - x₂ v) at hxeq
  change Bounded (fun v => y₁ v - y₂ v) at hyeq
  change Bounded₂ (fun u v => x₁ (u + v) - x₁ u - x₁ v) at hx₁
  have : (fun v => x₁ (y₁ v) - x₂ (y₂ v)) = fun v => (x₁ (y₂ v + (y₁ v - y₂ v)) - x₁ (y₂ v) - x₁ (y₁ v - y₂ v)) + (x₁ (y₂ v) - x₂ (y₂ v)) + x₁ (y₁ v - y₂ v) := by
    funext v
    simp +arith
  rw [this]; clear this hy₁ hx₂ hy₂
  apply Bounded_add_Bounded
  apply Bounded_add_Bounded

  apply Bounded_of_Bounded₂ (fun u v => x₁ (u + v) - x₁ u - x₁ v) y₂ (fun v => y₁ v - y₂ v) hx₁
  apply Bounded_comp fun v => x₁ v - x₂ v
  assumption
  apply comp_Bounded x₁
  exact hyeq
)

instance : Mul Real where
  mul := mul

@[simp]
theorem mul_one (x: Real): x * 1 = x := by
  induction x using ind
  apply sound
  apply AlmostEqual.of_eq
  simp

@[simp]
theorem one_mul (x: Real): 1 * x = x := by
  induction x using ind
  apply sound
  apply AlmostEqual.of_eq
  simp

theorem mul_assoc (x y z: Real): x * (y * z) = (x * y) * z := by
  induction x using ind
  induction y using ind
  induction z using ind
  apply sound
  apply AlmostEqual.of_eq
  simp

theorem add_mul (x y z: Real): (x + y) * z = x * z + y * z := by
  induction x using ind
  induction y using ind
  induction z using ind
  apply sound
  apply AlmostEqual.of_eq
  simp

/--
  This one is very hard to prove!
-/
theorem mul_comm (x y: Real): x * y = y * x := by
  induction x using ind
  induction y using ind
  case F.F a ha b hb =>
  apply sound
  apply AlmostHomo_commutator_bounded a b ha hb


theorem mul_add (x y z: Real): x * (y + z) = x * y + x * z := by
  rw [mul_comm x, add_mul, mul_comm x, mul_comm x]


@[simp]
theorem zero_mul (x: Real): 0 * x = 0 := by
  calc
    0 * x = 0 * x + 0 := by rw [add_zero]
    _ = 0 * x + (0 * x + -(0 * x)) := by rw [add_right_neg]
    _ = (0 * x + 0 * x) + -(0 * x) := by rw [add_assoc]
    _ = (0 + 0) * x + -(0 * x) := by rw [← add_mul]
    _ = 0 * x + -(0 * x) := by rw [add_zero]
    _ = 0 := by exact add_right_neg (0 * x)

@[simp]
theorem mul_zero (x: Real): x * 0 = 0 := by
  rw [mul_comm, zero_mul]


theorem neg_mul (x y: Real): (-x) * y = - (x * y) := by
  apply add_right_inj _ _ (x * y)
  rw [← add_mul, add_left_neg, add_left_neg, zero_mul]

theorem mul_neg (x y: Real): x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]


def isPositive (x: Real): Prop := Real.liftOn x (fun f => Positive f.eval) (by
  intro x y heq
  simp
  constructor <;> intro hP
  · exact Positive_of_AlmostEqual_Positive x.eval y.eval hP heq
  · exact Positive_of_AlmostEqual_Positive y.eval x.eval hP heq.symm
)

@[simp]
theorem isPositive_mk (f: PreReal): isPositive (mk f) ↔ Positive f.eval := by
  simp [isPositive, Real.mk, Real.liftOn, Quotient.mk]

theorem not_isPositive_zero : ¬isPositive 0 := by
  intro hP
  simp [isPositive] at hP
  unfold OfNat.ofNat instOfNat Real.ofNat at hP
  simp [mk, liftOn, Quotient.liftOn, Quotient.mk, Quot.liftOn] at hP
  specialize hP 1
  obtain ⟨N, hN⟩ := hP
  specialize hN N (Int.le_refl N)
  simp at hN

theorem isPositive_one : isPositive 1 := by
  unfold OfNat.ofNat instOfNat Real.ofNat
  simp [isPositive, mk, Quotient.mk, liftOn, Quotient.liftOn, Quot.liftOn]
  intro bound
  exists bound
  simp

theorem not_isPositive_neg_one : ¬isPositive (-1) := by
  unfold OfNat.ofNat instOfNat Real.ofNat Real.instNeg
  simp [isPositive, mk, Quotient.mk, liftOn, Quotient.liftOn, Quot.liftOn, neg]
  change ¬ Positive (fun x => -x)
  intro hP
  specialize hP 0
  obtain ⟨N, hN⟩ := hP
  simp at hN
  specialize hN (max N 1) (by omega)
  omega


theorem isPositive_add_isPositive (x y: Real): isPositive x → isPositive y → isPositive (x + y) := by
  induction x using Real.ind
  induction y using Real.ind
  next f hf g hg =>
  -- simp [isPositive, Real.mk, liftOn, Quotient.liftOn, Quotient.mk, Quot.liftOn]
  intro f_pos g_pos
  change Positive _ at f_pos g_pos ⊢
  dsimp at *
  intro bound
  specialize f_pos (max bound 0)
  specialize g_pos (max bound 0)
  obtain ⟨N₁, hN₁⟩ := f_pos
  obtain ⟨N₂, hN₂⟩ := g_pos
  exists max N₁ N₂
  intro x hx
  specialize hN₁ x (by omega)
  specialize hN₂ x (by omega)
  dsimp
  omega

theorem isPositive_mul_isPositive (x y: Real): isPositive x → isPositive y → isPositive (x * y) := by
  induction x using Real.ind
  induction y using Real.ind
  next f hf g hg =>
  intro f_pos g_pos
  change Positive _ at f_pos g_pos ⊢
  dsimp at *
  change Positive (f ∘ g)
  exact Positive_comp_Positive f g f_pos g_pos

theorem not_isPositive_and_isPositive_neg (x: Real): isPositive x → isPositive (-x) → False := by
  intro hx hmx
  apply not_isPositive_zero
  rw [← add_right_neg x]
  exact isPositive_add_isPositive x (-x) hx hmx

theorem ne_zero_imp_isPositive_or_isPositive_neg (x: Real): x ≠ 0 → isPositive x ∨ isPositive (-x) := by
  induction x using Real.ind
  case F f hf =>
  intro hneq
  unfold OfNat.ofNat instOfNat Real.ofNat at hneq
  replace hneq := hneq ∘ Real.sound
  change ¬AlmostEqual f (fun x => 0 * x) at hneq
  change Positive _ ∨ Positive _
  simp [AlmostEqual] at *
  exact not_bounded_imp_Positive_or_neg_Positive f hf hneq


def lt (x y: Real): Prop := isPositive (y - x)

instance : LT Real where
  lt := lt

@[simp]
theorem zero_lt_one: (0: Real) < 1 := by
  unfold LT.lt instLT lt
  simp
  exact isPositive_one

@[simp]
theorem lt_irrefl (x: Real): ¬x < x := by
  unfold LT.lt instLT lt
  simp
  exact not_isPositive_zero

theorem lt_trans (x y z: Real): x < y → y < z → x < z := by
  intro h₁ h₂
  change (y - x).isPositive at h₁
  change (z - y).isPositive at h₂
  change (z - x).isPositive
  have h := isPositive_add_isPositive _ _ h₁ h₂
  rw [add_comm, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-y), add_left_neg, zero_add, ← sub_eq_add_neg] at h
  exact h

theorem lt_imp_add_lt_add_right (x y z: Real): x < y → x + z < y + z := by
  intro (h: (y - x).isPositive)
  change (y + z - (x + z)).isPositive
  rw [sub_eq_add_neg, neg_add, add_comm (-x) (-z), add_assoc, ← add_assoc (z), add_right_neg, zero_add, ← sub_eq_add_neg]
  exact h

@[simp ←]
theorem zero_lt_iff_isPositive (x: Real) : 0 < x ↔ isPositive x := by
  change (x - 0).isPositive ↔ x.isPositive
  rw [sub_zero]

theorem pos_of_pos_mul_pos (x y: Real): 0 < x → 0 < y → 0 < x * y := by
  simp only [zero_lt_iff_isPositive]
  exact isPositive_mul_isPositive x y

theorem lt_antisymm (x y: Real): x < y → y < x → False := by
  change (y - x).isPositive → (x - y).isPositive → False
  rw [← neg_sub x]
  exact not_isPositive_and_isPositive_neg (y - x)

theorem lt_or_gt_of_ne (x y: Real): x ≠ y → x < y ∨ y < x := by
  intro hne
  change (y - x).isPositive ∨ (x - y).isPositive
  rw [← neg_sub x y]
  refine ne_zero_imp_isPositive_or_isPositive_neg (y - x) ?_
  intro heq
  rw [sub_eq_zero_iff] at heq
  subst heq
  exact hne rfl

end Real
