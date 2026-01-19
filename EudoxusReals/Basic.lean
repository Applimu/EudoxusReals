
import EudoxusReals.AlmostHomomorphisms

/-
  This file contains the actual implementation of the Eudoxus Reals

  Axioms I need to prove:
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
    - [ ] <
    - [ ] a ≤ a
    - [ ] a ≤ b → b ≤ c → a ≤ c
    - [ ] a ≤ b → b ≤ a → a = b
    - [ ] ¬ (a ≥ b) ↔ a < b
    - [ ] 0 < 1
    - [ ] a ≤ b → c ≤ d → a + c ≤ b + d
    - [ ] 0 ≤ a → 0 ≤ b → 0 ≤ a * b
    - [ ] Completeness
      Could either do
        - l.u.b property (supremums)
        - every dedekind cut has a real numbers
        - 



-/


/-- A `PreReal` is a function `f: Int → Int` which is an almost homomorphism.
  Pre-Reals are internally defined as `Subtype AlmostHomo`-/
structure PreReal where
  eval : Int → Int
  almost_homo: AlmostHomo eval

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
  apply PreReal.eq
  simp
  funext x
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

@[simp]
theorem add_neg (r: Real): r + -r = 0 := by
  induction r using ind
  case F f _ =>
  apply Real.sound
  exists 0
  intro x
  simp
  exact Int.add_right_neg (f x)

theorem sub_eq_add_neg (x y: Real): x - y = x + -y := rfl

def ofInt (n: Int): Real := Real.mk ⟨fun x => n * x, by
  exists 0
  intro x y
  simp [Int.mul_add]
  omega
⟩

theorem ofInt_zero_eq_zero: ofInt 0 = 0 := by
  apply sound
  exists 0
  intro x
  simp

theorem sub_self_eq_zero (x: Real): x - x = 0 := by
  rw [sub_eq_add_neg, add_neg]

theorem eq_iff_sub_eq_zero (x y: Real): x = y ↔ x - y = 0 := by
  constructor
  intro heq
  subst heq
  exact sub_self_eq_zero x
  intro heq
  rw [sub_eq_add_neg] at heq
  replace heq := congrArg (· + y) heq
  simp at heq
  rw [add_assoc, add_comm (-y), add_neg, add_zero] at heq
  exact heq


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
  apply AlmostHomo_comp_left_AlmostEqual_comp_right a b ha hb


theorem mul_add (x y z: Real): x * (y + z) = x * y + x * z := by
  rw [mul_comm x, add_mul, mul_comm x, mul_comm x]

/-
def inv (x: Real): Real := liftOn x (fun f => _

) _
-/


end Real
