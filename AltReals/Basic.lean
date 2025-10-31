
import AltReals.AlmostHomomorphisms

/-- A `PreReal` is a function `f: Int → Int` which is an almost homomorphism.
  Pre-Reals are internally defined as `Subtype AlmostHomo`-/
def PreReal := Subtype AlmostHomo

instance : Equivalence fun x y: PreReal => AlmostEqual x.val y.val where
  refl r := AlmostEqual_refl r.val
  symm h := AlmostEqual_symm h
  trans h₁ h₂ := AlmostEqual_trans h₁ h₂

instance : Setoid PreReal where
  r x y := AlmostEqual x.val y.val
    -- I'm unsure if this long name is the best way to go about this
  iseqv := instEquivalencePreRealAlmostEqualValForallIntAlmostHomo


theorem AlmostEqual_of_eq (x y: PreReal) (h: x = y): x ≈ y := by
  subst h
  exact Setoid.refl x

theorem AlmostEqual_def (x y: PreReal): x ≈ y ↔ Bounded (fun i => x.val i - y.val i) := by
  rfl

/--
  The Real numbers, defined as the type of equivalence classes of almost homomorphisms (`PreReal`s)
-/
def Real: Type := Quotient instSetoidPreReal

/-- Lifts a `PreReal` into it's equivalence class of real numbers-/
def Real.mk (a: PreReal): Real := Quotient.mk instSetoidPreReal a

def Real.liftOn.{u} {β: Sort u} (r: Real) (f: PreReal → β) (h: ∀x y: PreReal, x ≈ y → f x = f y): β :=
  Quotient.liftOn r f h

def Real.liftOn₂.{u} {β: Sort u} (x y: Real) (f: PreReal → PreReal → β) (h: ∀x₁ y₁ x₂ y₂, x₁ ≈ x₂ → y₁ ≈ y₂ → f x₁ y₁ = f x₂ y₂): β :=
  Quotient.liftOn₂ x y f h

def Real.exact {x y: PreReal} (h: Real.mk x = Real.mk y): x ≈ y := Quotient.exact h

def Real.sound {x y: PreReal} (h: x ≈ y): Real.mk x = Real.mk y := Quotient.sound h

theorem Real.propLiftOn {β: Prop} (r: Real) (F: (f: Int → Int) → (hf: AlmostHomo f) → r = Real.mk ⟨f, hf⟩ → β): β := by
  apply Quotient.pliftOn r
  case f =>
    intro a hr
    exact F a.val a.property hr
  intro _ _ _ _ _
  rfl -- Propositions are contractible B)

def Real.add (a b: Real): Real := Real.liftOn₂ a b (
  fun a' b' => Real.mk ⟨(fun x => a'.val x + b'.val x), (
    AlmostHomo_add_AlmostHomo a'.val b'.val a'.property b'.property
  )⟩
) (by
  intro a₁ b₁ a₂ b₂ ha hb
  simp
  apply Real.sound
  rcases ha with ⟨a_bound, a_prop⟩
  rcases hb with ⟨b_bound, b_prop⟩
  exists a_bound + b_bound
  intro x
  replace a_prop := a_prop x
  replace b_prop := b_prop x
  simp
  dsimp only at *
  omega
)

instance : Add Real where
  add := Real.add


def Real.ofNat (n: Nat): Real := Real.mk ⟨fun x => n * x, by
  exists 0
  intro x y
  simp [Int.mul_add]
  omega
⟩

instance : OfNat Real n where
  ofNat := Real.ofNat n

@[simp]
theorem Real.add_def (f g: Int → Int) (hf: AlmostHomo f) (hg: AlmostHomo g): mk ⟨f, hf⟩ + mk ⟨g, hg⟩ = mk ⟨fun x => f x + g x, AlmostHomo_add_AlmostHomo f g hf hg⟩ := by
  apply Real.sound
  apply AlmostEqual_of_eq
  rfl

@[simp]
theorem Real.zero_add (r: Real): 0 + r = r := by
  apply Real.propLiftOn r
  intro f hf hreq
  subst hreq
  unfold OfNat.ofNat instOfNatReal Real.ofNat
  simp

@[simp]
theorem Real.add_zero (r: Real): r + 0 = r := by
  apply Real.propLiftOn r
  intro f hf hreq
  subst hreq
  unfold OfNat.ofNat instOfNatReal Real.ofNat
  simp



theorem Real.add_comm (x y: Real): x + y = y + x := by
  apply Real.propLiftOn x
  intro f hf hxf
  subst hxf
  apply Real.propLiftOn y
  intro g hg hyg
  subst hyg
  simp [Real.add_def]
  apply Real.sound
  apply AlmostEqual_of_eq
  apply Subtype.eq
  funext x
  dsimp
  exact Int.add_comm (f x) (g x)


theorem Real.add_assoc (x y z: Real): (x + y) + z = x + (y + z) := by
  apply Real.propLiftOn x
  intro fx hfx hfx_; subst hfx_
  apply Real.propLiftOn y
  intro fy hfy hfy_; subst hfy_
  apply Real.propLiftOn z
  intro fz hfz hfz_; subst hfz_
  simp [Real.add_def]
  apply Real.sound
  apply AlmostEqual_of_eq
  apply Subtype.eq
  simp
  funext x
  exact Int.add_assoc (fx x) (fy x) (fz x)

def Real.neg (r: Real): Real :=
  Quotient.liftOn r (fun r' => Real.mk ⟨(fun x => -r'.val x), (
    AlmostHomo_neg r'.val r'.property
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

def Real.sub (x y: Real): Real := Real.add x (Real.neg y)

instance : Sub Real where
  sub := Real.sub


theorem Real.add_neg (r: Real): r + -r = 0 := by
  apply Real.propLiftOn r
  intro f hf hrf
  subst hrf
  apply Real.sound
  exists 0
  intro x
  simp
  exact Int.add_right_neg (f x)

theorem Real.sub_eq_add_neg (x y: Real): x - y = x + -y := rfl

def Real.ofInt (n: Int): Real := Real.mk ⟨fun x => n * x, by
  exists 0
  intro x y
  simp [Int.mul_add]
  omega
⟩

theorem Real.ofInt_zero_eq_zero: Real.ofInt 0 = 0 := by
  apply Real.sound
  exists 0
  intro x
  simp

theorem Real.sub_self_eq_zero (x: Real): x - x = 0 := by
  rw [Real.sub_eq_add_neg, Real.add_neg]

theorem Real.eq_iff_sub_eq_zero (x y: Real): x = y ↔ x - y = 0 := by
  constructor
  intro heq
  subst heq
  exact sub_self_eq_zero x
  intro heq
  rw [Real.sub_eq_add_neg] at heq
  replace heq := congrArg (· + y) heq
  simp at heq
  rw [Real.add_assoc, Real.add_comm (-y), Real.add_neg, Real.add_zero] at heq
  exact heq


def Real.mul (x y: Real): Real := Real.liftOn₂ x y (fun a b =>
  Real.mk ⟨fun x => a.val (b.val x), by
    apply AlmostHomo_comp_AlmostHomo
    exact a.property
    exact b.property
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
  mul := Real.mul

@[simp]
theorem Real.mul_one (x: Real): x * 1 = x := by
  refine Real.propLiftOn x ?_
  intro a ha heq
  subst heq
  apply sound
  apply AlmostEqual_of_eq
  simp

@[simp]
theorem Real.one_mul (x: Real): 1 * x = x := by
  refine Real.propLiftOn x ?_
  intro a ha heq
  subst heq
  apply sound
  apply AlmostEqual_of_eq
  simp

theorem Real.mul_assoc (x y z: Real): x * (y * z) = (x * y) * z := by
  refine Real.propLiftOn x ?_
  intro a ha heqa
  refine propLiftOn y ?_
  intro b hb heqb
  refine propLiftOn z ?_
  intro c hc heqc
  subst heqa heqb heqc
  apply sound
  apply AlmostEqual_of_eq
  simp

theorem Real.add_mul (x y z: Real): (x + y) * z = x * z + y * z := by
  refine Real.propLiftOn x ?_
  intro a ha heqa
  refine propLiftOn y ?_
  intro b hb heqb
  refine propLiftOn z ?_
  intro c hc heqc
  subst heqa heqb heqc
  apply sound
  apply AlmostEqual_of_eq
  simp

/--
  This one is very hard to prove!
-/
theorem Real.mul_comm (x y: Real): x * y = y * x := by
  refine propLiftOn x ?_
  intro a ha haeq
  refine propLiftOn y ?_
  intro b hb hbeq
  subst haeq hbeq
  apply sound
  exact AlmostHomo_comp_left_AlmostEqual_comp_right a b ha hb


/-def Real.inv (x: Real): Real := Real.liftOn x (fun f => _

) _
-/
