
/--
A function `f: Int → Int` is bounded if its values cannot get arbitrarily large
-/
def Bounded (f: Int → Int): Prop := ∃bound: Nat, ∀x, (f x).natAbs ≤ bound
def Bounded₂ (f: Int → Int → Int): Prop := ∃bound: Nat, ∀x: Int, ∀y:Int, (f x y).natAbs ≤ bound


theorem Bounded_add_Bounded (f g: Int → Int) (hf: Bounded f) (hg: Bounded g): Bounded (fun x => f x + g x) := by
  exists hf.choose + hg.choose
  intro x
  have h₁ := hf.choose_spec x
  have h₂ := hg.choose_spec x
  dsimp
  omega

theorem Bounded₂_add_Bounded₂ (f g: Int → Int → Int) (hf: Bounded₂ f) (hg: Bounded₂ g): Bounded₂ (fun x y => f x y + g x y) := by
  exists hf.choose + hg.choose
  intro x y
  have h₁ := hf.choose_spec x y
  have h₂ := hg.choose_spec x y
  dsimp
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

theorem natAbs_le_iff (x: Int) (y: Nat): x.natAbs ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  intro h
  constructor
  omega
  omega
  intro ⟨h₁, h₂⟩
  omega


theorem comp_Bounded (f g: Int → Int) (hg: Bounded g): Bounded (f ∘ g) := by
  exists max_between (fun x => Int.natAbs (f x)) (-hg.choose) (Nat.cast hg.choose) (by omega)
  intro x
  dsimp
  have h := hg.choose_spec x
  refine le_max_between (fun x => Int.natAbs (f x)) _ _ (g x) ?_ ?_
  omega
  omega


theorem Bounded_comp (f g: Int → Int) (hf: Bounded f): Bounded (f ∘ g) := by
  exists hf.choose
  intro x
  dsimp
  exact hf.choose_spec (g x)

theorem Bounded₂_of_comp_Bounded_Bounded (f: Int → Int → Int) (g₁ g₂: Int → Int) (h₁: Bounded g₁)
  (h₂: Bounded g₂): Bounded₂ (fun x y => f (g₁ x) (g₂ y)) := by
  exists max_between₂ (fun x y => Int.natAbs (f x y)) (-h₁.choose) h₁.choose (-h₂.choose) h₂.choose ?_ ?_
  omega
  omega
  intro x y
  dsimp
  have hx₁ := h₁.choose_spec x
  have hx₂ := h₂.choose_spec y
  refine le_max_between₂ (fun x y => Int.natAbs (f x y)) _ _ _ _ (g₁ x) (g₂ y) ?_ ?_ ?_ ?_
  all_goals omega

theorem Bounded₂_comp (f: Int → Int → Int) (g₁ g₂: Int → Int) (hf: Bounded₂ f): Bounded₂ (fun x y => f (g₁ x) (g₂ y)) := by
  exists hf.choose
  intro x y
  dsimp
  exact hf.choose_spec (g₁ x) (g₂ y)

theorem Bounded₂_comp₂ (f: Int → Int → Int) (g₁ g₂: Int → Int → Int) (hf: Bounded₂ f): Bounded₂ (fun x y => f (g₁ x y) (g₂ x y)) := by
  exists hf.choose
  intro x y
  dsimp
  exact hf.choose_spec (g₁ x y) (g₂ x y)

theorem comp₂_Bounded (f: Int → Int → Int) (g: Int → Int) (hg: Bounded g): Bounded₂ (fun x y => g (f x y)) := by
  exists hg.choose
  intro x y
  dsimp
  exact hg.choose_spec (f x y)

theorem comp_Bounded₂ (f: Int → Int) (g: Int → Int → Int) (hg: Bounded₂ g): Bounded₂ (fun x y => f (g x y)) := by
  exists max_between (fun x => Int.natAbs (f x)) (-hg.choose) (hg.choose) ?_
  omega
  intro x y
  dsimp
  have h := hg.choose_spec x y
  apply le_max_between (fun x => Int.natAbs (f x))
  omega
  omega

theorem Bounded_of_Bounded₂ (f: Int → Int → Int) (g₁ g₂: Int → Int) (hf: Bounded₂ f): Bounded (fun x => f (g₁ x) (g₂ x)) := by
  exists hf.choose
  intro x
  exact hf.choose_spec (g₁ x) (g₂ x)



theorem bounded_of_sufficiently_large_bounded (f: Int → Int) (large bound: Nat) (hf: ∀p: Int, large ≤ p.natAbs → (f p).natAbs ≤ bound): Bounded f := by
  exists max bound (max_between (fun x => (f x).natAbs) (-large) large (by omega))
  intro x
  by_cases h: large ≤ x.natAbs
  apply Nat.le_trans _ (Nat.le_max_left _ _)
  exact hf x h
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  apply le_max_between (fun x => (f x).natAbs)
  omega
  omega

/--
  If a function `x * f x` is bounded by `D * x + E` for some constants `D`, `E`, then
  `f` itself must be bounded by a constant.
-/
theorem mul_linearly_bounded_imp_constant_bounded (f: Int → Int) (D E: Nat) (h: ∀p, p.natAbs * (f p).natAbs ≤ D * p.natAbs + E): Bounded f := by
  apply bounded_of_sufficiently_large_bounded f (E + 1) (D + 1)
  intro p hp
  replace h := h p
  have : p.natAbs * (f p).natAbs ≤ p.natAbs * D + p.natAbs := by
    apply Nat.le_trans h
    rw [Nat.mul_comm]
    refine Nat.add_le_add_iff_left.mpr ?_
    omega
  rw (occs := .pos [3]) [← Nat.mul_one p.natAbs] at this
  rw [← Nat.mul_add] at this
  apply (Nat.mul_le_mul_left_iff ?_).mp this
  omega
