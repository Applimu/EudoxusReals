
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


def UnboundedAbove (f: Int → Int): Prop := ∀b: Int, ∃x, b ≤ f x

def BoundedAbove (f: Int → Int): Prop := ∃b: Int, ∀x, f x ≤ b

def UnboundedBelow (f: Int → Int): Prop := ∀b: Int, ∃x, f x ≤ b

def BoundedBelow (f: Int → Int): Prop := ∃b: Int, ∀x, b ≤ f x

def Unbounded (f: Int → Int): Prop := ∀b: Nat, ∃x, b ≤ Int.natAbs (f x)

theorem Unbounded_iff_not_Bounded {f: Int → Int}: Unbounded f ↔ ¬Bounded f := by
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

theorem UnboundedBelow_iff_not_BoundedBelow {f: Int → Int}: UnboundedBelow f ↔ ¬BoundedBelow f := by
  constructor
  intro hu
  simp [UnboundedBelow, BoundedBelow] at *
  intro bound
  replace hu := hu (bound - 1)
  rcases hu with ⟨k, hk⟩
  exists k
  omega
  intro hu
  simp [UnboundedBelow, BoundedBelow] at *
  intro bound
  replace hu := hu (bound)
  rcases hu with ⟨k, hk⟩
  exists k
  exact Int.le_of_lt hk

theorem Bounded_iff_BoundedAbove_and_BoundedBelow {f: Int → Int}: Bounded f ↔ (BoundedAbove f ∧ BoundedBelow f) := by
  constructor
  rintro ⟨C, h⟩
  constructor
  exists C
  intro x
  replace h := h x
  omega
  exists -C
  intro x
  replace h := h x
  omega
  rintro ⟨⟨ub, hu⟩, ⟨lb, hl⟩⟩
  exists max ub.natAbs lb.natAbs
  intro x
  replace hu := hu x
  replace hl := hl x
  omega

theorem Unbounded_iff_UnboundedAbove_or_UnboundedBelow {f: Int → Int}: Unbounded f ↔ (UnboundedAbove f ∨ UnboundedBelow f) := by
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

theorem UnboundedAbove_iff_not_BoundedAbove {f: Int → Int}: UnboundedAbove f ↔ ¬BoundedAbove f := by
  constructor
  intro h₁
  simp [BoundedAbove]
  intro x
  exists (h₁ (x + 1)).choose
  have := (h₁ (x + 1)).choose_spec
  omega
  intro h b
  simp [BoundedAbove] at h
  replace h := h b
  rcases h with ⟨x, hx⟩
  exists x
  exact Int.le_of_lt hx

theorem UnboundedBelow_of_Unbounded_and_BoundedAbove {f: Int → Int} (hu: Unbounded f) (hb: BoundedAbove f): UnboundedBelow f := by
  rw [UnboundedBelow_iff_not_BoundedBelow]
  rw [Unbounded_iff_not_Bounded] at hu
  intro h
  apply hu; clear hu
  exact Bounded_iff_BoundedAbove_and_BoundedBelow.mpr ⟨hb, h⟩



theorem emod_bounded (m: Int) (hneq: m ≠ 0): Bounded (· % m) := by
  exists m.natAbs
  intro x
  dsimp
  have lt : x % m < m.natAbs := by
    refine Int.emod_lt _ hneq
  have gt: (0: Int) ≤ x % m := by
    exact Int.emod_nonneg x hneq
  omega





theorem Bounded_imp_exists_preimage_unbounded (f: Int → Int) (hb: Bounded f): ∃y, ∀bound, ∃x, f x = y ∧ bound ≤ x.natAbs := by
  -- We assume that the preimage of every {y} is bounded (by the value `(h y).choose`)
  apply Classical.byContradiction
  intro h; simp_all
  rcases hb with ⟨bound, hb⟩
  -- Therefore we can find an M which is the largest value attained in the preimage of [-bound, bound]
  let M := max_between (fun y => (h y).choose) (-bound) bound (Int.neg_natCast_le_natCast bound bound)
  -- Because f is bounded by bound, this means that every x: Int is bounded by M
  have : ∀x: Int, x.natAbs ≤ M := by
    intro x
    replace hb := hb x
    have h₁ := (h (f x)).choose_spec x rfl
    have h₂ := le_max_between (fun y => (h y).choose) (-bound) bound (f x) (by omega) (by omega)

    exact Nat.le_trans (Nat.le_of_lt h₁) h₂
  -- which is obviously rediculous
  replace this := this (M + 1)
  omega

/--
  WARNING: THIS IS A DOODLE AND I SHOULD MOVE THIS OUT OF THIS PROJECT
  This function cannot be computable because we have to know the bounds of the function f
  and we have to be able to decide if a preimage is infinite
-/
noncomputable def smallest_with_infinite_preimage (f: Int → Int) (hb: Bounded f): Int :=
  go (hb.choose) (hb.choose_spec) (-hb.choose) (by omega)
  where go (bound: Nat) (hf: ∀x, (f x).natAbs ≤ bound) (i: Int) (hle: i ≤ bound): Int :=
    open Classical in

    if h: (∀x_bound: Nat, ∃x: Int, f x ≤ i ∧ x_bound ≤ x.natAbs)
    then i
    else

      have : i ≠ bound := by
        simp at h
        rcases h with ⟨x_bound, h⟩
        intro heq; subst heq
        clear hle hb
        replace hf := hf (x_bound + 1)
        replace h := h (x_bound + 1) (by omega)
        omega
      go bound hf (i + 1) (by omega)
    termination_by (bound - i).natAbs
