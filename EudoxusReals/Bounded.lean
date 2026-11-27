
import EudoxusReals.Int

def BoundedBy (f: Int → Int) (b: Nat): Prop := ∀x, (f x).natAbs ≤ b


theorem emod_bounded_by (m: Int) (hneq: m ≠ 0): BoundedBy (· % m) m.natAbs := by
  intro x
  dsimp
  have lt : x % m < m.natAbs := by
    refine Int.emod_lt _ hneq
  have gt: (0: Int) ≤ x % m := by
    exact Int.emod_nonneg x hneq
  omega

/--
A function `f: Int → Int` is bounded if its values cannot get arbitrarily large
-/
def Bounded (f: Int → Int): Prop := ∃bound: Nat, BoundedBy f bound


def Bounded₂ (f: Int → Int → Int): Prop := ∃bound: Nat, ∀x: Int, ∀y:Int, (f x y).natAbs ≤ bound


theorem Bounded_add_Bounded (f g: Int → Int) (hf: Bounded f) (hg: Bounded g): Bounded (fun x => f x + g x) := by
  obtain ⟨bf, hbf⟩ := hf
  obtain ⟨bg, hbg⟩ := hg
  exists bf + bg
  intro x
  have h₁ := hbf x
  have h₂ := hbg x
  dsimp
  omega

theorem Bounded₂_add_Bounded₂ (f g: Int → Int → Int) (hf: Bounded₂ f) (hg: Bounded₂ g): Bounded₂ (fun x y => f x y + g x y) := by
  obtain ⟨bf, hbf⟩ := hf
  obtain ⟨bg, hbg⟩ := hg
  exists bf + bg
  intro x y
  have h₁ := hbf x y
  have h₂ := hbg x y
  dsimp
  omega

theorem comp_Bounded (f g: Int → Int) (hg: Bounded g): Bounded (f ∘ g) := by
  obtain ⟨b, h⟩ := hg
  exists max_between (fun x => Int.natAbs (f x)) (-b) (↑b) (by omega)
  intro x
  dsimp
  replace h := h x
  refine le_max_between (fun x => Int.natAbs (f x)) _ _ (g x) ?_ ?_
  omega
  omega

theorem Bounded_comp (f g: Int → Int) (hf: Bounded f): Bounded (f ∘ g) := by
  obtain ⟨b, hb⟩ := hf
  exists b
  intro x
  dsimp
  exact hb (g x)

theorem Bounded₂_of_comp_Bounded_Bounded (f: Int → Int → Int) (g₁ g₂: Int → Int) (h₁: Bounded g₁)
  (h₂: Bounded g₂): Bounded₂ (fun x y => f (g₁ x) (g₂ y)) := by
  exists max_between₂ (fun x y => Int.natAbs (f x y)) (-h₁.choose) h₁.choose (-h₂.choose) h₂.choose ?_ ?_
  omega
  omega
  intro x y
  dsimp
  have hx₁ := h₁.choose_spec x
  have hx₂ := h₂.choose_spec y
  refine le_max_between₂ (fun x y => Int.natAbs (f x y)) _ _ _ _ (g₁ x) (g₂ y) ?_ ?_ ?_ ?_ <;> omega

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
  If a function `|x * f x|` is bounded by `D * |x| + E` for some constants `D`, `E`, then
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

/--
  The image of the function does not have a maximum
-/
def UnboundedAbove (f: Int → Int): Prop := ∀b: Int, ∃x, b ≤ f x

def BoundedAbove (f: Int → Int): Prop := ∃b: Int, ∀x, f x ≤ b

def UnboundedBelow (f: Int → Int): Prop := ∀b: Int, ∃x, f x ≤ b

def BoundedBelow (f: Int → Int): Prop := ∃b: Int, ∀x, b ≤ f x

def Unbounded (f: Int → Int): Prop := ∀b: Nat, ∃x, b ≤ Int.natAbs (f x)

theorem Unbounded_iff_not_Bounded {f: Int → Int}: Unbounded f ↔ ¬Bounded f := by
  constructor
  intro hu hb
  unfold Unbounded at hu
  rcases hb with ⟨bound, hb⟩
  replace hu := hu bound.succ
  rcases hu with ⟨x, hx⟩
  replace hb := hb x
  omega
  intro hnb
  intro b
  simp [Bounded, BoundedBy] at hnb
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

theorem emod_bounded (m: Int) (hneq: m ≠ 0): Bounded (· % m) := ⟨m.natAbs, emod_bounded_by m hneq⟩


def RightBounded (f: Int → Int): Prop := ∀N, ∃bound, ∀x, N ≤ x → (f x).natAbs ≤ bound

def RightBounded' (f: Int → Int): Prop := ∃N, ∃bound, ∀x, N ≤ x → (f x).natAbs ≤ bound

def RightUnbounded (f: Int → Int): Prop := ∃N, ∀bound, ∃x, N ≤ x ∧ bound ≤ (f x).natAbs


def LeftBounded (f: Int → Int): Prop := ∀N, ∃bound, ∀x, x ≤ N → (f x).natAbs ≤ bound

def LeftBounded' (f: Int → Int): Prop := ∃N, ∃bound, ∀x, x ≤ N→ (f x).natAbs ≤ bound

def LeftUnbounded (f: Int → Int): Prop := ∃N, ∀bound, ∃x, x ≤ N ∧ bound ≤ (f x).natAbs



theorem RightBounded_iff_RightBounded' : RightBounded f ↔ RightBounded' f where
  mp h := by
    exists 0
    exact h 0
  mpr h := by
    intro N'
    obtain ⟨N, b, hN⟩ := h
    by_cases N ≤ N'
    case pos hle =>
      exists b
      intro x hx
      apply hN
      omega
    case neg hlt =>
      simp at hlt
      let M := max b (max_between (fun x => (f x).natAbs) N' N (by omega))
      exists M
      intro x hx
      simp [M]
      by_cases N ≤ x
      case pos hle =>
        calc
          (f x).natAbs ≤ b := by
            apply hN
            assumption
          _ ≤ _ := by exact Nat.le_max_left b _
      case neg hlt =>
        calc
          (f x).natAbs ≤ max_between (fun x => (f x).natAbs) N' N (by omega) := by
            apply le_max_between (fun x => (f x).natAbs) <;> omega
          _ ≤ _ := by
            exact Nat.le_max_right b _

@[simp]
theorem not_right_bounded_iff_right_unbounded {f: Int → Int}: (¬ RightBounded f) ↔ RightUnbounded f := by
  simp [RightBounded, RightUnbounded]
  change (∃N, ∀bound, _) ↔ _
  constructor
  · intro ⟨N, hN⟩
    exists N
    intro bound
    specialize hN bound
    obtain ⟨x, hx, hf⟩ := hN
    exists x, hx
    exact Nat.le_of_lt hf
  · intro ⟨N, hN⟩
    exists N
    intro bound
    specialize hN (bound + 1)
    obtain ⟨x, hx, hf⟩ := hN
    exists x, hx

theorem bounded_of_right_bounded_and_left_bounded {f: Int → Int} (rb: RightBounded f) (lb: LeftBounded f): Bounded f := by
  obtain ⟨rb, hrb⟩ := rb 0
  obtain ⟨lb, hlb⟩ := lb 0
  exists max rb lb
  intro x
  rcases (by omega: 0 ≤ x ∨ x ≤ 0)
  case inl hle =>
    have := hrb x hle
    omega
  case inr hle =>
    have := hlb x hle
    omega

theorem left_bounded_iff_neg_right_bounded {f: Int → Int}: LeftBounded f ↔ RightBounded (fun x => f (-x)) := by
  constructor
  · intro hlb X
    obtain ⟨b, hb⟩ := hlb (-X)
    exists b
    intro x hx
    dsimp
    apply hb
    omega
  · intro hrb X
    obtain ⟨b, hb⟩ := hrb (-X)
    exists b
    intro x hx
    specialize hb (-x) (by omega)
    simpa using hb

theorem LeftBounded_iff_LeftBounded' {f: Int → Int} : LeftBounded f ↔ LeftBounded' f := by
  constructor
  · intro h
    exists 0
    exact h 0
  · intro ⟨N, b, H⟩ R
    by_cases R ≤ N
    case pos hle =>
      exists b
      intro x hx
      exact H x (Int.le_trans hx hle)
    case neg hlt =>
      simp at hlt
      exists max b (max_between (fun x => (f x).natAbs) N R (Int.le_of_lt hlt))
      intro x hx
      by_cases x ≤ N
      case pos hle =>
        apply Nat.le_trans ?_ (Nat.le_max_left _ _)
        exact H x hle
      case neg hlt' =>
        apply Nat.le_trans ?_ (Nat.le_max_right _ _)
        apply le_max_between (fun x => (f x).natAbs) <;> try omega
