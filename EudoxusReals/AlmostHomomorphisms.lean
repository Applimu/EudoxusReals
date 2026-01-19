
import EudoxusReals.Bounded
import EudoxusReals.Int

/-- Two functions are said to be almost equal if their pointwise difference is bounded-/
abbrev AlmostEqual (f g: Int → Int): Prop := Bounded (fun x => f x - g x)

theorem AlmostEqual.refl (f: Int → Int): AlmostEqual f f := by
  exists 0
  intro x
  dsimp
  rw [Int.sub_self (f x), Int.natAbs_zero]
  exact Nat.le_refl 0

theorem AlmostEqual.symm {f g: Int → Int}: AlmostEqual f g → AlmostEqual g f := by
  intro ⟨k, hk⟩
  exists k
  intro x
  rw [← Int.natAbs_neg, Int.neg_sub]
  exact hk x

theorem AlmostEqual.trans {f g h: Int → Int}: AlmostEqual f g → AlmostEqual g h → AlmostEqual f h := by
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
  refl := AlmostEqual.refl
  symm := AlmostEqual.symm
  trans := AlmostEqual.trans

abbrev AlmostHomo (f: Int → Int): Prop :=
  ∃bound: Nat, ∀x: Int, ∀y:Int, (f (x + y) - f x - f y).natAbs ≤ bound

@[simp]
def homomorphizer (f: Int → Int) (p q: Int): Int := f (p + q) - f p - f q

theorem fun_add_eq_add_homomorphizer (f: Int → Int) (p q: Int): f (p + q) = f p + f q + homomorphizer f p q := by
  unfold homomorphizer
  omega

theorem AlmostHomo_of_Bounded (f: Int → Int) (hb: Bounded f): AlmostHomo f := by
  exists 3 * hb.choose
  intro x y
  have hxy := hb.choose_spec (x + y)
  have hx := hb.choose_spec x
  have hy := hb.choose_spec y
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
  change Bounded₂ (homomorphizer f) at hf
  change Bounded₂ (homomorphizer g) at hg
  rw [homomorphizer_comp]
  apply Bounded₂_add_Bounded₂
  apply Bounded₂_add_Bounded₂
  exact Bounded₂_comp (homomorphizer f) g g hf
  exact comp_Bounded₂ f (homomorphizer g) hg
  apply Bounded₂_comp₂ (homomorphizer f) _ _ hf

theorem AlmostHomo_ediv (m: Int) : AlmostHomo (fun x => x / m) := by
  by_cases h: m = 0
  case pos =>
    subst h
    apply AlmostHomo_of_Bounded
    exists 0
    simp
  case neg =>
    exists 1
    intro x y
    simp [Int.add_ediv h]
    split <;> simp +arith
    unfold Int.sign
    split <;> decide

theorem AlmostHomo_rat (n m: Int): AlmostHomo (fun x => (n * x) / m) := by
  change AlmostHomo ((fun x => x / m) ∘ (fun x => n * x))
  apply AlmostHomo_comp_AlmostHomo
  exact AlmostHomo_ediv m
  exact AlmostHomo_int n


--- Lemmas for commutativity:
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

theorem AlmostHomo_diff_bounded (f: Int → Int) (hf: AlmostHomo f) (δ: Int): Bounded fun y => f (y + δ) - f y := by
  change Bounded₂ fun x y => (f (x + y) - f x - f y) at hf
  rcases hf with ⟨bound, h⟩
  exists bound + (f δ).natAbs
  intro y
  replace h := h δ y
  simp_all
  rw [Int.add_comm]
  omega




theorem AlmostHomo_Bounded_of_multiples_Bounded (f: Int → Int) (hf: AlmostHomo f) (x: Int) (hneq: x ≠ 0) (h: Bounded fun m => f (m * x)): Bounded f := by
  have heq: f = fun r => f (r % x) + f (r / x * x) + homomorphizer f (r % x) (r / x * x) := by
    funext r
    rw [← fun_add_eq_add_homomorphizer f, Int.mul_comm _ x, Int.emod_add_mul_ediv r x]
  rw [heq]
  apply Bounded_add_Bounded
  apply Bounded_add_Bounded
  apply comp_Bounded f
  exact emod_bounded x hneq
  apply Bounded_comp (fun m => f (m * x)) _ _
  assumption
  exact Bounded_of_Bounded₂ (homomorphizer f) (fun x_1 => x_1 % x) (fun x_1 => x_1 / x * x) hf

#check AlmostHomo_add_of_neg


def Positive (f: Int → Int): Prop := ∀bound, ∃N, ∀x, N ≤ x → bound ≤ f x
def Negative (f: Int → Int): Prop := ∀bound, ∃N, ∀x, N ≤ x → f x ≤ bound

theorem not_Postive_and_Negative (f: Int → Int) (hp: Positive f) (hn: Negative f): False := by
  obtain ⟨N₁, hp⟩ := hp 1
  obtain ⟨N₂, hn⟩ := hn 0
  replace hp := hp (max N₁ N₂) (Int.le_max_left N₁ N₂)
  replace hn := hn (max N₁ N₂) (Int.le_max_right N₁ N₂)
  omega

theorem not_Positive_and_Bounded (f: Int → Int) (hp: Positive f) (hb: Bounded f): False := by
  obtain ⟨bound, hb⟩ := hb
  obtain ⟨N, hp⟩ := hp (bound + 1)
  replace hp := hp N (Int.le_refl _)
  replace hb := hb N
  omega

theorem not_Negative_and_Bounded (f: Int → Int) (hp: Negative f) (hb: Bounded f): False := by
  obtain ⟨bound, hb⟩ := hb
  obtain ⟨N, hp⟩ := hp (-bound - 1)
  replace hp := hp N (Int.le_refl _)
  replace hb := hb N
  omega

theorem neg_Positive (f: Int → Int) (hp: Positive f): Negative fun x => - f x := by
  intro bound
  obtain ⟨N, hN⟩ := hp (-bound)
  exists N
  intro x hle
  simp
  replace hN := hN x hle
  exact Int.neg_le_of_neg_le hN

theorem neg_Negative (f: Int → Int) (hn: Negative f): Positive (fun x => - f x) := by
  intro bound
  obtain ⟨N, hN⟩ := hn (-bound)
  exists N
  intro x hle
  simp
  replace hN := hN x hle
  exact Int.le_neg_of_le_neg hN


theorem AlmostHomo_Positive_of_neg_neg (f: Int → Int) (hf: AlmostHomo f) (h: ∀bound, ∃N, ∀x, x ≤ N → f x ≤ bound): Positive f := by
  intro bound
  replace h := h (-bound - 2 * hf.choose)
  obtain ⟨N, h⟩ := h
  exists -N
  intro x hle
  have hmx := h (- x) (by omega)

  have := AlmostHomo_add_of_neg f hf x

  simp at *
  omega

theorem AlmostHomo_Positive_imp_neg_neg (f: Int → Int) (hf: AlmostHomo f) (hp: Positive f) (bound: Int): ∃N, ∀x, x ≤ N → f x ≤ bound := by
  replace hp := hp (-bound + 2 * hf.choose)
  obtain ⟨N, hN⟩ := hp
  exists -N
  intro x hle
  replace hN := hN (-x) (Int.le_neg_of_le_neg hle)
  have := AlmostHomo_add_of_neg f hf x
  omega



theorem AlmostHomo_Negative_of_neg_pos (f: Int → Int) (hf: AlmostHomo f)
(h: ∀bound, ∃N, ∀x, x ≤ N → bound ≤ f x): Negative f := by
  intro bound
  replace h := h (-bound + 2 * hf.choose)
  obtain ⟨N, h⟩ := h
  exists -N
  intro x hle
  have hmx := h (- x) (by omega)

  have := AlmostHomo_add_of_neg f hf x

  simp at *
  omega

theorem AlmostHomo_Negative_imp_neg_pos (f: Int → Int) (hf: AlmostHomo f) (hn: Negative f) (bound: Int): ∃N, ∀x, x ≤ N → bound ≤ f x := by
  replace hn := hn (-bound - 2 * hf.choose)
  obtain ⟨N, hN⟩ := hn
  exists -N
  intro x hle
  replace hN := hN (-x) (Int.le_neg_of_le_neg hle)
  have := AlmostHomo_add_of_neg f hf x
  omega

theorem AlmostHomo_Negative_iff_neg_pos (f: Int → Int) (hf: AlmostHomo f): Negative f ↔ ∀bound, ∃N, ∀x, x ≤ N → bound ≤ f x := by
  constructor
  exact AlmostHomo_Negative_imp_neg_pos f hf
  exact AlmostHomo_Negative_of_neg_pos f hf

theorem lemma_3 (f: Int → Int) (hf: AlmostHomo f) (D: Nat)
(hu: ∀b, ∃x: Nat, b ≤ f x): ∃M: Int, ∀m: Nat, m ≠ 0 → f (m * M) ≥ (m + 1) * D := by
  let E := hf.choose + D
  obtain ⟨M, hM⟩ := hu (2 * E)

  exists M
  intro m hmneq
  induction m
  case zero => contradiction
  case succ m ih =>
    clear hmneq
    by_cases m = 0
    case pos h =>
      subst h
      simp at *
      calc
        2 * ↑D ≤ (2 * ↑E: Int) := by omega
        2 * ↑E ≤ f _ := hM
    case neg h =>
      replace ih := ih h
      simp [Int.add_mul, Int.add_assoc] at *
      have := hf.choose_spec (m * M) M
      omega

theorem AlmostHomo_Bounded_of_BoundedAbove (f: Int → Int) (hf: AlmostHomo f) (hu: BoundedAbove f): Bounded f := by
  apply Classical.byContradiction
  intro h
  replace h : UnboundedBelow f := by
    rw [← Unbounded_iff_not_Bounded, Unbounded_iff_UnboundedAbove_or_UnboundedBelow, Classical.or_iff_not_imp_left] at h
    apply h
    rw [← Classical.not_not (a := BoundedAbove f), ← UnboundedAbove_iff_not_BoundedAbove] at hu
    assumption
  unfold UnboundedBelow BoundedAbove AlmostHomo at *
  rcases hu with ⟨ub, hu⟩
  have := AlmostHomo_add_of_neg f hf
  replace h := h (-ub - 2 * hf.choose - 1)
  rcases h with ⟨x, hx⟩
  have hu₂ := hu (-x)
  replace this := this x

  omega

theorem AlmostHomo_Bounded_of_BoundedBelow (f: Int → Int) (hf: AlmostHomo f) (hu: BoundedBelow f): Bounded f := by
  have : f = fun x => - - f x := by
    funext x
    exact Int.eq_neg_comm.mp rfl
  rw [this] at ⊢
  replace hu : BoundedAbove fun x => - f x := by
    clear hf this
    rcases hu with ⟨k, hk⟩
    exists -k
    intro x
    replace hk := hk x
    simp only [Int.neg_le_neg_iff, hk]
  replace hf : AlmostHomo (fun x => -f x) := AlmostHomo_neg f hf
  apply comp_Bounded (fun x => - x)
  exact AlmostHomo_Bounded_of_BoundedAbove (fun x => -f x) hf hu



theorem AlmostHomo_zero (f: Int → Int) (hf: AlmostHomo f): (f 0).natAbs ≤ hf.choose := by
  have := hf.choose_spec 0 0
  simp_all

theorem AlmostHomo_preimage_zero_unbounded_imp_Bounded (f: Int → Int) (hf: AlmostHomo f) (h: ∀bound, ∃x, f x = 0 ∧ bound ≤ x.natAbs): Bounded f := by

  apply Classical.byContradiction
  intro hu; rw [← Unbounded_iff_not_Bounded] at hu
  unfold Unbounded at hu
  unfold AlmostHomo at hf
  sorry
  -- h: "For all bounds on the x values, there exists an x larger than the bound which is a zero of f"
  -- hu: "For all bounds on the y values, there exists an f(x) larger than this bound"
  -- hf: "For all x,y, The distance between f(x + y) and f(x) + f(y) is bounded by hf.choose"



theorem AlmostHomo_Unbounded_preimage_bounded (f: Int → Int) (hf: AlmostHomo f) (hu: Unbounded f)
(y: Int): ∃bound, ∀x, f x = y → x.natAbs ≤ bound := by
  apply Classical.byContradiction
  intro h
  simp_all [Unbounded]
  if heq : y = 0 then
    subst heq

    sorry
  else
  -- plan: Choose multiple of y that is larger than hf.choose
  let my := Int.least_multiple y hf.choose

  -- use this  v   to
  have := sublemma_7 f hf


  have ne: Nonempty {x: Int // f x = y} := by
    exists (h 0).choose
    exact (h 0).choose_spec.left
  have := (h 0).choose_spec.right
  have idk : ∀x₁ x₂, f x₁ = y → f x₂ = y → (f (x₁ + x₂) - 2 * y).natAbs ≤ hf.choose := by
    intro x₁ x₂ h₁ h₂
    have := hf.choose_spec x₁ x₂
    omega
  sorry



theorem AlmostHomo_trichotomy (f: Int → Int) (hf: AlmostHomo f): Bounded f ∨ Positive f ∨ Negative f := by
  apply Classical.or_iff_not_imp_right.mpr
  intro h'
  simp at h'
  rcases h' with ⟨hnP, hnN⟩
  rw [AlmostHomo_Negative_iff_neg_pos f hf] at hnN
  simp [Positive] at *
  rcases hnP with ⟨ub₁, h₁⟩
  rcases hnN with ⟨ub₂, h₂⟩
  apply AlmostHomo_Bounded_of_BoundedAbove f hf
  -- there exist infinitely many values x in both directions such that f(x) < max ub₁ ub₂
  apply Classical.byContradiction
  intro h
  simp [BoundedAbove] at h
  obtain ⟨x, hx⟩ := h (max ub₁ ub₂)

  obtain ⟨bound, hb⟩ := AlmostHomo_diff_bounded f hf 1
  simp at hb
  obtain ⟨x, hx⟩ := h (2 * bound + 2 * max ub₁ ub₂); clear h
  sorry







-- Unrelated doodle:

def SufficientlyLarge {α: Type u} [LE α] (P: α → Prop) := ∃large, ∀x, large ≤ x → P x

def SufficientlyLarge_and (P Q: Int → Prop) (large_P: SufficientlyLarge P)
    (large_Q: SufficientlyLarge Q): SufficientlyLarge (fun x => P x ∧ Q x) := by
  rcases large_P with ⟨l₁, h₁⟩
  rcases large_Q with ⟨l₂, h₂⟩
  exists max l₁ l₂
  intro x hx
  constructor
  exact h₁ x (Int.max_le.mp hx).left
  exact h₂ x (Int.max_le.mp hx).right
