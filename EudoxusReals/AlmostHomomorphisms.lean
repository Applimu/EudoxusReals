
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

theorem AlmostEqual.comm {f g: Int → Int}: AlmostEqual f g ↔ AlmostEqual g f := by
  constructor <;> intro h <;> exact symm h

/--
  Almost Equality is an equivalence relation on all of `Int → Int`
  If we define `G := (ℤ → ℤ) / ~` to be the abelian group
  of integer functions quotiented out by this relation,
  then this implies that `ℝ ⊆ G`, where `ℝ` is the set of
  all almost-homomorphisms in `G`.


 Though this isn't particularly relevant as we are restricting ourselves
  to `PreReal`s
-/
instance : Equivalence AlmostEqual where
  refl := AlmostEqual.refl
  symm := AlmostEqual.symm
  trans := AlmostEqual.trans

theorem bounded_of_almost_equal_bounded (f g: Int → Int) (hg: Bounded g) (heq: AlmostEqual f g): Bounded f := by
  obtain ⟨b₁, hg⟩ := hg
  obtain ⟨b₂, hfg⟩ := heq
  exists b₁ + b₂
  intro x
  replace hg := hg x
  replace hfg := hfg x
  dsimp at *
  omega

theorem right_bounded_of_almost_equal_right_bounded (f g: Int → Int) (hg: RightBounded g) (heq: AlmostEqual f g): RightBounded f := by
  intro N
  obtain ⟨b₁, hg⟩ := hg N
  obtain ⟨b₂, hfg⟩ := heq
  exists b₁ + b₂
  intro x hle
  replace hf := hg x hle
  replace hfg := hfg x
  dsimp at *
  omega


/--
  States that a function `f` is an almost homomorphism, explicitly bounded by the
  natural number `bound`.
-/
abbrev AlmostHomoBy (f: Int → Int) (bound: Nat): Prop :=
  ∀x y:Int, (f (x + y) - f x - f y).natAbs ≤ bound

theorem AlmostHomoBy_zero_imp_eq_mul_at_one (f: Int → Int) (hf: AlmostHomoBy f 0) (x: Int): f x = x * f 1 := by
  simp [AlmostHomoBy, Int.sub_eq_iff_eq_add] at hf
  have f0 : f 0 = 0 := by
    replace hf := hf 0 0
    simp_all +arith
  have hn: f (-1) = -f 1 := by
    have this := hf 1 (-1)
    simp [f0, ← Int.sub_eq_iff_eq_add] at this
    exact this.symm


  induction x using Int.better_ind
  case zero => simp [f0]
  case ind_succ x hle ind =>
    replace hf := hf x 1
    simp [Int.add_mul, hf, ind, Int.add_comm]
  case ind_pred x hle ind =>
    replace hf := hf x (-1)
    simp [Int.add_mul, Int.sub_eq_add_neg, hf, hn, ind, Int.add_comm]


@[simp]
theorem AlmostHomoBy_zero_iff (f: Int → Int) : AlmostHomoBy f 0 ↔ (∃m, f = (fun x => x * m)) := by
  constructor
  · intro h
    exists f 1
    funext x
    rw [AlmostHomoBy_zero_imp_eq_mul_at_one f h x]
  · rintro ⟨m, rfl⟩
    intro x y
    simp  +arith [Int.add_mul]

theorem AlmostHomoBy_of_BoundedBy (f: Int → Int) (b: Nat) (hb: BoundedBy f b): AlmostHomoBy f (3 * b) := by
  intro x y
  have hxy := hb (x + y)
  have hx := hb x
  have hy := hb y
  omega


theorem AlmostHomoBy_int (n: Int): AlmostHomoBy (fun x => n * x) 0 := by
  intro x y
  simp [Int.mul_add, Int.add_comm (n * x)]


theorem AlmostHomoBy_neg (f: Int → Int) (C: Nat) (hf: AlmostHomoBy f C): AlmostHomoBy (fun x => -f x) C := by
  intro x y
  specialize hf x y
  simp only
  omega

theorem AlmostHomoBy_add_AlmostHomoBy (f g: Int → Int) (C₁ C₂: Nat) (hf: AlmostHomoBy f C₁) (hg: AlmostHomoBy g C₂):
    AlmostHomoBy (fun x => f x + g x) (C₁ + C₂) := by
  intro x y
  replace hf := hf x y
  replace hg := hg x y
  dsimp
  omega


/--
  States `f` is an almost homomorphism, meaning that `f(x + y) - f(x) - f(y)` is
  bounded by some number
-/
abbrev AlmostHomo (f: Int → Int): Prop := ∃bound: Nat, AlmostHomoBy f bound

@[simp]
def homomorphizer (f: Int → Int) (p q: Int): Int := f (p + q) - f p - f q

theorem apply_add_eq_add_homomorphizer (f: Int → Int) (p q: Int): f (p + q) = f p + f q + homomorphizer f p q := by
  unfold homomorphizer
  omega

theorem AlmostHomo_of_Bounded (f: Int → Int) (hb: Bounded f): AlmostHomo f := by
  obtain ⟨b, hb⟩ := hb
  exists 3 * b
  exact AlmostHomoBy_of_BoundedBy f b hb

theorem AlmostHomo_of_almost_equal_almost_homo (f g: Int → Int) (hg: AlmostHomo g) (heq: AlmostEqual f g): AlmostHomo f := by
  obtain ⟨b₁, hg⟩ := hg
  obtain ⟨b₂, hfg⟩ := heq
  exists 3 * b₂ + b₁
  intro x y
  replace hg := hg x y
  have h₁ := hfg x
  have h₂ := hfg y
  have h₃ := hfg (x + y)
  dsimp at *
  omega

theorem AlmostHomo_int (n: Int): AlmostHomo (fun x => n * x) := ⟨0, AlmostHomoBy_int n⟩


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
  exact AlmostHomoBy_neg f k hk

theorem AlmostHomo_sub (f g: Int → Int) (hf: AlmostHomo f) (hg: AlmostHomo g): AlmostHomo (fun x => f x - g x) := by
  rcases hf with ⟨bf, hf⟩
  rcases hg with ⟨bg, hg⟩
  exists bf + bg
  intro x y
  replace hf := hf x y
  replace hg := hg x y
  dsimp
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
    simp [BoundedBy]
  case neg =>
    exists 1
    intro x y
    simp [Int.add_ediv h]
    split <;> simp +arith
    unfold Int.sign
    split <;> decide

theorem AlmostHomo_fdiv (m: Int) : AlmostHomo (fun x => Int.fdiv x m) := by
  apply AlmostHomo_of_almost_equal_almost_homo _ (fun x => x / m)
  exact AlmostHomo_ediv m
  exists 1
  intro x
  simp [Int.fdiv_eq_ediv, Int.sub_eq_add_neg]
  rw [Int.add_comm (x / m), Int.add_neg_cancel_right, Int.natAbs_neg]
  split <;> trivial

theorem AlmostHomo_tdiv (m: Int): AlmostHomo (fun x => Int.tdiv x m) := by
  apply AlmostHomo_of_almost_equal_almost_homo _ (fun x => x / m)
  exact AlmostHomo_ediv m
  exists 1
  intro x
  simp [Int.tdiv_eq_ediv,  Int.sub_eq_add_neg]
  rw [Int.add_comm (x / m), Int.add_neg_cancel_right]
  split
  · trivial
  . unfold Int.sign
    split <;> trivial

theorem AlmostHomo_rat (n m: Int): AlmostHomo (fun x => (n * x) / m) := by
  change AlmostHomo ((fun x => x / m) ∘ (fun x => n * x))
  apply AlmostHomo_comp_AlmostHomo
  exact AlmostHomo_ediv m
  exact AlmostHomo_int n


--- Lemmas for commutativity:
theorem AlmostHomoBy_add_of_neg (f: Int → Int) (bound: Nat) (hf: AlmostHomoBy f bound) (q: Int): (f q + f (-q)).natAbs ≤ 2 * bound := by
  calc
    (f q + f (-q)).natAbs = (f 0 + (-f 0 + f q + f (-q))).natAbs := by
      simp [← Int.add_assoc, Int.add_neg_eq_sub]
    _ ≤ (f 0).natAbs + (-f 0 + f q + f (-q)).natAbs := by
      exact Int.natAbs_add_le (f 0) (-f 0 + f q + f (-q))
    _ = (f (0 + 0) - f 0 - f 0).natAbs + (f 0 - f q - f (-q)).natAbs := by
      simp
      rw [← Int.natAbs_neg]
      simp only [Int.neg_add, Int.neg_neg, Int.add_neg_eq_sub]
    _ ≤ bound + bound := by
      apply Nat.add_le_add ?_ ?_
      exact hf 0 0
      rw [← Int.sub_self q, ← @Int.add_neg_eq_sub q q]
      exact hf q (-q)
    _ = 2 * bound := by
      exact Eq.symm (Nat.two_mul _)


theorem sublemma_7 (f: Int → Int) (C: Nat) (hf: AlmostHomoBy f C): ∀p q, (f (p * q) - p * f q).natAbs ≤ (p - 1).natAbs * C := by
  intro p q
  induction p using Int.better_ind
  case zero =>
    simp
    calc
      (f 0).natAbs = (f (0 + 0) - f 0 - f 0).natAbs := by
        simp
      _ ≤ C := by
        exact hf 0 0
  case ind_succ p hle ih =>
    have hq := hf (p * q) q
    by_cases hp: p = 0
    case pos => subst hp; simp
    case neg =>
      calc
        (f ((↑p + 1) * q) - (↑p + 1) * f q).natAbs = (f (↑p * q) - ↑p * f q + (f (↑p * q + q) - f (↑p * q) - f q)).natAbs := by
          simp +arith [Int.add_mul]
        (f (↑p * q) - ↑p * f q + (f (↑p * q + q) - f (↑p * q) - f q)).natAbs ≤ (f (↑p * q) - ↑p * f q).natAbs + (f (↑p * q + q) - f (↑p * q) - f q).natAbs := by
          apply Int.natAbs_add_le
        _ ≤ (↑p - 1: Int).natAbs * C  + C := by
          exact Nat.add_le_add ih hq
        _ ≤ _ := by
          clear ih hq
          rw (occs := .pos [2]) [← Nat.one_mul C]
          rw [← Nat.add_mul _ _ C]
          refine Nat.mul_le_mul ?_ (Nat.le_refl _)
          omega
  case ind_pred i hle ih =>
    have fq_add_fnq := AlmostHomoBy_add_of_neg f C hf q
    have hq := hf ((i - 1) * q) q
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
      _ ≤ C + (i - 1).natAbs * C := by
        apply Nat.add_le_add _ _
        exact hq
        exact ih
      _ ≤ (i - 1 - 1).natAbs * C := by
        rw (occs := .pos [1]) [← Nat.one_mul C, ← Nat.add_mul]
        apply Nat.mul_le_mul ?_ (Nat.le_refl _)
        omega

theorem lemma_7 (f: Int → Int) (C: Nat) (hf: AlmostHomoBy f C): ∀p q, Int.natAbs (p * f q - q * f p) ≤ ((p - 1).natAbs + (q - 1).natAbs) * C := by
  intro p q
  have h1 := sublemma_7 f C hf p q
  have h2 := sublemma_7 f C hf q p
  rw [← Int.natAbs_neg, Int.neg_sub] at h1
  rw [Int.mul_comm] at h2
  calc
    (p * f q - q * f p).natAbs = ((p * f q - f (p * q)) + (f (p * q) - q * f p)).natAbs := by
      apply congrArg
      omega
    _ ≤ (p * f q - f (p * q)).natAbs + (f (p * q) - q * f p).natAbs := Int.natAbs_add_le _ _
    _ ≤ (p - 1).natAbs * C + (q - 1).natAbs * C := by
      refine Nat.add_le_add ?_ ?_ <;> assumption
    _ = ((p-1).natAbs + (q-1).natAbs) * C := by exact Eq.symm (Nat.add_mul _ _ _)

theorem AlmostHomo_linearly_bounded_above (f: Int → Int) (hf: AlmostHomo f): ∃A B, ∀x, Int.natAbs (f x) ≤ A * x.natAbs + B := by
  obtain ⟨bound, hf⟩ := hf
  exists (Int.natAbs (f 1)) + bound
  exists bound
  intro p
  have := lemma_7 f bound hf p 1
  simp at this
  calc
    (f p).natAbs = (p * f 1 - (p * f 1 - f p)).natAbs := by
      congr
      simp +arith
    (p * f 1 - (p * f 1 - f p)).natAbs ≤ (p * f 1).natAbs + (p * f 1 - f p).natAbs := by
      exact Int.natAbs_sub_le _ _
    _ ≤ (f 1).natAbs * p.natAbs + (p-1).natAbs * bound := by
      rw [Int.natAbs_mul, Nat.mul_comm]
      exact Nat.add_le_add_iff_left.mpr this
    _ ≤ (f 1).natAbs * p.natAbs + p.natAbs * bound + bound := by
      rw [Nat.add_assoc]
      apply Nat.add_le_add_iff_left.mpr
      rw (occs := .pos [3]) [← Nat.one_mul bound]
      rw [← Nat.add_mul]
      refine Nat.mul_le_mul_right bound ?_
      exact Int.natAbs_sub_le p 1
    _ = _ := by
      simp [Nat.add_mul]
      exact Nat.mul_comm _ _

/--
  This is the magic that proves that the real numbers are commutative under multiplication.

  This is named "`AlmostHomo_commutator_bounded`" since it is equivalent to saying that `f ∘ g - g ∘ f` is bounded.
-/
theorem AlmostHomo_commutator_bounded (f g: Int → Int) (hf: AlmostHomo f) (hg: AlmostHomo g): AlmostEqual (f ∘ g) (g ∘ f) := by
  change Bounded (fun v => f (g v) - g (f v))
  obtain ⟨bf, hf⟩ := hf
  obtain ⟨bg, hg⟩ := hg


  have ⟨A₁, A₂, h3⟩ := AlmostHomo_linearly_bounded_above f ⟨bf, hf⟩
  have ⟨B₁, B₂, h4⟩ := AlmostHomo_linearly_bounded_above g ⟨bg, hg⟩
  let D := ((2 + A₁ + B₁) * max bf bg)
  let E := (A₂ + B₂ + 4) * max bf bg

  apply mul_linearly_bounded_imp_constant_bounded _ D E
  intro p
  have h1 := lemma_7 f bf hf (g p) p
  have h2 := lemma_7 g bg hg (f p) p

  calc
    p.natAbs * (f (g p) - (g (f p))).natAbs = (p * f (g p) - g p * f p + (f p * g p - p * g (f p))).natAbs := by
      rw [← Int.natAbs_mul, Int.mul_sub]
      apply congrArg
      rw [Int.mul_comm (f p) (g p)]
      simp +arith
    _ ≤ (p * f (g p) - g p * f p).natAbs + (f p * g p - p * g (f p)).natAbs := by
      exact Int.natAbs_add_le _ _
    _ ≤ ((g p - 1).natAbs + (p - 1).natAbs) * bf + ((f p - 1).natAbs + (p - 1).natAbs) * bg := by
      apply Nat.add_le_add
      rw [← Int.natAbs_neg, Int.neg_sub]
      exact h1
      exact h2
    _ ≤ ((g p - 1).natAbs + (p - 1).natAbs) * max bf bg + ((f p - 1).natAbs + (p - 1).natAbs) * max bf bg := by
      apply Nat.add_le_add
      refine Nat.mul_le_mul ?_ ?_
      exact Nat.le_refl _
      exact Nat.le_max_left bf bg
      refine Nat.mul_le_mul ?_ ?_
      exact Nat.le_refl _
      exact Nat.le_max_right bf bg
    _ = (2 * (p - 1).natAbs + (f p - 1).natAbs + (g p - 1).natAbs) * max bf bg := by
      rw [← Nat.add_mul]
      apply congrArg (fun x => x * max _ _)
      simp +arith
    _ ≤ ((2 + A₁ + B₁) * p.natAbs + (A₂ + B₂ + 4)) * max bf bg := by
      apply Nat.mul_le_mul_right
      replace h3 := h3 p
      replace h4 := h4 p
      simp [Nat.add_mul]
      omega
    _ = _ := by
      rw [Nat.mul_right_comm, ← Nat.add_mul]


/--
  The forward difference by any amount of an almost homomorphism is bounded
  This is a specific case of `AlmostHomo_diff_bounded_bounded`
-/
theorem AlmostHomo_diff_bounded (f: Int → Int) (hf: AlmostHomo f) (δ: Int): Bounded fun y => f (y + δ) - f y := by
  change Bounded₂ fun x y => (f (x + y) - f x - f y) at hf
  rcases hf with ⟨bound, h⟩
  exists bound + (f δ).natAbs
  intro y
  replace h := h δ y
  simp_all
  rw [Int.add_comm]
  omega

/--
  Corresponds to x * (1 + 0) = x
-/
theorem AlmostHomo_diff_bounded_bounded (f δ: Int → Int) (hf: AlmostHomo f) (h_bounded: Bounded δ): Bounded (fun y => f (y + δ y) - f y) := by
  obtain ⟨f_bound, h⟩ := hf
  obtain ⟨bound, hδ⟩ := h_bounded
  let M := max_between (fun x => (f x).natAbs) (-bound) (bound) (by exact Int.neg_natCast_le_natCast bound bound)

  exists f_bound + M
  intro y
  replace h := h y (δ y)
  dsimp at *
  have hle: (f (δ y)).natAbs ≤ M := by
    unfold M
    have := hδ y
    apply le_max_between (fun x => (f x).natAbs) <;> omega

  omega

theorem AlmostHomo_Bounded_of_multiples_Bounded (f: Int → Int) (hf: AlmostHomo f) (x: Int) (hneq: x ≠ 0) (h: Bounded fun m => f (m * x)): Bounded f := by
  have heq: f = fun r => f (r % x) + f (r / x * x) + homomorphizer f (r % x) (r / x * x) := by
    funext r
    rw [← apply_add_eq_add_homomorphizer f, Int.mul_comm _ x, Int.emod_add_mul_ediv r x]
  rw [heq]
  apply Bounded_add_Bounded
  apply Bounded_add_Bounded
  apply comp_Bounded f
  exact emod_bounded x hneq
  apply Bounded_comp (fun m => f (m * x)) _
  assumption
  exact Bounded_of_Bounded₂ (homomorphizer f) (fun x_1 => x_1 % x) (fun x_1 => x_1 / x * x) hf

theorem AlmostHomo_AlmostEqual_of_multiples_almost_equal (f g: Int → Int) (hf: AlmostHomo f) (hg: AlmostHomo g) (x: Int) (hneq: x ≠ 0)
  (heq: AlmostEqual (fun m => f (m * x)) (fun m => g (m * x))): AlmostEqual f g := by
    simp [AlmostEqual] at heq ⊢
    apply AlmostHomo_Bounded_of_multiples_Bounded _ ?_ x hneq heq
    simp [Int.sub_eq_add_neg]
    apply AlmostHomo_add_AlmostHomo _ _ hf
    exact AlmostHomo_neg g hg
