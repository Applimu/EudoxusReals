import EudoxusReals.AlmostHomomorphisms


/--
  Defined as "For every bound `bound`, `f x` will be larger than `bound` for
  sufficiently large `x`
-/
def Positive (f: Int → Int): Prop := ∀bound, ∃N, ∀x, N ≤ x → bound ≤ f x

/--
  Defined as "For every bound `bound`, `f x` will be less than `bound` for
  sufficiently large `x`
-/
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

theorem AlmostHomo_Bounded_of_right_bounded (f: Int → Int) (hf: AlmostHomo f) (r_bounded: RightBounded f): Bounded f := by
  obtain ⟨b, h⟩ := r_bounded 0
  obtain ⟨b₂, hf⟩ := hf
  exists 2 * b₂ + b
  intro n

  have add_neg := AlmostHomoBy_add_of_neg f b₂ hf n.natAbs
  have fn := h n.natAbs (by omega)
  (obtain h' | h' : n.natAbs = n ∨ n.natAbs = -n := by omega)
  <;> (
    simp [h'] at add_neg fn
    omega
  )

theorem Positive_of_AlmostEqual_Positive (f g: Int → Int) (f_pos: Positive f) (almost_eq: AlmostEqual f g): Positive g := by
  intro bound
  obtain ⟨D, hD⟩ := almost_eq
  dsimp [BoundedBy] at hD
  obtain ⟨N, hN⟩ := f_pos (bound + D)
  exists N
  intro x hle
  replace hN := hN x hle
  replace hD := hD x
  omega

theorem Positive_comp_Positive (f g: Int → Int) (f_pos: Positive f) (g_pos: Positive g): Positive (f ∘ g) := by
  intro bound
  obtain ⟨N₁, hN₁⟩ := f_pos bound
  obtain ⟨N₂, hN₂⟩ := g_pos N₁
  exists N₂
  intro x₀ hx₀
  apply hN₁
  apply hN₂ x₀ hx₀


theorem int_mul_Positive (n: Int) (hn: 1 ≤ n): Positive (fun x => n * x) := by
  intro bound
  exists max (bound / n + 1) 0
  intro x hx
  dsimp
  rcases (by omega: bound ≤ 0 ∨ 0 < bound) with h_bound  | h_bound
  · suffices 0 ≤ n * x by omega
    refine Int.mul_nonneg ?_ ?_ <;> omega
  . calc
      bound ≤ n * (bound / n + 1) := by
        rw [Int.mul_add]
        suffices bound - n ≤ (n * (bound / n)) + bound % n - bound % n by omega
        rw [Int.mul_ediv_add_emod]
        have := Int.emod_lt bound (b := n) (by omega)
        omega
      _ ≤ n * x := by
        refine Int.mul_le_mul_of_nonneg_left ?_ ?_ <;> omega



theorem AlmostHomo_Positive_of_multiples_positive (f: Int → Int)
  (hf: AlmostHomo f) (x₀: Int) (hx₀: 0 < x₀) (h_multiples: Positive (fun x => f (x * x₀))): Positive f := by
  apply Positive_of_AlmostEqual_Positive (fun x => f (x₀ * (x / x₀)))
  · intro bound
    obtain ⟨N, hN⟩ := h_multiples bound
    exists N * x₀
    intro x hx
    dsimp at ⊢ hN
    rw [Int.mul_comm]
    apply hN
    exact (Int.le_ediv_iff_mul_le hx₀).mpr hx
  · apply AlmostHomo_AlmostEqual_of_multiples_almost_equal (x := x₀)
    · apply AlmostHomo_comp_AlmostHomo
      · exact hf
      · apply AlmostHomo_comp_AlmostHomo (x₀ * ·) (· / x₀)
        · exact AlmostHomo_int x₀
        · exact AlmostHomo_ediv x₀
    · exact hf
    · omega
    · exists 0
      intro x
      simp [Int.mul_ediv_cancel x (by omega: x₀ ≠ 0)]
      rw [Int.mul_comm, Int.sub_self]


theorem AlmostHomoBy_gt_bound_imp_multiples_positive (f: Int → Int) (C: Nat) (hC: AlmostHomoBy f C)
    (x₀: Int) (hfx₀: 2 * C ≤ f x₀) (n: Int) (hn: 0 < n): n * C - C ≤ f (n * x₀) := by
  by_cases 0 < C
  case neg heq =>
    obtain rfl: C = 0 := by omega
    simp at *
    obtain ⟨m, rfl⟩ := hC
    simp at *
    rw [Int.mul_assoc]
    refine Int.mul_nonneg ?_ ?_ <;> omega

  case pos C_lt =>


  have lemma := sublemma_7 f C hC n x₀
  have hn' : ((n - 1: Int).natAbs) * C ≤ n * C + C := by
    calc
    (n-1: Int).natAbs * C ≤ (n + 1) * C := by
      refine Int.mul_le_mul_of_nonneg_right ?_ ?_
      omega
      omega
    _ = _ := by
      rw [Int.add_mul, Int.one_mul]

  replace lemma: n * (f x₀ - C) - C  ≤ f (n * x₀) := by
    rw [Int.mul_sub n]
    omega

  have : n * C ≤ n * (f x₀ - C) := by
    refine Int.mul_le_mul_of_nonneg_left ?_ ?_ <;> omega

  replace hn : (f x₀ - C) ≤ n * (f x₀ - C) := by
    rw (occs := [1]) [← Int.one_mul (f x₀ - C)]
    refine Int.mul_le_mul ?_ ?_ ?_ ?_ <;> try omega


  omega


theorem AlmostHomoBy_positive_of_positive_point (f: Int → Int) (C: Nat) (hC: AlmostHomoBy f C) (x₀: Int)
  (hx₀: 0 < x₀) (hfx₀: 2 * C < f x₀): Positive f := by
    by_cases 0 < C
    case neg heq =>
      obtain rfl : C = 0 := by omega
      simp at *
      obtain ⟨m, rfl⟩ := hC
      dsimp at *
      have hm: 0 < m := by exact Int.pos_of_mul_pos_right hfx₀ hx₀

      intro bound
      dsimp
      exists max 1 bound
      intro x hx

      rw [← Int.mul_one bound]
      refine Int.mul_le_mul ?_ hm ?_ ?_ <;> omega
    case pos hlt =>


    have := AlmostHomoBy_gt_bound_imp_multiples_positive f C hC x₀ (by omega)

    apply AlmostHomo_Positive_of_multiples_positive f ⟨C, hC⟩ x₀ (by omega) ?_

    intro bound
    by_cases bound ≤ 0
    case pos hle =>
      exists 1
      intro x hx
      simp
      specialize this x (by omega)
      suffices 1 * C ≤ x * C by omega
      refine Int.mul_le_mul_of_nonneg_right hx ?_
      omega
    case neg hle =>
    exists bound + 1
    intro x hx
    dsimp
    specialize this x (by omega)
    suffices bound ≤ x * C - C by omega

    calc
      bound ≤ bound * C := by
        rw (occs := [1]) [← Int.mul_one bound]
        refine Int.mul_le_mul_of_nonneg_left ?_ ?_ <;> omega

      bound * C ≤ (x - 1) * C := by
        refine Int.mul_le_mul_of_nonneg_right ?_ ?_ <;> omega
      _ = _ := by simp +arith [Int.sub_mul]

theorem AlmostHomoBy_negative_of_negative_point (f: Int → Int) (C: Nat) (hC: AlmostHomoBy f C) (x₀: Int)
  (hx₀: 0 < x₀) (hfx₀: f x₀ < -2 * C): Negative f := by
    generalize hnf: (fun x => -f x) = nf
    obtain rfl : f = (fun x => -nf x) := by
      funext x
      subst hnf
      simp
    simp at *
    replace hC: AlmostHomoBy nf C := by
      suffices AlmostHomoBy (fun x => - (fun x => -nf x) x) C by simpa using this
      apply AlmostHomoBy_neg
      exact hC
    refine neg_Positive nf ?_
    apply AlmostHomoBy_positive_of_positive_point nf C hC x₀ hx₀ ?_
    omega


theorem not_bounded_imp_Positive_or_neg_Positive (f: Int → Int) (hf: AlmostHomo f) (nb: ¬Bounded f): Positive f ∨ Positive (fun x => -f x) := by
  rw [Classical.or_iff_not_imp_right]
  intro nP

  have nN: ¬Negative f := nP ∘ neg_Negative f

  simp [Positive] at nP
  obtain ⟨B, hB⟩ := nP
  change ∀bound, _ at nb
  change ∀n, ∃N, _ at hB
  obtain ⟨C, hC⟩ := hf

  by_cases ∃x₀, 0 < x₀ ∧ 2 * C < f x₀
  case pos h_exists =>
    obtain ⟨x₀, hx₀, hfx₀⟩ := h_exists
    exact AlmostHomoBy_positive_of_positive_point f C hC x₀ hx₀ hfx₀
  case neg h_ne =>

  simp at h_ne
  by_cases 2 * C ≤ -B
  case pos hle =>
    specialize hB 1
    obtain ⟨N, hN, hN'⟩ := hB
    specialize h_ne N (by omega)
    exfalso
    omega

  case neg hlt =>

  exfalso

  by_cases ∃x₀, 0 < x₀ ∧ f x₀ < -2 * C
  case pos h_exists =>
    obtain ⟨x₀, hx₀, hfx₀⟩ := h_exists
    exfalso
    apply nN
    exact AlmostHomoBy_negative_of_negative_point f C hC x₀ hx₀ hfx₀
  case neg h_ne' =>
    apply nb
    refine AlmostHomo_Bounded_of_right_bounded f ⟨C, hC⟩ ?_
    rw [RightBounded_iff_RightBounded']
    exists 1, 2 * C
    intro x hx
    simp at *
    specialize h_ne x (by omega)
    specialize h_ne' x (by omega)
    omega
