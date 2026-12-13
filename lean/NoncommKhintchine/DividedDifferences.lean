namespace NoncommKhintchine

/-- Helper: integer absolute value as an Int. -/
def iabs (x : Int) : Int :=
  if 0 ≤ x then x else -x

/-- Derivative f'(x) = 3 * |x| * x for f(x) = |x|^3 (Theorem 1 at p = 3). -/
def fprime3 (x : Int) : Int :=
  3 * iabs x * x

private theorem sq_nonneg_int (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -z := by omega
    have hmul : 0 ≤ (-z) * (-z) := Int.mul_nonneg hn hn
    have heq : (-z) * (-z) = z * z := Int.neg_mul_neg z z
    omega

/-- Exact difference-of-squares identity on Int (Theorem 2 at p = 4). -/
theorem complex_divdiff_p4_exact (u v : Int) :
    u * u - v * v = (u + v) * (u - v) := by
  rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
  have h : v * u = u * v := Int.mul_comm v u
  omega

/--
Universal p = 3 real divided-difference inequality for ALL x, y in Int
(cleared denominator (x - y)^2):
  (f'(x) - f'(y)) * (x - y) <= 3 * (|x| + |y|) * (x - y)^2.
By homogeneity of degree 3, this implies the inequality for all x, y in Q.
-/
theorem real_divdiff_p3_universal (x y : Int) :
    (fprime3 x - fprime3 y) * (x - y) ≤ 3 * (iabs x + iabs y) * (x - y) * (x - y) := by
  unfold fprime3 iabs
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> simp [hx, hy]
  · -- x >= 0, y >= 0: exact identity (difference = 0)
    have h1 : 3 * x * x - 3 * y * y = 3 * (x + y) * (x - y) := by
      rw [Int.mul_assoc 3 x x, Int.mul_assoc 3 y y, ← Int.mul_sub,
          complex_divdiff_p4_exact x y, Int.mul_assoc]
    rw [h1]
    exact Int.le_refl _
  · -- x >= 0, y < 0: remainder = 6 * x * (-y) * (x - y) >= 0
    have h1 : 3 * (x + -y) * (x - y) - (3 * x * x - 3 * (-y) * y) = 6 * x * (-y) := by
      have hsq : (x + -y) * (x - y) = x * x + y * y + 2 * (x * (-y)) := by
        rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
        have hxy : (-y) * x = -(x * y) := by rw [Int.neg_mul, Int.mul_comm]
        have hny : (-y) * y = -(y * y) := Int.neg_mul y y
        have hxny : x * (-y) = -(x * y) := Int.mul_neg x y
        omega
      have ha : 3 * (x + -y) * (x - y) = 3 * (x * x + y * y + 2 * (x * (-y))) := by
        rw [Int.mul_assoc, hsq]
      have hb : 3 * (-y) * y = -(3 * (y * y)) := by
        rw [Int.mul_assoc, Int.neg_mul, Int.mul_neg]
      have hc : 3 * x * x = 3 * (x * x) := Int.mul_assoc 3 x x
      have hd : 6 * x * (-y) = 6 * (x * (-y)) := Int.mul_assoc 6 x (-y)
      rw [ha, hb, hc, hd, Int.mul_add, Int.mul_add]
      have h32 : 3 * (2 * (x * (-y))) = 6 * (x * (-y)) := by
        rw [← Int.mul_assoc]; rfl
      omega
    have hrem :
        3 * (x + -y) * (x - y) * (x - y) - (3 * x * x - 3 * (-y) * y) * (x - y)
          = 6 * x * (-y) * (x - y) := by
      rw [← Int.sub_mul, h1]
    have hpos : 0 ≤ 6 * x * (-y) * (x - y) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    omega
  · -- x < 0, y >= 0: remainder = 6 * (-x) * y * (y - x) >= 0
    have h1 : 3 * (-x + y) * (x - y) - (3 * (-x) * x - 3 * y * y) = -(6 * (-x) * y) := by
      have hsq : (-x + y) * (x - y) = -(x * x) - y * y - 2 * ((-x) * y) := by
        rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
        have hnx : (-x) * x = -(x * x) := Int.neg_mul x x
        have hyx : y * x = x * y := Int.mul_comm y x
        have hnxy : (-x) * y = -(x * y) := Int.neg_mul x y
        omega
      have ha : 3 * (-x + y) * (x - y) = 3 * (-(x * x) - y * y - 2 * ((-x) * y)) := by
        rw [Int.mul_assoc, hsq]
      have hb : 3 * (-x) * x = -(3 * (x * x)) := by
        rw [Int.mul_assoc, Int.neg_mul, Int.mul_neg]
      have hc : 3 * y * y = 3 * (y * y) := Int.mul_assoc 3 y y
      have hd : 6 * (-x) * y = 6 * ((-x) * y) := Int.mul_assoc 6 (-x) y
      rw [ha, hb, hc, hd, Int.mul_sub, Int.mul_sub, Int.mul_neg]
      have h32 : 3 * (2 * ((-x) * y)) = 6 * ((-x) * y) := by
        rw [← Int.mul_assoc]; rfl
      omega
    have hrem :
        3 * (-x + y) * (x - y) * (x - y) - (3 * (-x) * x - 3 * y * y) * (x - y)
          = 6 * (-x) * y * (y - x) := by
      rw [← Int.sub_mul, h1, Int.neg_mul, ← Int.mul_neg]
      have hsub : -(x - y) = y - x := by omega
      rw [hsub]
    have hpos : 0 ≤ 6 * (-x) * y * (y - x) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) hy) (by omega)
    omega
  · -- x < 0, y < 0: exact identity (difference = 0)
    have h1 : 3 * (-x) * x - 3 * (-y) * y = 3 * (-x + -y) * (x - y) := by
      have hsq : (-x + -y) * (x - y) = -(x * x) + y * y := by
        rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
        have hnx : (-x) * x = -(x * x) := Int.neg_mul x x
        have hny : (-y) * y = -(y * y) := Int.neg_mul y y
        have hnxy : (-x) * y = -(x * y) := Int.neg_mul x y
        have hnyx : (-y) * x = -(x * y) := by rw [Int.neg_mul, Int.mul_comm]
        omega
      have ha : 3 * (-x + -y) * (x - y) = 3 * (-(x * x) + y * y) := by
        rw [Int.mul_assoc, hsq]
      have hb : 3 * (-x) * x = -(3 * (x * x)) := by
        rw [Int.mul_assoc, Int.neg_mul, Int.mul_neg]
      have hc : 3 * (-y) * y = -(3 * (y * y)) := by
        rw [Int.mul_assoc, Int.neg_mul, Int.mul_neg]
      rw [ha, hb, hc, Int.mul_add, Int.mul_neg]
      omega
    rw [h1]
    exact Int.le_refl _

/--
Universal p = 4 Hermite-Hadamard divided-difference identity and inequality
(Theorem 5 / Buchholz p = 4):
  6 * (x^2 + y^2) * (x - y)^2 - (4 x^3 - 4 y^3) * (x - y) = 2 * (x - y)^4 >= 0.
-/
theorem real_divdiff_p4_sos_identity (x y : Int) :
    6 * (x * x + y * y) * (x - y) * (x - y) - (4 * x * x * x - 4 * y * y * y) * (x - y)
      = 2 * ((x - y) * (x - y)) * ((x - y) * (x - y)) := by
  have hdiff : x * x * x - y * y * y = (x * x + x * y + y * y) * (x - y) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have h1 : x * x * y = x * y * x := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm x y]
    have h2 : x * y * y = y * y * x := by
      rw [Int.mul_comm (x * y) y, Int.mul_assoc, Int.mul_comm y x, ← Int.mul_assoc]
    omega
  have h4 : 4 * x * x * x - 4 * y * y * y = 4 * (x * x + x * y + y * y) * (x - y) := by
    have ha : 4 * x * x * x = 4 * (x * x * x) := by rw [Int.mul_assoc 4 x x, Int.mul_assoc 4 (x * x) x]
    have hb : 4 * y * y * y = 4 * (y * y * y) := by rw [Int.mul_assoc 4 y y, Int.mul_assoc 4 (y * y) y]
    rw [ha, hb, ← Int.mul_sub, hdiff, Int.mul_assoc]
  have hinner :
      6 * (x * x + y * y) - 4 * (x * x + x * y + y * y) = 2 * ((x - y) * (x - y)) := by
    have hsq : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hcomm : y * x = x * y := Int.mul_comm y x
      omega
    rw [hsq, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_sub]
    have h22 : 2 * (2 * (x * y)) = 4 * (x * y) := by rw [← Int.mul_assoc]; rfl
    omega
  calc
    6 * (x * x + y * y) * (x - y) * (x - y) - (4 * x * x * x - 4 * y * y * y) * (x - y)
        = (6 * (x * x + y * y) * (x - y) - 4 * (x * x + x * y + y * y) * (x - y)) * (x - y) := by
          rw [h4, ← Int.sub_mul]
    _ = ((6 * (x * x + y * y) - 4 * (x * x + x * y + y * y)) * (x - y)) * (x - y) := by
          rw [← Int.sub_mul]
    _ = (2 * ((x - y) * (x - y)) * (x - y)) * (x - y) := by rw [hinner]
    _ = 2 * ((x - y) * (x - y)) * ((x - y) * (x - y)) := by rw [Int.mul_assoc]

theorem real_divdiff_p4_universal (x y : Int) :
    (4 * x * x * x - 4 * y * y * y) * (x - y) ≤ 6 * (x * x + y * y) * (x - y) * (x - y) := by
  have hid := real_divdiff_p4_sos_identity x y
  have hsq : 0 ≤ (x - y) * (x - y) := sq_nonneg_int (x - y)
  have h4 : 0 ≤ 2 * ((x - y) * (x - y)) * ((x - y) * (x - y)) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hsq) hsq
  omega

/--
Witness of failure above p = 4 (at p = 6, u = 2, v = 1):
  u^3 - v^3 = 7 > 5 = (u^2 + v^2) * (u - v).
-/
theorem complex_divdiff_p6_fails :
    (2 * 2 + 1 * 1) * (2 - 1) < 2 * 2 * 2 - 1 * 1 * 1 := by
  decide

/--
Sign reversal of the 2x2 Gaussian curvature kappa(p) = p*(3-p)/(2*(p-1))
for rational p = num / den (den > 0).
-/
theorem curvature_2x2_positive (num den : Int) (hd : 0 < den)
    (hlo : 2 * den < num) (hhi : num < 3 * den) :
    0 < num * (3 * den - num) ∧ 0 < 2 * den * (num - den) := by
  constructor
  · exact Int.mul_pos (by omega) (by omega)
  · exact Int.mul_pos (by omega) (by omega)

theorem curvature_2x2_zero_at_3 (den : Int) :
    (3 * den) * (3 * den - 3 * den) = 0 := by
  simp

theorem curvature_2x2_negative (num den : Int) (hd : 0 < den)
    (hgt : 3 * den < num) :
    num * (3 * den - num) < 0 ∧ 0 < 2 * den * (num - den) := by
  constructor
  · have hpos : 0 < num * (num - 3 * den) := Int.mul_pos (by omega) (by omega)
    have hsub : 3 * den - num = -(num - 3 * den) := by omega
    rw [hsub, Int.mul_neg]
    omega
  · exact Int.mul_pos (by omega) (by omega)

end NoncommKhintchine
