namespace NoncommKhintchine

/--
Exact integer margin for the minimal d = 8 (k = 7) real Gaussian arrowhead
counterexample to Buchholz's constant at p = 3:
  128 / (35 * (sqrt 7 + 1)) > 1  <=>  93^2 > 7 * 35^2,  with margin 74.
-/
theorem gaussian_arrowhead_d8_margin : 93 * 93 = 7 * 35 * 35 + 74 := by
  decide

theorem gaussian_arrowhead_d8_cert : 7 * 35 * 35 < 93 * 93 := by
  decide

/--
Universal integer implication for the minimal d = 17 (k = 16) Rademacher
arrowhead counterexample at p = 3:
  Since ratio(k = 16) = 8 / 5, (8/5)^2 > 8 / pi holds for any rational
  lower bound num / den <= pi satisfying num / den > 25 / 8.
-/
theorem rademacher_arrowhead_d17_implies_beats_buchholz
    (num den : Nat) (hpi : 25 * den < 8 * num) :
    8 * (5 * 5) * den < (8 * 8) * num := by
  omega

/--
Exact endpoint dominance of Theorem 5 over Mackey-Jordan-Chen-Farrell-Tropp
at p = 3 (squared: 2^2 < 2^3) and p = 4 (3 < 3^2), plus general integer p >= 3.
-/
theorem mjcf_tropp_dominance_p3 : 2 * 2 < 2 * 2 * 2 := by
  decide

theorem mjcf_tropp_dominance_p4 : 3 < 3 * 3 := by
  decide

theorem mjcf_tropp_dominance_nat (p : Nat) (hp : 3 ≤ p) :
    p - 1 < (p - 1) * (p - 1) := by
  have h1 : 2 ≤ p - 1 := by omega
  have h2 : 1 * (p - 1) < (p - 1) * (p - 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

end NoncommKhintchine
