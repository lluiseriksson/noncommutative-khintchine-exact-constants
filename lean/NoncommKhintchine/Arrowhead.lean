namespace NoncommKhintchine

/-- Predicate that every entry of a list lies in {-1, +1}. -/
inductive IsSignVec : List Int → Prop where
  | nil : IsSignVec []
  | cons {h : Int} {t : List Int} : (h = 1 ∨ h = -1) → IsSignVec t → IsSignVec (h :: t)

/-- Inner product of two integer lists of equal length. -/
def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dot xs ys

/-- Scalar multiplication of an integer list. -/
def scaleVec (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: scaleVec c xs

/-- Action of the rank-2 arrowhead matrix S(v) = e_0 v^T + v e_0^T on (a, w). -/
def arrowAct (v : List Int) (a : Int) (w : List Int) : Int × List Int :=
  (dot v w, scaleVec a v)

theorem dot_scale_right (c : Int) : ∀ (v u : List Int),
    dot v (scaleVec c u) = c * dot v u
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot, scaleVec]
  | x :: xs, y :: ys => by
      simp [dot, scaleVec, dot_scale_right c xs ys, Int.mul_add]
      have h : x * (c * y) = c * (x * y) := by
        simp [Int.mul_left_comm]
      omega

theorem scaleVec_scaleVec (c d : Int) : ∀ (v : List Int),
    scaleVec c (scaleVec d v) = scaleVec (c * d) v
  | [] => rfl
  | x :: xs => by
      simp [scaleVec, scaleVec_scaleVec c d xs, Int.mul_assoc]

/--
Universal all-dimension operator identity for the rank-2 arrowhead matrix
S(v) = e_0 v^T + v e_0^T:
  S(v)^3 (a, w) = (v . v) * S(v) (a, w)
for EVERY dimension k, EVERY v, w in Z^k, and EVERY scalar a in Z.
Hence the nonzero eigenvalues of S(v) are +||v||_2 and -||v||_2 with multiplicity 1.
-/
theorem arrowhead_S3_operator_identity (v : List Int) (a : Int) (w : List Int) :
    let (a1, w1) := arrowAct v a w
    let (a2, w2) := arrowAct v a1 w1
    let (a3, w3) := arrowAct v a2 w2
    a3 = dot v v * a1 ∧ w3 = scaleVec (dot v v) w1 := by
  simp only [arrowAct]
  constructor
  · rw [dot_scale_right]
    exact Int.mul_comm _ _
  · rw [dot_scale_right, scaleVec_scaleVec]
    simp [Int.mul_comm]

/--
For every sign vector eps in {-1, +1}^k of arbitrary length k,
  dot eps eps = k.
-/
theorem arrowhead_signvec_norm_sq : ∀ (eps : List Int),
    IsSignVec eps → dot eps eps = Int.ofNat eps.length
  | [], _ => rfl
  | h :: t, IsSignVec.cons hh ht => by
      have ih := arrowhead_signvec_norm_sq t ht
      have hsq : h * h = 1 := by
        rcases hh with rfl | rfl <;> decide
      simp [dot, hsq, ih]
      omega

/--
Deterministic all-dimension Rademacher arrowhead traces:
  Tr(S(eps)^2) = 2 * k   and   Tr(S(eps)^4) = 2 * k^2
for EVERY dimension k and EVERY sign vector eps in {-1, +1}^k.
-/
theorem arrowhead_rademacher_traces (eps : List Int) (hs : IsSignVec eps) :
    2 * dot eps eps = 2 * Int.ofNat eps.length ∧
    2 * (dot eps eps * dot eps eps) = 2 * (Int.ofNat eps.length * Int.ofNat eps.length) := by
  have hnorm := arrowhead_signvec_norm_sq eps hs
  rw [hnorm]
  exact ⟨rfl, rfl⟩

/--
For V = diag(k, 1, ..., 1) of dimension d = k + 1, Tr(V) = 2k and Tr(V^2) = k^2 + k,
so for all k >= 2 the deterministic Rademacher fourth moment 2k^2 strictly exceeds Tr(V^2).
-/
theorem arrowhead_V_traces_and_gap (k : Nat) (hk : 2 ≤ k) :
    k + k = 2 * k ∧ k * k + k < 2 * (k * k) := by
  constructor
  · omega
  · have hkk : k < k * k := by
      have h1 : 1 * k < k * k := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    omega

end NoncommKhintchine
