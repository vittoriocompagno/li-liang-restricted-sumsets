/-
Formalization of the cyclic interval-shift identities (Theorems 1 & 2)
and the gap-vs-missing-diagonals inequality (Theorem 2, Step 3).
-/

namespace RestrictedSumsets

/-- Number of elements of `I = [u, u + L - 1]` whose shift by `+c (mod p)`
    falls outside `J = [u, u + L]`. -/
def rightShiftOutsideCount (p u L c : Nat) : Nat :=
  ((List.range L).filter fun i =>
    let x := (u + i + c) % p
    !(u ≤ x && x ≤ u + L)).length

/-- Number of elements of `I = [u, u + L - 1]` whose shift by `-d (mod p)`
    falls outside `J = [u, u + L]`. -/
def leftShiftOutsideCount (p u L d : Nat) : Nat :=
  ((List.range L).filter fun i =>
    let x := (u + i + p - d) % p
    !(u ≤ x && x ≤ u + L)).length

private theorem filter_range_length_eq (L : Nat) (P Q : Nat → Bool)
    (h : ∀ i < L, P i = Q i) :
    ((List.range L).filter P).length = ((List.range L).filter Q).length := by
  have hlist : (List.range L).filter P = (List.range L).filter Q := by
    apply List.filter_congr
    intro x hx
    exact h x (List.mem_range.mp hx)
  rw [hlist]

private theorem range_filter_lt_le (L a b : Nat) (hab : a ≤ b) :
    ((List.range L).filter fun i => decide (a ≤ i ∧ i < b)).length =
      min L b - min L a := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    simp only [List.filter_cons, List.filter_nil]
    by_cases h : a ≤ n ∧ n < b
    · simp [h]; omega
    · simp [h]; omega

/-- Exact right-shift outside-count formula (used in Theorem 1 Case 1 & Theorem 2 Step 1):
    For `I = [u, u+L-1] ⊆ [3, p-2]`, `J = [u, u+L]`, and `2 ≤ c ≤ (p-1)/2`,
    `|(I + c) \ J| = L - (L + 1 - c) - (L + c - p)` (with truncated Nat subtraction). -/
theorem right_shift_outside_formula
    (p u L c : Nat)
    (hu : 3 ≤ u)
    (hL : 1 ≤ L)
    (hv : u + L - 1 ≤ p - 2)
    (hc_lo : 2 ≤ c)
    (hc_hi : 2 * c ≤ p - 1) :
    rightShiftOutsideCount p u L c = L - (L + 1 - c) - (L + c - p) := by
  unfold rightShiftOutsideCount
  have hchar : ∀ i < L,
      (!(u ≤ (u + i + c) % p && (u + i + c) % p ≤ u + L)) =
      decide (L + 1 - c ≤ i ∧ i < p - c) := by
    intro i hi
    by_cases hwrap : u + i + c < p
    · rw [Nat.mod_eq_of_lt hwrap]
      by_cases h1 : i + c ≤ L
      · have h2 : u ≤ u + i + c ∧ u + i + c ≤ u + L := by omega
        simp [h2.1, h2.2]; omega
      · have hL1 : L + 1 - c ≤ i ∧ i < p - c := by omega
        have h2 : ¬(u + i + c ≤ u + L) := by omega
        simp [h2, hL1]
    · have hlt2 : u + i + c - p < p := by omega
      have hmod : (u + i + c) % p = u + i + c - p := by
        have := Nat.add_mod_right (u + i + c - p) p
        have heq : u + i + c - p + p = u + i + c := by omega
        rw [heq] at this
        rw [this, Nat.mod_eq_of_lt hlt2]
      rw [hmod]
      by_cases h2 : i + c ≥ p
      · have hin : u ≤ u + i + c - p ∧ u + i + c - p ≤ u + L := by omega
        simp [hin.1, hin.2]; omega
      · have hL1 : L + 1 - c ≤ i ∧ i < p - c := by omega
        have hout : ¬(u ≤ u + i + c - p) := by omega
        simp [hout, hL1]
  rw [filter_range_length_eq L _ _ hchar]
  have hab : L + 1 - c ≤ p - c := by omega
  rw [range_filter_lt_le L (L + 1 - c) (p - c) hab]
  omega

/-- Exact left-shift outside-count formula (used in Theorem 2 Step 1):
    For `I = [u, u+L-1] ⊆ [3, p-2]`, `J = [u, u+L]`, and `1 ≤ d ≤ (p-1)/2`,
    `|(I - d) \ J| = L - (L - d) - (L + 1 + d - p)` (with truncated Nat subtraction). -/
theorem left_shift_outside_formula
    (p u L d : Nat)
    (hu : 3 ≤ u)
    (hL : 1 ≤ L)
    (hv : u + L - 1 ≤ p - 2)
    (hd_lo : 1 ≤ d)
    (hd_hi : 2 * d ≤ p - 1) :
    leftShiftOutsideCount p u L d = L - (L - d) - (L + 1 + d - p) := by
  unfold leftShiftOutsideCount
  have hchar : ∀ i < L,
      (!(u ≤ (u + i + p - d) % p && (u + i + p - d) % p ≤ u + L)) =
      decide (L + 1 + d - p ≤ i ∧ i < d) := by
    intro i hi
    by_cases hwrap : u + i + p - d < p
    · rw [Nat.mod_eq_of_lt hwrap]
      by_cases hin : i + p - d ≤ L
      · have hok : u ≤ u + i + p - d ∧ u + i + p - d ≤ u + L := by omega
        simp [hok.1, hok.2]; omega
      · have hok : L + 1 + d - p ≤ i ∧ i < d := by omega
        have hout : ¬(u + i + p - d ≤ u + L) := by omega
        simp [hout, hok]
    · have hlt2 : u + i - d < p := by omega
      have hmod : (u + i + p - d) % p = u + i - d := by
        have := Nat.add_mod_right (u + i - d) p
        have heq : u + i - d + p = u + i + p - d := by omega
        rw [heq] at this
        rw [this, Nat.mod_eq_of_lt hlt2]
      rw [hmod]
      by_cases hge : d ≤ i
      · have hok : u ≤ u + i - d ∧ u + i - d ≤ u + L := by omega
        simp [hok.1, hok.2]; omega
      · have hok : L + 1 + d - p ≤ i ∧ i < d := by omega
        have hout : ¬(u ≤ u + i - d) := by omega
        simp [hout, hok]
  rw [filter_range_length_eq L _ _ hchar]
  have hab : L + 1 + d - p ≤ d := by omega
  rw [range_filter_lt_le L (L + 1 + d - p) d hab]
  omega

/-- Theorem 2, Step 3 arithmetic core:
    If `γ ≥ 1` and `γ ≥ 3 * δ_R + 3 * δ_L` with `δ_R, δ_L ∈ {0, 1}`, then `γ > δ_R + δ_L`. -/
theorem gap_beats_missing_diagonals (γ δ_R δ_L : Nat)
    (hγ_pos : γ ≥ 1) (_hR : δ_R ≤ 1) (_hL : δ_L ≤ 1)
    (hbound : γ ≥ 3 * δ_R + 3 * δ_L) :
    γ > δ_R + δ_L := by
  omega

end RestrictedSumsets
