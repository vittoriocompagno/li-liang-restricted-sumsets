/-
Formalization of Lemma 4.1 (No-Wraparound Lemma).

Let (A, B) be a uniformly redundant pair in Z/pZ with A contained in [0, L_A - 1]
(containing endpoints 0 and L_A - 1) and B contained in [b_min, b_max]
(containing endpoints b_min and b_max) such that L_A + L_B - 1 <= p (no wraparound).
Then b_min = 0 and b_max = L_A - 1, so L_B = L_A.
In particular, if |A| = k <= L_A and L_B <= k, then L_A = k, forcing A = [0, k - 1]
to be an arithmetic progression.
-/

namespace RestrictedSumsets

/-- A pair `(A, B)` of subsets of `Z/pZ` (represented via residues in `[0, p)`)
    is uniformly redundant if every non-diagonal sum `a + b (mod p)` also has a
    non-diagonal representation with a different second coordinate `b'`. -/
def UniformlyRedundant (p : Nat) (A B : Nat → Prop) : Prop :=
  ∀ a b : Nat, A a → B b → a % p ≠ b % p →
    ∃ a' b' : Nat, A a' ∧ B b' ∧ a' % p ≠ b' % p ∧
      (a' + b') % p = (a + b) % p ∧ b' % p ≠ b % p

/-- No-Wraparound Lemma (endpoint rigidity):
    Under uniform redundancy and `L_A + L_B - 1 ≤ p`, both endpoints of `B`
    must coincide with the endpoints of `A`, forcing `b_min = 0` and `b_max = L_A - 1`. -/
theorem no_wraparound_endpoints
    (p L_A b_min b_max : Nat)
    (A B : Nat → Prop)
    (hLA_pos : L_A ≥ 1)
    (hb_le : b_min ≤ b_max)
    (hb_lt : b_max < p)
    (hA_sub : ∀ a, A a → a ≤ L_A - 1)
    (hA_min : A 0)
    (hA_max : A (L_A - 1))
    (hB_sub : ∀ b, B b → b_min ≤ b ∧ b ≤ b_max)
    (hB_min : B b_min)
    (hB_max : B b_max)
    (hNoWrap : L_A + (b_max - b_min + 1) - 1 ≤ p)
    (hUR : UniformlyRedundant p A B) :
    b_min = 0 ∧ b_max = L_A - 1 := by
  have hbmin_zero : b_min = 0 := by
    by_cases h0 : b_min = 0
    · exact h0
    · exfalso
      have h0_ne : 0 % p ≠ b_min % p := by
        rw [Nat.mod_eq_of_lt (by omega : 0 < p), Nat.mod_eq_of_lt (by omega : b_min < p)]
        omega
      obtain ⟨a', b', hAa', hBb', _, hsum, hb'ne⟩ := hUR 0 b_min hA_min hB_min h0_ne
      have ha'_le : a' ≤ L_A - 1 := hA_sub a' hAa'
      have ⟨hb'_ge, hb'_le⟩ := hB_sub b' hBb'
      have hdiff_zero : a' + b' - b_min = 0 := by
        have h1 : (a' + b') % p = b_min % p := by simpa using hsum
        by_cases hlt : a' + b' < p
        · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : b_min < p)] at h1
          omega
        · have hsub_lt : a' + b' - p < p := by omega
          have hstep : (a' + b') % p = (a' + b' - p) % p := by
            have := Nat.add_mod_right (a' + b' - p) p
            have heq : a' + b' - p + p = a' + b' := by omega
            rw [heq] at this
            exact this
          rw [hstep, Nat.mod_eq_of_lt hsub_lt, Nat.mod_eq_of_lt (by omega : b_min < p)] at h1
          omega
      have hb'_eq : b' = b_min := by omega
      exact hb'ne (by rw [hb'_eq])
  have hbmax_eq : b_max = L_A - 1 := by
    by_cases hmax : b_max = L_A - 1
    · exact hmax
    · exfalso
      have hLA_lt : L_A - 1 < p := by omega
      have hmax_ne : (L_A - 1) % p ≠ b_max % p := by
        rw [Nat.mod_eq_of_lt hLA_lt, Nat.mod_eq_of_lt hb_lt]
        omega
      obtain ⟨a', b', hAa', hBb', _, hsum, hb'ne⟩ := hUR (L_A - 1) b_max hA_max hB_max hmax_ne
      have ha'_le : a' ≤ L_A - 1 := hA_sub a' hAa'
      have ⟨hb'_ge, hb'_le⟩ := hB_sub b' hBb'
      have hsum_lt1 : a' + b' < p := by omega
      have hsum_lt2 : (L_A - 1) + b_max < p := by omega
      rw [Nat.mod_eq_of_lt hsum_lt1, Nat.mod_eq_of_lt hsum_lt2] at hsum
      have hb'_eq : b' = b_max := by omega
      exact hb'ne (by rw [hb'_eq])
  exact ⟨hbmin_zero, hbmax_eq⟩

/-- Lemma 4.1 (Full No-Wraparound Lemma):
    If `A` has size `k` (so `k ≤ L_A`) and `L_B = b_max - b_min + 1 ≤ k`,
    then no uniformly redundant pair with `L_A + L_B - 1 ≤ p` can have `L_A > k`
    (equivalently, `L_A = k`, so `A` is an arithmetic progression). -/
theorem no_wraparound_lemma
    (p k L_A b_min b_max : Nat)
    (A B : Nat → Prop)
    (hLA_pos : L_A ≥ 1)
    (hb_le : b_min ≤ b_max)
    (hb_lt : b_max < p)
    (hA_sub : ∀ a, A a → a ≤ L_A - 1)
    (hA_min : A 0)
    (hA_max : A (L_A - 1))
    (hB_sub : ∀ b, B b → b_min ≤ b ∧ b ≤ b_max)
    (hB_min : B b_min)
    (hB_max : B b_max)
    (hNoWrap : L_A + (b_max - b_min + 1) - 1 ≤ p)
    (hLB_le_k : b_max - b_min + 1 ≤ k)
    (hk_le_LA : k ≤ L_A)
    (hUR : UniformlyRedundant p A B) :
    L_A = k := by
  have ⟨h1, h2⟩ := no_wraparound_endpoints p L_A b_min b_max A B
    hLA_pos hb_le hb_lt hA_sub hA_min hA_max hB_sub hB_min hB_max hNoWrap hUR
  omega

end RestrictedSumsets
