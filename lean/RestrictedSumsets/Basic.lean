/-
Basic prime & modular arithmetic foundations (zero external dependencies).
-/

namespace RestrictedSumsets

/-- Standard primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Congruence modulo `p` on `Int`. -/
def ModEq (p : Nat) (x y : Int) : Prop :=
  (p : Int) ∣ (x - y)

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

/-- Bézout's identity for `Nat.gcd`, proved by Euclidean induction. -/
theorem nat_gcd_bezout (a b : Nat) :
    ∃ u v : Int, (Nat.gcd a b : Int) = (a : Int) * u + (b : Int) * v := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst hb
      refine ⟨1, 0, ?_⟩
      simp
    · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      obtain ⟨u', v', huv⟩ := ih (a % b) hlt b
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm a b, Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd, huv]
      have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
        have hnat : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
        have := congrArg Int.ofNat hnat
        simpa [Int.natCast_add, Int.natCast_mul] using this
      refine ⟨v', u' - ((a / b : Nat) : Int) * v', ?_⟩
      have h1 : (b : Int) * (u' - ((a / b : Nat) : Int) * v') =
          (b : Int) * u' - ((b : Int) * ((a / b : Nat) : Int)) * v' := by
        rw [Int.mul_sub, Int.mul_assoc]
      have h2 : (a : Int) * v' =
          ((b : Int) * ((a / b : Nat) : Int)) * v' + ((a % b : Nat) : Int) * v' := by
        rw [hdiv, Int.add_mul]
      omega

theorem IsPrime.dvd_mul_nat {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hgcd : Nat.gcd p a = 1 ∨ Nat.gcd p a = p := hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a)
  rcases hgcd with h1 | hp_eq
  · right
    obtain ⟨u, v, hbez⟩ := nat_gcd_bezout p a
    rw [h1] at hbez
    rcases h with ⟨k, hk⟩
    have hk' : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by
      have : ((a * b : Nat) : Int) = ((p * k : Nat) : Int) := congrArg Int.ofNat hk
      simpa [Int.natCast_mul] using this
    have hmul : (b : Int) = (p : Int) * ((b : Int) * u + (k : Int) * v) := by
      have h1' : (1 : Int) = (p : Int) * u + (a : Int) * v := by simpa using hbez
      calc
        (b : Int) = (b : Int) * 1 := (Int.mul_one _).symm
        _ = (b : Int) * ((p : Int) * u + (a : Int) * v) := by rw [← h1']
        _ = (p : Int) * ((b : Int) * u) + ((a : Int) * (b : Int)) * v := by
          rw [Int.mul_add, Int.mul_left_comm (b : Int) (p : Int) u,
              ← Int.mul_assoc (b : Int) (a : Int) v, Int.mul_comm (b : Int) (a : Int)]
        _ = (p : Int) * ((b : Int) * u) + ((p : Int) * (k : Int)) * v := by
          rw [hk']
        _ = (p : Int) * ((b : Int) * u + (k : Int) * v) := by
          rw [Int.mul_assoc, ← Int.mul_add]
    have hdvd_int : (p : Int) ∣ (b : Int) := ⟨(b : Int) * u + (k : Int) * v, hmul⟩
    exact Int.ofNat_dvd.mp hdvd_int
  · left
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_mul_int {p : Nat} {a b : Int} (hp : IsPrime p) (h : (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ (a * b).natAbs := Int.ofNat_dvd_left.mp h
  rw [Int.natAbs_mul] at hnat
  rcases hp.dvd_mul_nat hnat with ha | hb
  · left; exact Int.ofNat_dvd_left.mpr ha
  · right; exact Int.ofNat_dvd_left.mpr hb

theorem not_dvd_of_natAbs_lt {p : Nat} {x : Int} (hx : x ≠ 0) (hlt : x.natAbs < p) :
    ¬ ((p : Int) ∣ x) := by
  intro hdvd
  have hnat : p ∣ x.natAbs := Int.ofNat_dvd_left.mp hdvd
  have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hx
  have hle : p ≤ x.natAbs := Nat.le_of_dvd hpos hnat
  omega

theorem ModEq.refl (p : Nat) (x : Int) : ModEq p x x := by
  unfold ModEq; simp

theorem ModEq.symm {p : Nat} {x y : Int} (h : ModEq p x y) : ModEq p y x := by
  unfold ModEq at *
  rcases h with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  rw [Int.mul_neg]
  omega

theorem ModEq.trans {p : Nat} {x y z : Int} (h1 : ModEq p x y) (h2 : ModEq p y z) :
    ModEq p x z := by
  unfold ModEq at *
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k1 + k2, ?_⟩
  rw [Int.mul_add]
  omega

theorem ModEq.mul_left {p : Nat} (m : Int) {x y : Int} (h : ModEq p x y) :
    ModEq p (m * x) (m * y) := by
  unfold ModEq at *
  rcases h with ⟨k, hk⟩
  refine ⟨m * k, ?_⟩
  have : m * x - m * y = m * (x - y) := by rw [Int.mul_sub]
  rw [this, hk]
  rw [Int.mul_left_comm]

theorem ModEq.cancel_left {p : Nat} (hp : IsPrime p) {m x y : Int}
    (hm : ¬ ((p : Int) ∣ m)) (h : ModEq p (m * x) (m * y)) : ModEq p x y := by
  unfold ModEq at *
  have h' : (p : Int) ∣ m * (x - y) := by
    rwa [Int.mul_sub]
  rcases hp.dvd_mul_int h' with h1 | h2
  · exact absurd h1 hm
  · exact h2

theorem modEq_iff_emod {p : Nat} (_hp : 0 < p) (x y : Int) :
    ModEq p x y ↔ x % (p : Int) = y % (p : Int) := by
  unfold ModEq
  constructor
  · rintro ⟨k, hk⟩
    have hx : x = y + (p : Int) * k := by omega
    rw [hx]
    rw [Int.add_mul_emod_self_left]
  · intro h
    have hx : x % (p : Int) = x - (p : Int) * (x / (p : Int)) := Int.emod_def x (p : Int)
    have hy : y % (p : Int) = y - (p : Int) * (y / (p : Int)) := Int.emod_def y (p : Int)
    refine ⟨x / (p : Int) - y / (p : Int), ?_⟩
    rw [Int.mul_sub]
    omega

end RestrictedSumsets
