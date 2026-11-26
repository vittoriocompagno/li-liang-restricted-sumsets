/-
Formalization of Theorem 3:
  For every prime p ≥ 17 and every 3-AP-free subset B ⊂ Z/pZ of size 4,
  |2B - B| ≥ 12.

After an affine bijection, B = {0, 1, c, d} with 0, 1, c, d pairwise distinct mod p.
Since B is 3-AP-free, all 12 off-diagonal elements of 2B - B are disjoint from B,
so |2B - B| ≥ 12 is equivalent to these 12 linear forms taking at least 8 distinct
values modulo p.

This proof is 100% kernel-checked (pure `decide`, zero `native_decide`, zero `sorry`,
zero external dependencies).
-/
import RestrictedSumsets.Basic

namespace RestrictedSumsets

/-- A linear form `a * c + b * d + k` over `Int`. -/
abbrev Form := Int × Int × Int

def evalForm (f : Form) (c d : Int) : Int :=
  f.1 * c + f.2.1 * d + f.2.2

def evalFormScaled (f : Form) (Nc Nd det : Int) : Int :=
  f.1 * Nc + f.2.1 * Nd + f.2.2 * det

/-- The 12 off-diagonal linear forms of `2B - B` for `B = {0, 1, c, d}`:
    `-1, -c, -d, 2, 2-c, 2-d, 2c, 2c-1, 2c-d, 2d, 2d-1, 2d-c`. -/
def offForm : Fin 12 → Form
  | ⟨0, _⟩  => (0, 0, -1)
  | ⟨1, _⟩  => (-1, 0, 0)
  | ⟨2, _⟩  => (0, -1, 0)
  | ⟨3, _⟩  => (0, 0, 2)
  | ⟨4, _⟩  => (-1, 0, 2)
  | ⟨5, _⟩  => (0, -1, 2)
  | ⟨6, _⟩  => (2, 0, 0)
  | ⟨7, _⟩  => (2, 0, -1)
  | ⟨8, _⟩  => (2, -1, 0)
  | ⟨9, _⟩  => (0, 2, 0)
  | ⟨10, _⟩ => (0, 2, -1)
  | ⟨11, _⟩ => (-1, 2, 0)

def offVal (c d : Int) (i : Fin 12) : Int :=
  evalForm (offForm i) c d

/-- `B = {0, 1, c, d}` has 4 pairwise distinct elements modulo `p`. -/
def Distinct4Mod (p : Nat) (c d : Int) : Prop :=
  ¬ModEq p 0 1 ∧ ¬ModEq p 0 c ∧ ¬ModEq p 0 d ∧
  ¬ModEq p 1 c ∧ ¬ModEq p 1 d ∧ ¬ModEq p c d

/-- `B = {0, 1, c, d}` is 3-AP-free modulo `p`: none of the 12 off-diagonal
    elements of `2B - B` lies in `B` modulo `p`. -/
def ThreeAPFree4Mod (p : Nat) (c d : Int) : Prop :=
  ∀ i : Fin 12,
    ¬ModEq p (offVal c d i) 0 ∧
    ¬ModEq p (offVal c d i) 1 ∧
    ¬ModEq p (offVal c d i) c ∧
    ¬ModEq p (offVal c d i) d

/-- Number of distinct residues modulo `p` among `f 0, ..., f 11`. -/
def distinctCountMod (p : Nat) (f : Fin 12 → Int) : Nat :=
  ((List.finRange 12).filter fun i =>
    (List.finRange 12).all fun j => !(j.val < i.val) || (f j % (p : Int) != f i % (p : Int))).length

/-- Number of distinct integer values among `f 0, ..., f 11`. -/
def distinctCountInt (f : Fin 12 → Int) : Nat :=
  ((List.finRange 12).filter fun i =>
    (List.finRange 12).all fun j => !(j.val < i.val) || (f j != f i)).length

/-- The 36 non-degenerate normalized collision equations among the 12 forms. -/
def nondegEq (u : Fin 36) : Form :=
  match u.val with
  | 0  => (0, 1, -3)
  | 1  => (0, 1, 2)
  | 2  => (0, 2, -3)
  | 3  => (0, 2, 1)
  | 4  => (0, 3, -2)
  | 5  => (0, 3, -1)
  | 6  => (1, -3, 0)
  | 7  => (1, -3, 2)
  | 8  => (1, -2, -1)
  | 9  => (1, -2, 2)
  | 10 => (1, -1, -2)
  | 11 => (1, -1, 2)
  | 12 => (1, 0, -3)
  | 13 => (1, 0, 2)
  | 14 => (1, 2, -3)
  | 15 => (1, 2, -2)
  | 16 => (1, 2, -1)
  | 17 => (1, 2, 0)
  | 18 => (2, -3, 0)
  | 19 => (2, -3, 1)
  | 20 => (2, -2, -1)
  | 21 => (2, -2, 1)
  | 22 => (2, -1, -2)
  | 23 => (2, -1, 1)
  | 24 => (2, 0, -3)
  | 25 => (2, 0, 1)
  | 26 => (2, 1, -3)
  | 27 => (2, 1, -2)
  | 28 => (2, 1, -1)
  | 29 => (2, 1, 0)
  | 30 => (3, -2, -1)
  | 31 => (3, -2, 0)
  | 32 => (3, -1, -2)
  | 33 => (3, -1, 0)
  | 34 => (3, 0, -2)
  | _  => (3, 0, -1)

/-- The 5 degenerate equations corresponding to two elements of `{0, 1, c, d}` coinciding. -/
def degenEq : Fin 5 → Form
  | ⟨0, _⟩ => (1, 0, 0)
  | ⟨1, _⟩ => (0, 1, 0)
  | ⟨2, _⟩ => (1, 0, -1)
  | ⟨3, _⟩ => (0, 1, -1)
  | ⟨4, _⟩ => (1, -1, 0)

def subForm (f1 f2 : Form) : Form :=
  (f1.1 - f2.1, f1.2.1 - f2.2.1, f1.2.2 - f2.2.2)

def scaleForm (g : Int) (f : Form) : Form :=
  (g * f.1, g * f.2.1, g * f.2.2)

/-- Normalize a non-constant difference form by dividing out its `gcd` and fixing leading sign. -/
def normForm (f : Form) : Form :=
  let g : Int := Int.ofNat (Nat.gcd (Nat.gcd f.1.natAbs f.2.1.natAbs) f.2.2.natAbs)
  let (a, b, k) := if g == 0 then f else (f.1 / g, f.2.1 / g, f.2.2 / g)
  if a < 0 || (a == 0 && b < 0) || (a == 0 && b == 0 && k < 0) then (-a, -b, -k) else (a, b, k)

def isDegen (f : Form) : Bool :=
  (List.finRange 5).any fun idx => degenEq idx == f

def findNondeg (f : Form) : Option (Fin 36) :=
  (List.finRange 36).find? fun idx => nondegEq idx == f

/-- Classification of a pair `(i, j)` with `i < j`:
    `0` = constant diff, `1` = degenerate, `2 + idx` = unique non-degenerate eq index `idx < 36`. -/
def classifyPair (i j : Fin 12) : Nat :=
  let d := subForm (offForm i) (offForm j)
  if d.1 == 0 && d.2.1 == 0 then 0
  else
    let nd := normForm d
    if isDegen nd then 1
    else
      match findNondeg nd with
      | some idx => 2 + idx.val
      | none => 999

/-- Check that every pair `i < j` is validly classified, with `gcd ∈ {1,2,3}`,
    constant diffs in `{1,2,3}`, and every non-degenerate eq occurring at most once. -/
def checkPairClassification : Bool :=
  (List.finRange 12).all fun i =>
    (List.finRange 12).all fun j =>
      if !(i.val < j.val) then true
      else
        let d := subForm (offForm i) (offForm j)
        let cls := classifyPair i j
        if cls == 0 then
          d.1 == 0 && d.2.1 == 0 && 1 ≤ d.2.2.natAbs && d.2.2.natAbs ≤ 3
        else if cls == 1 then
          let nd := normForm d
          let g := Int.ofNat (Nat.gcd (Nat.gcd d.1.natAbs d.2.1.natAbs) d.2.2.natAbs)
          (1 ≤ g && g ≤ 3) && isDegen nd &&
            (scaleForm g nd == d || scaleForm (-g) nd == d)
        else if hlt : cls < 2 + 36 then
          if hge : 2 ≤ cls then
            let idx : Fin 36 := ⟨cls - 2, by omega⟩
            let nd := nondegEq idx
            let g := Int.ofNat (Nat.gcd (Nat.gcd d.1.natAbs d.2.1.natAbs) d.2.2.natAbs)
            let uniqueCheck := (List.finRange 12).all fun i' =>
              (List.finRange 12).all fun j' =>
                !(i'.val < j'.val) || (i == i' && j == j') || (classifyPair i' j' != cls)
            (1 ≤ g && g ≤ 3) && (scaleForm g nd == d || scaleForm (-g) nd == d) && uniqueCheck
          else false
        else false

theorem checkPairClassification_ok : checkPairClassification = true := by
  decide

/-- Check whether scaled tuple `(0, det, Nc, Nd)` violates distinctness or 3-AP-freeness over `Int`. -/
def invalidOverInt (det Nc Nd : Int) : Bool :=
  (Nc == 0) || (Nd == 0) || (Nc == det) || (Nd == det) || (Nc == Nd) ||
  (List.finRange 12).any fun i =>
    let v := evalFormScaled (offForm i) Nc Nd det
    v == 0 || v == det || v == Nc || v == Nd

/-- Check whether scaled tuple `(0, det, Nc, Nd)` violates distinctness or 3-AP-freeness mod `q`. -/
def invalidMod (q : Nat) (det Nc Nd : Int) : Bool :=
  let m := (q : Int)
  let r0 := (0 : Int) % m
  let r1 := det % m
  let rc := Nc % m
  let rd := Nd % m
  (r0 == r1) || (r0 == rc) || (r0 == rd) || (r1 == rc) || (r1 == rd) || (rc == rd) ||
  (List.finRange 12).any fun i =>
    let rv := evalFormScaled (offForm i) Nc Nd det % m
    rv == r0 || rv == r1 || rv == rc || rv == rd

/-- Check that every pairwise difference among `evalFormScaled (offForm i) Nc Nd det` has `|diff| ≤ 27`. -/
def allDiffsLe27 (det Nc Nd : Int) : Bool :=
  (List.finRange 12).all fun i =>
    (List.finRange 12).all fun j =>
      (evalFormScaled (offForm i) Nc Nd det - evalFormScaled (offForm j) Nc Nd det).natAbs ≤ 27

/-- Check one pair `(u, v)` (`u < v < 36`) of distinct non-degenerate equations. -/
def checkEqPair (u v : Fin 36) : Bool :=
  let e1 := nondegEq u
  let e2 := nondegEq v
  let det := e1.1 * e2.2.1 - e2.1 * e1.2.1
  if det == 0 then
    let d1 := (e1.1 * e2.2.2 - e2.1 * e1.2.2).natAbs
    let d2 := (e1.2.1 * e2.2.2 - e2.2.1 * e1.2.2).natAbs
    (1 ≤ d1 && d1 ≤ 8) || (1 ≤ d2 && d2 ≤ 8)
  else
    let Nc := (-e1.2.2) * e2.2.1 - (-e2.2.2) * e1.2.1
    let Nd := e1.1 * (-e2.2.2) - e2.1 * (-e1.2.2)
    let f : Fin 12 → Int := fun i => evalFormScaled (offForm i) Nc Nd det
    (1 ≤ det.natAbs && det.natAbs ≤ 9) &&
    (invalidOverInt det Nc Nd ||
      (distinctCountInt f ≥ 8 &&
       allDiffsLe27 det Nc Nd &&
       (invalidMod 17 det Nc Nd || distinctCountMod 17 f ≥ 8) &&
       (invalidMod 19 det Nc Nd || distinctCountMod 19 f ≥ 8) &&
       (invalidMod 23 det Nc Nd || distinctCountMod 23 f ≥ 8)))

/-- Verify all 630 pairs of distinct non-degenerate equations in pure kernel `decide`. -/
def checkAllEqPairs : Bool :=
  (List.finRange 36).all fun u =>
    (List.finRange 36).all fun v =>
      !(u.val < v.val) || checkEqPair u v

set_option maxHeartbeats 2000000 in
theorem checkAllEqPairs_ok : checkAllEqPairs = true := by
  decide

/-! ### Bridging theorems from the finite checks to all primes `p ≥ 17` -/

private theorem evalForm_sub (f1 f2 : Form) (c d : Int) :
    evalForm (subForm f1 f2) c d = evalForm f1 c d - evalForm f2 c d := by
  unfold evalForm subForm
  simp only [Int.sub_mul]
  omega

private theorem evalForm_scale (g : Int) (f : Form) (c d : Int) :
    evalForm (scaleForm g f) c d = g * evalForm f c d := by
  unfold evalForm scaleForm
  simp only [Int.mul_add, Int.mul_assoc]

private theorem cramer_c (e1 e2 : Form) (c d : Int) :
    (e1.1 * e2.2.1 - e2.1 * e1.2.1) * c - ((-e1.2.2) * e2.2.1 - (-e2.2.2) * e1.2.1) =
    e2.2.1 * evalForm e1 c d - e1.2.1 * evalForm e2 c d := by
  unfold evalForm
  have h1 : e2.2.1 * (e1.1 * c + e1.2.1 * d + e1.2.2) =
      e1.1 * e2.2.1 * c + e1.2.1 * e2.2.1 * d + e1.2.2 * e2.2.1 := by
    simp only [Int.mul_add]
    have ha : e2.2.1 * (e1.1 * c) = e1.1 * e2.2.1 * c := by
      rw [← Int.mul_assoc, Int.mul_comm e2.2.1 e1.1]
    have hb : e2.2.1 * (e1.2.1 * d) = e1.2.1 * e2.2.1 * d := by
      rw [← Int.mul_assoc, Int.mul_comm e2.2.1 e1.2.1]
    have hc : e2.2.1 * e1.2.2 = e1.2.2 * e2.2.1 := Int.mul_comm _ _
    omega
  have h2 : e1.2.1 * (e2.1 * c + e2.2.1 * d + e2.2.2) =
      e2.1 * e1.2.1 * c + e1.2.1 * e2.2.1 * d + e2.2.2 * e1.2.1 := by
    simp only [Int.mul_add]
    have ha : e1.2.1 * (e2.1 * c) = e2.1 * e1.2.1 * c := by
      rw [← Int.mul_assoc, Int.mul_comm e1.2.1 e2.1]
    have hb : e1.2.1 * (e2.2.1 * d) = e1.2.1 * e2.2.1 * d := by
      rw [← Int.mul_assoc]
    have hc : e1.2.1 * e2.2.2 = e2.2.2 * e1.2.1 := Int.mul_comm _ _
    omega
  have h3 : (e1.1 * e2.2.1 - e2.1 * e1.2.1) * c =
      e1.1 * e2.2.1 * c - e2.1 * e1.2.1 * c := Int.sub_mul _ _ _
  have h4 : (-e1.2.2) * e2.2.1 = -(e1.2.2 * e2.2.1) := Int.neg_mul _ _
  have h5 : (-e2.2.2) * e1.2.1 = -(e2.2.2 * e1.2.1) := Int.neg_mul _ _
  omega

private theorem cramer_d (e1 e2 : Form) (c d : Int) :
    (e1.1 * e2.2.1 - e2.1 * e1.2.1) * d - (e1.1 * (-e2.2.2) - e2.1 * (-e1.2.2)) =
    e1.1 * evalForm e2 c d - e2.1 * evalForm e1 c d := by
  unfold evalForm
  have h1 : e1.1 * (e2.1 * c + e2.2.1 * d + e2.2.2) =
      e1.1 * e2.1 * c + e1.1 * e2.2.1 * d + e1.1 * e2.2.2 := by
    simp only [Int.mul_add, Int.mul_assoc]
  have h2 : e2.1 * (e1.1 * c + e1.2.1 * d + e1.2.2) =
      e1.1 * e2.1 * c + e2.1 * e1.2.1 * d + e2.1 * e1.2.2 := by
    simp only [Int.mul_add]
    have ha : e2.1 * (e1.1 * c) = e1.1 * e2.1 * c := by
      rw [← Int.mul_assoc, Int.mul_comm e2.1 e1.1]
    have hb : e2.1 * (e1.2.1 * d) = e2.1 * e1.2.1 * d := by
      rw [← Int.mul_assoc]
    omega
  have h3 : (e1.1 * e2.2.1 - e2.1 * e1.2.1) * d =
      e1.1 * e2.2.1 * d - e2.1 * e1.2.1 * d := Int.sub_mul _ _ _
  have h4 : e1.1 * (-e2.2.2) = -(e1.1 * e2.2.2) := Int.mul_neg _ _
  have h5 : e2.1 * (-e1.2.2) = -(e2.1 * e1.2.2) := Int.mul_neg _ _
  omega

private theorem parallel_elim_a (e1 e2 : Form) (c d : Int) (hpar : e1.1 * e2.2.1 - e2.1 * e1.2.1 = 0) :
    e1.1 * e2.2.2 - e2.1 * e1.2.2 = e1.1 * evalForm e2 c d - e2.1 * evalForm e1 c d := by
  have h := cramer_d e1 e2 c d
  rw [hpar] at h
  simp only [Int.zero_mul, Int.mul_neg] at h
  omega

private theorem parallel_elim_b (e1 e2 : Form) (c d : Int) (hpar : e1.1 * e2.2.1 - e2.1 * e1.2.1 = 0) :
    e1.2.1 * e2.2.2 - e2.2.1 * e1.2.2 = e1.2.1 * evalForm e2 c d - e2.2.1 * evalForm e1 c d := by
  have h := cramer_c e1 e2 c d
  rw [hpar] at h
  have h1 : (-e1.2.2) * e2.2.1 = -(e2.2.1 * e1.2.2) := by
    rw [Int.neg_mul, Int.mul_comm]
  have h2 : (-e2.2.2) * e1.2.1 = -(e1.2.1 * e2.2.2) := by
    rw [Int.neg_mul, Int.mul_comm]
  rw [Int.zero_mul, h1, h2] at h
  omega

private theorem scaled_eval_diff (f : Form) (c d Nc Nd det : Int) :
    det * evalForm f c d - evalFormScaled f Nc Nd det =
    f.1 * (det * c - Nc) + f.2.1 * (det * d - Nd) := by
  unfold evalForm evalFormScaled
  have h1 : det * (f.1 * c + f.2.1 * d + f.2.2) =
      f.1 * (det * c) + f.2.1 * (det * d) + f.2.2 * det := by
    simp only [Int.mul_add]
    have ha : det * (f.1 * c) = f.1 * (det * c) := Int.mul_left_comm det f.1 c
    have hb : det * (f.2.1 * d) = f.2.1 * (det * d) := Int.mul_left_comm det f.2.1 d
    have hc : det * f.2.2 = f.2.2 * det := Int.mul_comm det f.2.2
    omega
  simp only [Int.mul_sub]
  omega

private theorem dvd_linear_comb {p : Nat} {u v x y : Int}
    (hx : (p : Int) ∣ x) (hy : (p : Int) ∣ y) : (p : Int) ∣ u * x - v * y := by
  rcases hx with ⟨kx, hkx⟩
  rcases hy with ⟨ky, hky⟩
  refine ⟨u * kx - v * ky, ?_⟩
  rw [hkx, hky, Int.mul_sub]
  have h1 : u * ((p : Int) * kx) = (p : Int) * (u * kx) := Int.mul_left_comm u (p : Int) kx
  have h2 : v * ((p : Int) * ky) = (p : Int) * (v * ky) := Int.mul_left_comm v (p : Int) ky
  omega

private theorem dvd_linear_comb_add {p : Nat} {u v x y : Int}
    (hx : (p : Int) ∣ x) (hy : (p : Int) ∣ y) : (p : Int) ∣ u * x + v * y := by
  rcases hx with ⟨kx, hkx⟩
  rcases hy with ⟨ky, hky⟩
  refine ⟨u * kx + v * ky, ?_⟩
  rw [hkx, hky, Int.mul_add]
  have h1 : u * ((p : Int) * kx) = (p : Int) * (u * kx) := Int.mul_left_comm u (p : Int) kx
  have h2 : v * ((p : Int) * ky) = (p : Int) * (v * ky) := Int.mul_left_comm v (p : Int) ky
  omega

private theorem not_degen_dvd {p : Nat} {c d : Int} (hB : Distinct4Mod p c d)
    (e : Form) (he : isDegen e = true) :
    ¬ ((p : Int) ∣ evalForm e c d) := by
  unfold isDegen at he
  simp only [List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq] at he
  rcases he with ⟨idx, hidx⟩
  subst hidx
  intro hdvd
  match idx with
  | ⟨0, _⟩ =>
    apply hB.2.1; unfold ModEq; unfold evalForm degenEq at hdvd
    have : 0 - c = -(1 * c + 0 * d + 0) := by omega
    rw [this]; exact Int.dvd_neg.mpr hdvd
  | ⟨1, _⟩ =>
    apply hB.2.2.1; unfold ModEq; unfold evalForm degenEq at hdvd
    have : 0 - d = -(0 * c + 1 * d + 0) := by omega
    rw [this]; exact Int.dvd_neg.mpr hdvd
  | ⟨2, _⟩ =>
    apply hB.2.2.2.1; unfold ModEq; unfold evalForm degenEq at hdvd
    have : 1 - c = -(1 * c + 0 * d + -1) := by omega
    rw [this]; exact Int.dvd_neg.mpr hdvd
  | ⟨3, _⟩ =>
    apply hB.2.2.2.2.1; unfold ModEq; unfold evalForm degenEq at hdvd
    have : 1 - d = -(0 * c + 1 * d + -1) := by omega
    rw [this]; exact Int.dvd_neg.mpr hdvd
  | ⟨4, _⟩ =>
    apply hB.2.2.2.2.2; unfold ModEq; unfold evalForm degenEq at hdvd
    have : c - d = 1 * c + -1 * d + 0 := by omega
    rw [this]; exact hdvd

/-- Any colliding pair `(i, j)` (`i < j`) under `Distinct4Mod` and prime `p ≥ 17`
    yields a non-degenerate equation index `idx < 36` with `p ∣ evalForm (nondegEq idx) c d`. -/
private theorem collision_gives_nondeg {p : Nat} (hp : IsPrime p) (hp17 : p ≥ 17)
    {c d : Int} (hB : Distinct4Mod p c d)
    {i j : Fin 12} (hij : i.val < j.val)
    (hcoll : ModEq p (offVal c d i) (offVal c d j)) :
    ∃ idx : Fin 36, classifyPair i j = 2 + idx.val ∧ (p : Int) ∣ evalForm (nondegEq idx) c d := by
  have hchk := checkPairClassification_ok
  unfold checkPairClassification at hchk
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
  have hij_chk := hchk i j
  have hlt_false : (!(i.val < j.val)) = false := by simp [hij]
  simp only [hlt_false, Bool.false_eq_true, ↓reduceIte] at hij_chk
  have hd_dvd : (p : Int) ∣ evalForm (subForm (offForm i) (offForm j)) c d := by
    rw [evalForm_sub]
    exact hcoll
  by_cases hcls0 : classifyPair i j = 0
  · simp only [hcls0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hij_chk
    rcases hij_chk with ⟨⟨⟨ha0, hb0⟩, hk1⟩, hk3⟩
    have hev : evalForm (subForm (offForm i) (offForm j)) c d = (subForm (offForm i) (offForm j)).2.2 := by
      unfold evalForm; rw [ha0, hb0]; omega
    rw [hev] at hd_dvd
    have hne : (subForm (offForm i) (offForm j)).2.2 ≠ 0 := by omega
    exact absurd hd_dvd (not_dvd_of_natAbs_lt hne (by omega))
  · by_cases hcls1 : classifyPair i j = 1
    · simp only [hcls1, beq_iff_eq, show (1 : Nat) ≠ 0 by omega, ↓reduceIte,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hij_chk
      rcases hij_chk with ⟨⟨⟨hg1, hg3⟩, hdeg⟩, hsc⟩
      let nd := normForm (subForm (offForm i) (offForm j))
      let g : Int := Int.ofNat (Nat.gcd (Nat.gcd (subForm (offForm i) (offForm j)).1.natAbs
        (subForm (offForm i) (offForm j)).2.1.natAbs) (subForm (offForm i) (offForm j)).2.2.natAbs)
      have hnd_dvd : (p : Int) ∣ evalForm nd c d := by
        rcases hsc with hpos | hneg
        · rw [← hpos, evalForm_scale] at hd_dvd
          rcases hp.dvd_mul_int hd_dvd with hg_dvd | hnd
          · exact absurd hg_dvd (not_dvd_of_natAbs_lt (by omega) (by omega))
          · exact hnd
        · rw [← hneg, evalForm_scale] at hd_dvd
          rcases hp.dvd_mul_int hd_dvd with hg_dvd | hnd
          · exact absurd hg_dvd (not_dvd_of_natAbs_lt (by omega) (by omega))
          · exact hnd
      exact absurd hnd_dvd (not_degen_dvd hB nd hdeg)
    · have hcls_lt : classifyPair i j < 2 + 36 := by
        by_cases hlt : classifyPair i j < 2 + 36
        · exact hlt
        · exfalso
          simp only [beq_iff_eq, hcls0, hcls1, hlt, ↓reduceIte] at hij_chk
          exact Bool.false_ne_true hij_chk
      have hcls_ge2 : 2 ≤ classifyPair i j := by omega
      simp only [beq_iff_eq, hcls0, hcls1, hcls_lt, hcls_ge2, ↓reduceDIte, ↓reduceIte,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hij_chk
      rcases hij_chk with ⟨⟨⟨hg1, hg3⟩, hsc⟩, _⟩
      let idx : Fin 36 := ⟨classifyPair i j - 2, by omega⟩
      have hidx_eq : classifyPair i j = 2 + idx.val := by simp [idx]; omega
      let g : Int := Int.ofNat (Nat.gcd (Nat.gcd (subForm (offForm i) (offForm j)).1.natAbs
        (subForm (offForm i) (offForm j)).2.1.natAbs) (subForm (offForm i) (offForm j)).2.2.natAbs)
      have hnd_dvd : (p : Int) ∣ evalForm (nondegEq idx) c d := by
        rcases hsc with hpos | hneg
        · rw [← hpos, evalForm_scale] at hd_dvd
          rcases hp.dvd_mul_int hd_dvd with hg_dvd | hnd
          · exact absurd hg_dvd (not_dvd_of_natAbs_lt (by omega) (by omega))
          · exact hnd
        · rw [← hneg, evalForm_scale] at hd_dvd
          rcases hp.dvd_mul_int hd_dvd with hg_dvd | hnd
          · exact absurd hg_dvd (not_dvd_of_natAbs_lt (by omega) (by omega))
          · exact hnd
      exact ⟨idx, hidx_eq, hnd_dvd⟩

/-- Distinct colliding pairs produce distinct non-degenerate equation indices. -/
private theorem distinct_pairs_distinct_idx
    {i1 j1 i2 j2 : Fin 12} (h1 : i1.val < j1.val) (h2 : i2.val < j2.val)
    (hne : ¬(i1 = i2 ∧ j1 = j2))
    {idx1 idx2 : Fin 36}
    (hc1 : classifyPair i1 j1 = 2 + idx1.val)
    (hc2 : classifyPair i2 j2 = 2 + idx2.val) :
    idx1 ≠ idx2 := by
  intro heq
  have hchk := checkPairClassification_ok
  unfold checkPairClassification at hchk
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
  have h1chk := hchk i1 j1
  have hlt1 : (!(i1.val < j1.val)) = false := by simp [h1]
  have hcls0 : classifyPair i1 j1 ≠ 0 := by omega
  have hcls1 : classifyPair i1 j1 ≠ 1 := by omega
  have hclslt : classifyPair i1 j1 < 2 + 36 := by omega
  have hclsge : 2 ≤ classifyPair i1 j1 := by omega
  simp only [hlt1, Bool.false_eq_true, beq_iff_eq, hcls0, hcls1, hclslt, hclsge,
    ↓reduceDIte, ↓reduceIte, Bool.and_eq_true] at h1chk
  have huniq := h1chk.2
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at huniq
  have hu := huniq i2 j2
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hu
  rcases hu with (hnotlt | hpair_eq) | hcls_ne
  · exact hnotlt h2
  · exact hne hpair_eq
  · apply hcls_ne
    rw [hc1, hc2, heq]

private theorem nodup_filter {α : Type} (p : α → Bool) : ∀ {L : List α}, L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]
      exact nodup_filter p hxs
    · simp only [List.filter_cons, hpx, ↓reduceIte]
      refine List.nodup_cons.mpr ⟨?_, nodup_filter p hxs⟩
      intro hmem
      exact hx (List.mem_filter.mp hmem).1

/-- If `distinctCountMod p f ≤ 10`, there exist two distinct colliding pairs `(i₁, j₁) ≠ (i₂, j₂)`. -/
private theorem two_colliding_pairs_of_count_le_10 {p : Nat} (hp : 0 < p) (f : Fin 12 → Int)
    (hle : distinctCountMod p f ≤ 10) :
    ∃ i1 j1 i2 j2 : Fin 12, i1.val < j1.val ∧ i2.val < j2.val ∧
      ¬(i1 = i2 ∧ j1 = j2) ∧ ModEq p (f i1) (f j1) ∧ ModEq p (f i2) (f j2) := by
  let keep : Fin 12 → Bool := fun i =>
    (List.finRange 12).all fun j => !(j.val < i.val) || (f j % (p : Int) != f i % (p : Int))
  have hlen : ((List.finRange 12).filter keep).length ≤ 10 := hle
  have hnot_len : ((List.finRange 12).filter (fun i => !keep i)).length ≥ 2 := by
    have hsum : ((List.finRange 12).filter keep).length +
        ((List.finRange 12).filter (fun i => !keep i)).length = (List.finRange 12).length := by
      have hpart : ∀ (L : List (Fin 12)),
          (L.filter keep).length + (L.filter (fun i => !keep i)).length = L.length := by
        intro L; induction L with
        | nil => simp
        | cons x xs ih =>
          cases hkx : keep x <;> simp [hkx] <;> omega
      exact hpart (List.finRange 12)
    have h12 : (List.finRange 12).length = 12 := List.length_finRange
    omega
  have hnodup : ((List.finRange 12).filter (fun i => !keep i)).Nodup :=
    nodup_filter _ (List.nodup_finRange 12)
  cases hlist : (List.finRange 12).filter (fun i => !keep i) with
  | nil => rw [hlist] at hnot_len; simp at hnot_len
  | cons a rest =>
    cases rest with
    | nil => rw [hlist] at hnot_len; simp at hnot_len
    | cons b tail =>
      rw [hlist] at hnodup
      have hab_ne : a ≠ b := by
        intro heq; subst heq
        have := (List.nodup_cons.mp hnodup).1
        exact this List.mem_cons_self
      have ha_mem : a ∈ (List.finRange 12).filter (fun i => !keep i) := by rw [hlist]; simp
      have hb_mem : b ∈ (List.finRange 12).filter (fun i => !keep i) := by rw [hlist]; simp
      have ha_nk : keep a = false := by
        have := (List.mem_filter.mp ha_mem).2; simpa using this
      have hb_nk : keep b = false := by
        have := (List.mem_filter.mp hb_mem).2; simpa using this
      have extract_pred : ∀ x : Fin 12, keep x = false →
          ∃ y : Fin 12, y.val < x.val ∧ ModEq p (f y) (f x) := by
        intro x hkx
        simp only [keep, List.all_eq_false, List.mem_finRange, true_and] at hkx
        rcases hkx with ⟨y, hy⟩
        have hfalse : (!(y.val < x.val) || (f y % (p : Int) != f x % (p : Int))) = false :=
          Bool.eq_false_iff.mpr hy
        rw [Bool.or_eq_false_iff] at hfalse
        have hylt : y.val < x.val := by
          have := hfalse.1
          simpa using this
        have hmod : f y % (p : Int) = f x % (p : Int) := by
          have := hfalse.2
          simpa using this
        exact ⟨y, hylt, (modEq_iff_emod hp (f y) (f x)).mpr hmod⟩
      obtain ⟨ya, hya_lt, hya_eq⟩ := extract_pred a ha_nk
      obtain ⟨yb, hyb_lt, hyb_eq⟩ := extract_pred b hb_nk
      exact ⟨ya, a, yb, b, hya_lt, hyb_lt, fun h => hab_ne h.2, hya_eq, hyb_eq⟩

private theorem prime_between_17_29 {p : Nat} (hp : IsPrime p) (h17 : p ≥ 17) (h29 : p < 29) :
    p = 17 ∨ p = 19 ∨ p = 23 := by
  have hcomp : ∀ n d : Nat, d ∣ n → d ≠ 1 → d ≠ n → ¬ IsPrime n := by
    intro n d hd h1 hn hpr
    rcases hpr.2 d hd with rfl | rfl
    · exact h1 rfl
    · exact hn rfl
  have hcases : p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨
      p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; rfl
  · exact absurd hp (hcomp 18 2 (by decide) (by decide) (by decide))
  · right; left; rfl
  · exact absurd hp (hcomp 20 2 (by decide) (by decide) (by decide))
  · exact absurd hp (hcomp 21 3 (by decide) (by decide) (by decide))
  · exact absurd hp (hcomp 22 2 (by decide) (by decide) (by decide))
  · right; right; rfl
  · exact absurd hp (hcomp 24 2 (by decide) (by decide) (by decide))
  · exact absurd hp (hcomp 25 5 (by decide) (by decide) (by decide))
  · exact absurd hp (hcomp 26 2 (by decide) (by decide) (by decide))
  · exact absurd hp (hcomp 27 3 (by decide) (by decide) (by decide))
  · exact absurd hp (hcomp 28 2 (by decide) (by decide) (by decide))

private theorem distinctCountMod_eq_of_scaled {p : Nat} (hp : IsPrime p)
    {det : Int} (hdet : ¬ ((p : Int) ∣ det))
    (f g : Fin 12 → Int) (hfg : ∀ i : Fin 12, ModEq p (det * f i) (g i)) :
    distinctCountMod p f = distinctCountMod p g := by
  unfold distinctCountMod
  congr 1
  apply List.filter_congr
  intro i _
  have hiff : ∀ j : Fin 12, (f j % (p : Int) = f i % (p : Int)) ↔ (g j % (p : Int) = g i % (p : Int)) := by
    intro j
    rw [← modEq_iff_emod hp.pos, ← modEq_iff_emod hp.pos]
    constructor
    · intro h
      exact (hfg j).symm.trans ((h.mul_left det).trans (hfg i))
    · intro h
      exact ModEq.cancel_left hp hdet ((hfg j).trans (h.trans (hfg i).symm))
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne]
  constructor <;> intro h j <;> specialize h j
  · rcases h with h1 | h2
    · left; exact h1
    · right; intro heq; exact h2 ((hiff j).mpr heq)
  · rcases h with h1 | h2
    · left; exact h1
    · right; intro heq; exact h2 ((hiff j).mp heq)

private theorem distinctCountMod_eq_int_of_diffs_lt {p : Nat} (hp : 0 < p) (hp29 : p ≥ 29)
    (g : Fin 12 → Int)
    (hdiffs : ∀ i j : Fin 12, (g i - g j).natAbs ≤ 27) :
    distinctCountMod p g = distinctCountInt g := by
  unfold distinctCountMod distinctCountInt
  congr 1
  apply List.filter_congr
  intro i _
  have hiff : ∀ j : Fin 12, (g j % (p : Int) = g i % (p : Int)) ↔ (g j = g i) := by
    intro j
    rw [← modEq_iff_emod hp]
    constructor
    · intro h
      by_cases heq : g j = g i
      · exact heq
      · exfalso
        have hne' : g j - g i ≠ 0 := by omega
        have hlt : (g j - g i).natAbs < p := by have := hdiffs j i; omega
        exact not_dvd_of_natAbs_lt hne' hlt h
    · intro h; rw [h]; exact ModEq.refl p _
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne]
  constructor <;> intro h j <;> specialize h j
  · rcases h with h1 | h2
    · left; exact h1
    · right; intro heq; exact h2 ((hiff j).mpr heq)
  · rcases h with h1 | h2
    · left; exact h1
    · right; intro heq; exact h2 ((hiff j).mp heq)

private theorem contra_of_invalidMod {p : Nat} (hp : IsPrime p)
    {c d det Nc Nd : Int}
    (hdet : ¬ ((p : Int) ∣ det))
    (hc : ModEq p (det * c) Nc)
    (hd : ModEq p (det * d) Nd)
    (hB : Distinct4Mod p c d)
    (h3ap : ThreeAPFree4Mod p c d)
    (hinv : invalidMod p det Nc Nd = true) : False := by
  have hscaled : ∀ i : Fin 12, ModEq p (det * offVal c d i) (evalFormScaled (offForm i) Nc Nd det) := by
    intro i
    unfold ModEq offVal
    rw [scaled_eval_diff]
    exact dvd_linear_comb_add hc hd
  have hcancel_eq : ∀ x y x' y' : Int,
      ModEq p (det * x) x' → ModEq p (det * y) y' →
      x' % (p : Int) = y' % (p : Int) → ModEq p x y := by
    intro x y x' y' hx hy hmod
    have hxy' : ModEq p x' y' := (modEq_iff_emod hp.pos x' y').mpr hmod
    exact ModEq.cancel_left hp hdet (hx.trans (hxy'.trans hy.symm))
  have h0 : ModEq p (det * 0) 0 := by simp [ModEq]
  have h1 : ModEq p (det * 1) det := by simp [ModEq]
  unfold invalidMod at hinv
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange, true_and] at hinv
  rcases hinv with (((((h | h) | h) | h) | h) | h) | ⟨i, hi⟩
  · exact hB.1 (hcancel_eq 0 1 0 det h0 h1 h)
  · exact hB.2.1 (hcancel_eq 0 c 0 Nc h0 hc h)
  · exact hB.2.2.1 (hcancel_eq 0 d 0 Nd h0 hd h)
  · exact hB.2.2.2.1 (hcancel_eq 1 c det Nc h1 hc h)
  · exact hB.2.2.2.2.1 (hcancel_eq 1 d det Nd h1 hd h)
  · exact hB.2.2.2.2.2 (hcancel_eq c d Nc Nd hc hd h)
  · rcases hi with ((h | h) | h) | h
    · exact (h3ap i).1 (hcancel_eq (offVal c d i) 0 _ 0 (hscaled i) h0 h)
    · exact (h3ap i).2.1 (hcancel_eq (offVal c d i) 1 _ det (hscaled i) h1 h)
    · exact (h3ap i).2.2.1 (hcancel_eq (offVal c d i) c _ Nc (hscaled i) hc h)
    · exact (h3ap i).2.2.2 (hcancel_eq (offVal c d i) d _ Nd (hscaled i) hd h)

private theorem invalidMod_of_invalidOverInt (p : Nat) {det Nc Nd : Int}
    (h : invalidOverInt det Nc Nd = true) : invalidMod p det Nc Nd = true := by
  unfold invalidOverInt at h
  unfold invalidMod
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange, true_and] at h ⊢
  rcases h with ((((h | h) | h) | h) | h) | ⟨i, hi⟩
  · left; left; left; left; left; right; rw [h]
  · left; left; left; left; right; rw [h]
  · left; left; left; right; rw [h]
  · left; left; right; rw [h]
  · left; right; rw [h]
  · right; refine ⟨i, ?_⟩
    rcases hi with ((h | h) | h) | h
    · left; left; left; rw [h]
    · left; left; right; rw [h]
    · left; right; rw [h]
    · right; rw [h]

/-- Soundness of `checkEqPair u v = true` for ANY prime `p ≥ 17`. -/
private theorem checkEqPair_sound {p : Nat} (hp : IsPrime p) (hp17 : p ≥ 17)
    {c d : Int} (hB : Distinct4Mod p c d) (h3ap : ThreeAPFree4Mod p c d)
    {u v : Fin 36} (huv : u.val < v.val)
    (he1 : (p : Int) ∣ evalForm (nondegEq u) c d)
    (he2 : (p : Int) ∣ evalForm (nondegEq v) c d) :
    distinctCountMod p (offVal c d) ≥ 8 := by
  have hall := checkAllEqPairs_ok
  unfold checkAllEqPairs at hall
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hall
  have hchk := hall u v
  have hlt_f : (!(u.val < v.val)) = false := by simp [huv]
  simp only [hlt_f, Bool.false_or] at hchk
  unfold checkEqPair at hchk
  let e1 := nondegEq u
  let e2 := nondegEq v
  let det := e1.1 * e2.2.1 - e2.1 * e1.2.1
  by_cases hdet0 : det = 0
  · simp only [e1, e2, det] at hdet0
    simp only [hdet0, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hchk
    rcases hchk with ⟨hd1_lo, hd1_hi⟩ | ⟨hd2_lo, hd2_hi⟩
    · have hdvd : (p : Int) ∣ e1.1 * e2.2.2 - e2.1 * e1.2.2 := by
        rw [parallel_elim_a e1 e2 c d hdet0]
        exact dvd_linear_comb he2 he1
      dsimp only [e1, e2] at hdvd
      exact absurd hdvd (not_dvd_of_natAbs_lt (by omega) (by omega))
    · have hdvd : (p : Int) ∣ e1.2.1 * e2.2.2 - e2.2.1 * e1.2.2 := by
        rw [parallel_elim_b e1 e2 c d hdet0]
        exact dvd_linear_comb he2 he1
      dsimp only [e1, e2] at hdvd
      exact absurd hdvd (not_dvd_of_natAbs_lt (by omega) (by omega))
  · simp only [e1, e2, det] at hdet0
    simp only [beq_iff_eq, hdet0, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hdet_lo, hdet_hi⟩, hcase⟩
    have hdet_ndvd : ¬ ((p : Int) ∣ det) := by
      dsimp only [det, e1, e2]
      exact not_dvd_of_natAbs_lt hdet0 (by omega)
    let Nc := (-e1.2.2) * e2.2.1 - (-e2.2.2) * e1.2.1
    let Nd := e1.1 * (-e2.2.2) - e2.1 * (-e1.2.2)
    have hc : ModEq p (det * c) Nc := by
      unfold ModEq; rw [cramer_c e1 e2 c d]; exact dvd_linear_comb he1 he2
    have hd : ModEq p (det * d) Nd := by
      unfold ModEq; rw [cramer_d e1 e2 c d]; exact dvd_linear_comb he2 he1
    have hscaled : ∀ i : Fin 12, ModEq p (det * offVal c d i) (evalFormScaled (offForm i) Nc Nd det) := by
      intro i; unfold ModEq offVal; rw [scaled_eval_diff]; exact dvd_linear_comb_add hc hd
    rcases hcase with hinvZ | ⟨⟨⟨⟨hint8, hdiffs⟩, hm17⟩, hm19⟩, hm23⟩
    · exact False.elim (contra_of_invalidMod hp hdet_ndvd hc hd hB h3ap
        (invalidMod_of_invalidOverInt p hinvZ))
    · rw [distinctCountMod_eq_of_scaled hp hdet_ndvd (offVal c d)
            (fun i => evalFormScaled (offForm i) Nc Nd det) hscaled]
      by_cases hp29 : p ≥ 29
      · have hdiff_le : ∀ i j : Fin 12,
            (evalFormScaled (offForm i) Nc Nd det - evalFormScaled (offForm j) Nc Nd det).natAbs ≤ 27 := by
          unfold allDiffsLe27 at hdiffs
          simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hdiffs
          exact hdiffs
        rw [distinctCountMod_eq_int_of_diffs_lt hp.pos hp29 _ hdiff_le]
        exact hint8
      · rcases prime_between_17_29 hp hp17 (by omega) with rfl | rfl | rfl
        · rcases hm17 with hinv | hcnt
          · exact False.elim (contra_of_invalidMod hp hdet_ndvd hc hd hB h3ap hinv)
          · exact hcnt
        · rcases hm19 with hinv | hcnt
          · exact False.elim (contra_of_invalidMod hp hdet_ndvd hc hd hB h3ap hinv)
          · exact hcnt
        · rcases hm23 with hinv | hcnt
          · exact False.elim (contra_of_invalidMod hp hdet_ndvd hc hd hB h3ap hinv)
          · exact hcnt

/-- **Theorem 3 (Main Theorem):**
    For every prime `p ≥ 17` and every 3-AP-free 4-element subset `B = {0, 1, c, d} ⊂ Z/pZ`,
    the 12 off-diagonal elements of `2B - B` take at least 8 distinct values modulo `p`.
    Since they are disjoint from `B` (4 elements), `|2B - B| ≥ 4 + 8 = 12`. -/
theorem theorem3_all_primes
    (p : Nat) (hp : IsPrime p) (hp17 : p ≥ 17)
    (c d : Int)
    (hB : Distinct4Mod p c d)
    (h3ap : ThreeAPFree4Mod p c d) :
    distinctCountMod p (offVal c d) ≥ 8 := by
  by_cases hge : distinctCountMod p (offVal c d) ≥ 8
  · exact hge
  · exfalso
    have hle10 : distinctCountMod p (offVal c d) ≤ 10 := by omega
    obtain ⟨i1, j1, i2, j2, h1, h2, hne, hcoll1, hcoll2⟩ :=
      two_colliding_pairs_of_count_le_10 hp.pos (offVal c d) hle10
    obtain ⟨idx1, hc1, he1⟩ := collision_gives_nondeg hp hp17 hB h1 hcoll1
    obtain ⟨idx2, hc2, he2⟩ := collision_gives_nondeg hp hp17 hB h2 hcoll2
    have hidx_ne : idx1 ≠ idx2 := distinct_pairs_distinct_idx h1 h2 hne hc1 hc2
    have hge8 : distinctCountMod p (offVal c d) ≥ 8 := by
      by_cases hord : idx1.val < idx2.val
      · exact checkEqPair_sound hp hp17 hB h3ap hord he1 he2
      · have hord2 : idx2.val < idx1.val := by
          have : idx1.val ≠ idx2.val := fun h => hidx_ne (Fin.ext h)
          omega
        exact checkEqPair_sound hp hp17 hB h3ap hord2 he2 he1
    omega

end RestrictedSumsets
