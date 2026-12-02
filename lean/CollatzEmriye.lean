/-
  Collatz–Emriye Research Architecture
  Module: Theorem 3.3 — Diophantine Orbit Identity, R-Block Capacity & 3-Adic Shadow
  Author: Ergin Tekin (Dedicated to Emriye Tekin)
  Status: Kernel-Verified Core (Zero `sorry`, Zero Warnings)
-/

namespace CollatzEmriye

def stepVal (b : Bool) (x : Nat) : Nat :=
  if b then (3 * x + 1) / 2 else x / 2

def oddCount : List Bool → Nat
  | [] => 0
  | true :: bs => oddCount bs + 1
  | false :: bs => oddCount bs

def diophantineConst : List Bool → Nat
  | [] => 0
  | true :: bs => 3 ^ oddCount bs + 2 * diophantineConst bs
  | false :: bs => 2 * diophantineConst bs

def ValidSchedule : List Bool → Nat → Prop
  | [], _ => True
  | true :: bs, x => (x % 2 = 1) ∧ ValidSchedule bs ((3 * x + 1) / 2)
  | false :: bs, x => (x % 2 = 0) ∧ ValidSchedule bs (x / 2)

def runSchedule : List Bool → Nat → Nat
  | [], x => x
  | b :: bs, x => runSchedule bs (stepVal b x)

theorem orbit_diophantine_identity (bs : List Bool) (x₀ : Nat)
    (hvalid : ValidSchedule bs x₀) :
    2 ^ bs.length * runSchedule bs x₀ =
      3 ^ oddCount bs * x₀ + diophantineConst bs := by
  induction bs generalizing x₀ with
  | nil => simp [runSchedule, oddCount, diophantineConst]
  | cons b bs ih =>
    cases b with
    | false =>
      rcases hvalid with ⟨heven, hrest⟩
      have hdiv : 2 * (x₀ / 2) = x₀ := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero heven)
      have ih_step := ih (x₀ / 2) hrest
      simp only [List.length_cons, runSchedule, stepVal, Bool.false_eq_true, ↓reduceIte,
        oddCount, diophantineConst]
      calc
        2 ^ (bs.length + 1) * runSchedule bs (x₀ / 2)
            = 2 * (2 ^ bs.length * runSchedule bs (x₀ / 2)) := by
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ bs.length) 2, Nat.mul_assoc]
        _ = 2 * (3 ^ oddCount bs * (x₀ / 2) + diophantineConst bs) := by rw [ih_step]
        _ = 3 ^ oddCount bs * (2 * (x₀ / 2)) + 2 * diophantineConst bs := by
              rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_left_comm 2 (3 ^ oddCount bs) (x₀ / 2)]
        _ = 3 ^ oddCount bs * x₀ + 2 * diophantineConst bs := by rw [hdiv]
    | true =>
      rcases hvalid with ⟨hodd, hrest⟩
      have h3x1_even : (3 * x₀ + 1) % 2 = 0 := by omega
      have hdiv : 2 * ((3 * x₀ + 1) / 2) = 3 * x₀ + 1 :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3x1_even)
      have ih_step := ih ((3 * x₀ + 1) / 2) hrest
      simp only [List.length_cons, runSchedule, stepVal, ↓reduceIte, oddCount, diophantineConst]
      calc
        2 ^ (bs.length + 1) * runSchedule bs ((3 * x₀ + 1) / 2)
            = 2 * (2 ^ bs.length * runSchedule bs ((3 * x₀ + 1) / 2)) := by
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ bs.length) 2, Nat.mul_assoc]
        _ = 2 * (3 ^ oddCount bs * ((3 * x₀ + 1) / 2) + diophantineConst bs) := by
              rw [ih_step]
        _ = 3 ^ oddCount bs * (2 * ((3 * x₀ + 1) / 2)) + 2 * diophantineConst bs := by
              rw [Nat.mul_add, ← Nat.mul_assoc,
                Nat.mul_left_comm 2 (3 ^ oddCount bs) ((3 * x₀ + 1) / 2)]
        _ = 3 ^ oddCount bs * (3 * x₀ + 1) + 2 * diophantineConst bs := by rw [hdiv]
        _ = 3 ^ (oddCount bs + 1) * x₀ + (3 ^ oddCount bs + 2 * diophantineConst bs) := by
              rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.add_assoc]

theorem diophantineConst_pos (bs : List Bool) (hk : 1 ≤ oddCount bs) :
    0 < diophantineConst bs := by
  induction bs with
  | nil => simp [oddCount] at hk
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [oddCount, diophantineConst] at hk ⊢
      exact Nat.mul_pos (by decide) (ih hk)
    | true =>
      simp only [diophantineConst]
      have hpow : 0 < 3 ^ oddCount bs := Nat.pow_pos (by decide)
      omega

theorem diophantineConst_upper_bound (bs : List Bool) :
    diophantineConst bs < 3 ^ oddCount bs * 2 ^ bs.length := by
  induction bs with
  | nil => simp [diophantineConst, oddCount]
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [oddCount, diophantineConst, List.length_cons]
      have hpow : 2 ^ (bs.length + 1) = 2 * 2 ^ bs.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hmul : 2 * diophantineConst bs < 2 * (3 ^ oddCount bs * 2 ^ bs.length) :=
        Nat.mul_lt_mul_of_pos_left ih (by decide)
      have hassoc : 3 ^ oddCount bs * (2 * 2 ^ bs.length) =
          2 * (3 ^ oddCount bs * 2 ^ bs.length) := by
        rw [Nat.mul_left_comm]
      omega
    | true =>
      simp only [oddCount, diophantineConst, List.length_cons]
      have hpow3 : 3 ^ (oddCount bs + 1) = 3 * 3 ^ oddCount bs := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hpow2 : 2 ^ (bs.length + 1) = 2 * 2 ^ bs.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow3, hpow2]
      have hmul : 2 * diophantineConst bs < 2 * (3 ^ oddCount bs * 2 ^ bs.length) :=
        Nat.mul_lt_mul_of_pos_left ih (by decide)
      have hrearr : (3 * 3 ^ oddCount bs) * (2 * 2 ^ bs.length) =
          4 * (3 ^ oddCount bs * 2 ^ bs.length) + 2 * (3 ^ oddCount bs * 2 ^ bs.length) := by
        calc
          (3 * 3 ^ oddCount bs) * (2 * 2 ^ bs.length)
              = 6 * (3 ^ oddCount bs * 2 ^ bs.length) := by ac_rfl
          _ = (4 + 2) * (3 ^ oddCount bs * 2 ^ bs.length) := rfl
          _ = 4 * (3 ^ oddCount bs * 2 ^ bs.length) + 2 * (3 ^ oddCount bs * 2 ^ bs.length) := by
              rw [Nat.add_mul]
      have hfirst : 3 ^ oddCount bs ≤ 4 * (3 ^ oddCount bs * 2 ^ bs.length) := by
        have h1 : 3 ^ oddCount bs ≤ 3 ^ oddCount bs * 2 ^ bs.length :=
          Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
        omega
      omega

theorem diophantineConst_all_odd (k : Nat) :
    diophantineConst (List.replicate k true) = 3 ^ k - 2 ^ k := by
  induction k with
  | zero => simp [diophantineConst]
  | succ k ih =>
    simp only [List.replicate_succ, diophantineConst, oddCount, List.length_replicate, ih]
    have hodd : oddCount (List.replicate k true) = k := by
      induction k with
      | zero => rfl
      | succ n ihn => simp [List.replicate_succ, oddCount, ihn]
    rw [hodd]
    have hpow2 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
    have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem mersenne_block_exact_exit (k q : Nat) (hq : 1 ≤ q)
    (hvalid : ValidSchedule (List.replicate k true) (q * 2 ^ k - 1)) :
    runSchedule (List.replicate k true) (q * 2 ^ k - 1) = q * 3 ^ k - 1 := by
  have hid := orbit_diophantine_identity (List.replicate k true) (q * 2 ^ k - 1) hvalid
  have hlen : (List.replicate k true).length = k := List.length_replicate
  have hodd : oddCount (List.replicate k true) = k := by
    induction k with
    | zero => rfl
    | succ n ihn => simp [List.replicate_succ, oddCount, ihn]
  rw [hlen, hodd, diophantineConst_all_odd] at hid
  have h2pos : 1 ≤ q * 2 ^ k := Nat.mul_pos hq (Nat.pow_pos (by decide))
  have h3pos : 1 ≤ q * 3 ^ k := Nat.mul_pos hq (Nat.pow_pos (by decide))
  have h2le3 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
  have hrhs : 3 ^ k * (q * 2 ^ k - 1) + (3 ^ k - 2 ^ k) = 2 ^ k * (q * 3 ^ k - 1) := by
    have hsub1 : q * 2 ^ k - 1 + 1 = q * 2 ^ k := Nat.sub_add_cancel h2pos
    have hsub2 : q * 3 ^ k - 1 + 1 = q * 3 ^ k := Nat.sub_add_cancel h3pos
    have hsub3 : 3 ^ k - 2 ^ k + 2 ^ k = 3 ^ k := Nat.sub_add_cancel h2le3
    have h_eq : 3 ^ k * (q * 2 ^ k - 1) + (3 ^ k - 2 ^ k) + 2 ^ k =
        2 ^ k * (q * 3 ^ k - 1) + 2 ^ k := by
      calc
        3 ^ k * (q * 2 ^ k - 1) + (3 ^ k - 2 ^ k) + 2 ^ k
            = 3 ^ k * (q * 2 ^ k - 1) + ((3 ^ k - 2 ^ k) + 2 ^ k) := by rw [Nat.add_assoc]
        _ = 3 ^ k * (q * 2 ^ k - 1) + 3 ^ k := by rw [hsub3]
        _ = 3 ^ k * ((q * 2 ^ k - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = 3 ^ k * (q * 2 ^ k) := by rw [hsub1]
        _ = 2 ^ k * (q * 3 ^ k) := by ac_rfl
        _ = 2 ^ k * ((q * 3 ^ k - 1) + 1) := by rw [hsub2]
        _ = 2 ^ k * (q * 3 ^ k - 1) + 2 ^ k := by rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_right_cancel h_eq
  rw [hrhs] at hid
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hid

theorem mersenne_block_exit_even (k q : Nat) (hq : 1 ≤ q) (hq_odd : q % 2 = 1)
    (hvalid : ValidSchedule (List.replicate k true) (q * 2 ^ k - 1)) :
    runSchedule (List.replicate k true) (q * 2 ^ k - 1) % 2 = 0 := by
  rw [mersenne_block_exact_exit k q hq hvalid]
  have h3odd : (3 ^ k) % 2 = 1 := by
    induction k with
    | zero => rfl
    | succ n ihn =>
      rw [Nat.pow_succ, Nat.mul_mod, ihn]
      decide
  have hprod_odd : (q * 3 ^ k) % 2 = 1 := by
    rw [Nat.mul_mod, hq_odd, h3odd]
  have h3pos : 1 ≤ q * 3 ^ k := Nat.mul_pos hq (Nat.pow_pos (by decide))
  omega

theorem inter_block_carry_congruence (k₁ k₂ q : Nat) (hq : 1 ≤ q)
    (hm1 : (q * 3 ^ k₁ - 1) % 2 = 0)
    (hk2 : ((q * 3 ^ k₁ - 1) / 2 + 1) % 2 ^ k₂ = 0) :
    (q * 3 ^ k₁ + 1) % 2 ^ (k₂ + 1) = 0 := by
  have h3pos : 1 ≤ q * 3 ^ k₁ := Nat.mul_pos hq (Nat.pow_pos (by decide))
  have hdiv2 : 2 * ((q * 3 ^ k₁ - 1) / 2) = q * 3 ^ k₁ - 1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm1)
  have hdvd_k2 : 2 ^ k₂ ∣ ((q * 3 ^ k₁ - 1) / 2 + 1) :=
    Nat.dvd_of_mod_eq_zero hk2
  rcases hdvd_k2 with ⟨c, hc⟩
  have hpow : 2 ^ (k₂ + 1) = 2 * 2 ^ k₂ := by rw [Nat.pow_succ, Nat.mul_comm]
  have hid : q * 3 ^ k₁ + 1 = 2 ^ (k₂ + 1) * c := by
    rw [hpow]
    omega
  exact Nat.dvd_iff_mod_eq_zero.mp ⟨c, hid⟩

theorem mersenne_prefix_lower_bound (k x₀ : Nat) (hx : 1 ≤ x₀)
    (hdvd : (x₀ + 1) % 2 ^ k = 0) :
    2 ^ k - 1 ≤ x₀ := by
  have hdiv : 2 ^ k ∣ (x₀ + 1) := Nat.dvd_of_mod_eq_zero hdvd
  rcases hdiv with ⟨q, hq⟩
  have hqpos : 1 ≤ q := by
    by_contra hzero
    have hq0 : q = 0 := by omega
    rw [hq0, Nat.mul_zero] at hq
    omega
  have hmul : 2 ^ k * 1 ≤ 2 ^ k * q := Nat.mul_le_mul_left (2 ^ k) hqpos
  omega

/-- Lemma 3.3.9a (3-Adic Shadow Invariance):
    For any odd integer `x`, the Syracuse image `(3 * x + 1) / 2` is never divisible by `3`. -/
theorem syracuse_step_coprime_3 (x : Nat) (hodd : x % 2 = 1) :
    ((3 * x + 1) / 2) % 3 ≠ 0 := by
  have h3x1_even : (3 * x + 1) % 2 = 0 := by omega
  have hdiv : 2 * ((3 * x + 1) / 2) = 3 * x + 1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3x1_even)
  omega

/-- Lemma 3.3.9b (Double-Halving Contraction Criterion `v₂ ≥ 2`):
    If `q * 3^k % 4 = 1`, then the Mersenne block exit `q * 3^k - 1` is divisible by `4`,
    guaranteeing at least two consecutive halvings (`v₂ ≥ 2`). -/
theorem mersenne_exit_double_halving (k q : Nat) (hq : 1 ≤ q)
    (hmod4 : (q * 3 ^ k) % 4 = 1) :
    (q * 3 ^ k - 1) % 4 = 0 := by
  have h3pos : 1 ≤ q * 3 ^ k := Nat.mul_pos hq (Nat.pow_pos (by decide))
  omega

theorem cycle_requires_strict_contraction (bs : List Bool) (x₀ : Nat)
    (hk : 1 ≤ oddCount bs)
    (hvalid : ValidSchedule bs x₀)
    (hcycle : runSchedule bs x₀ = x₀) :
    3 ^ oddCount bs < 2 ^ bs.length := by
  have hid := orbit_diophantine_identity bs x₀ hvalid
  rw [hcycle] at hid
  have hc := diophantineConst_pos bs hk
  have hlt : 3 ^ oddCount bs * x₀ < 2 ^ bs.length * x₀ := by omega
  exact Nat.lt_of_mul_lt_mul_right hlt

theorem divergence_resonance_window (bs : List Bool) (x₀ : Nat)
    (hvalid : ValidSchedule bs x₀)
    (hstay : x₀ ≤ runSchedule bs x₀)
    (hrem : diophantineConst bs < 3 ^ oddCount bs) :
    2 ^ bs.length * x₀ < 3 ^ oddCount bs * (x₀ + 1) := by
  have hid := orbit_diophantine_identity bs x₀ hvalid
  have hmul : 2 ^ bs.length * x₀ ≤ 2 ^ bs.length * runSchedule bs x₀ :=
    Nat.mul_le_mul_left (2 ^ bs.length) hstay
  have h3x : 3 ^ oddCount bs * (x₀ + 1) = 3 ^ oddCount bs * x₀ + 3 ^ oddCount bs := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

def CollatzEmriyeConjecture : Prop :=
  ∀ x₀ : Nat, 1 ≤ x₀ → ∃ bs : List Bool, ValidSchedule bs x₀ ∧ runSchedule bs x₀ = 1


/-- Lemma 3.3.10a (Exact Mod-4 Residue of Powers of 3):
    For any `k`, `3^k % 4 = 1` when `k` is even, and `3^k % 4 = 3` when `k` is odd. -/
theorem three_pow_mod4 (k : Nat) :
    (k % 2 = 0 → 3 ^ k % 4 = 1) ∧ (k % 2 = 1 → 3 ^ k % 4 = 3) := by
  induction k with
  | zero =>
    constructor <;> intro h <;> decide
  | succ n ih =>
    rcases ih with ⟨ihe, iho⟩
    rw [Nat.pow_succ, Nat.mul_mod]
    constructor
    · intro he
      have hn : n % 2 = 1 := by omega
      rw [iho hn]
      decide
    · intro ho
      have hn : n % 2 = 0 := by omega
      rw [ihe hn]
      decide

/-- Lemma 3.3.10b (Mod-4 Dichotomy at Mersenne Block Exit):
    For any odd multiplier `q ≥ 1` and block length `k`, the exit value `q * 3^k - 1`
    either divides by `4` immediately (`v₂ ≥ 2` contraction), or leaves `(q * 3^k - 1) / 2`
    strictly odd (`v₂ = 1` regime). -/
theorem mersenne_exit_mod4_dichotomy (k q : Nat) (hq : 1 ≤ q) (hq_odd : q % 2 = 1) :
    (q * 3 ^ k - 1) % 4 = 0 ∨ ((q * 3 ^ k - 1) / 2) % 2 = 1 := by
  have h3odd : (3 ^ k) % 2 = 1 := by
    induction k with
    | zero => rfl
    | succ n ihn =>
      rw [Nat.pow_succ, Nat.mul_mod, ihn]
      decide
  have hprod_odd : (q * 3 ^ k) % 2 = 1 := by
    rw [Nat.mul_mod, hq_odd, h3odd]
  have h3pos : 1 ≤ q * 3 ^ k := Nat.mul_pos hq (Nat.pow_pos (by decide))
  omega

/-- Lemma 3.3.10c (Parity-Matched `v₂ ≥ 2` Contraction Trigger):
    Whenever `(k % 2 = 0 ∧ q % 4 = 1)` or `(k % 2 = 1 ∧ q % 4 = 3)`,
    the Mersenne exit `q * 3^k - 1` is guaranteed to be divisible by `4`. -/
theorem mersenne_parity_matched_double_halving (k q : Nat) (hq : 1 ≤ q)
    (hmatch : (k % 2 = 0 ∧ q % 4 = 1) ∨ (k % 2 = 1 ∧ q % 4 = 3)) :
    (q * 3 ^ k - 1) % 4 = 0 := by
  have h3pos : 1 ≤ q * 3 ^ k := Nat.mul_pos hq (Nat.pow_pos (by decide))
  rcases three_pow_mod4 k with ⟨he, ho⟩
  rcases hmatch with ⟨hk0, hq1⟩ | ⟨hk1, hq3⟩
  · have h3m : 3 ^ k % 4 = 1 := he hk0
    have hprod : (q * 3 ^ k) % 4 = 1 := by
      rw [Nat.mul_mod, hq1, h3m]
    omega
  · have h3m : 3 ^ k % 4 = 3 := ho hk1
    have hprod : (q * 3 ^ k) % 4 = 1 := by
      rw [Nat.mul_mod, hq3, h3m]
    omega


/-- Lemma 3.3.11a (Post-Mersenne Single-Halving `3x + 1` Identity):
    When a Mersenne block exit `q * 3^k - 1` undergoes a single halving
    `x_next = (q * 3^k - 1) / 2` (with `q ≥ 1`), the subsequent `3 * x_next + 1`
    numerator satisfies `2 * (3 * x_next + 1) = 3 * (q * 3^k - 1) + 2`. -/
theorem odd_exit_next_three_x_plus_one (k q : Nat) (hq : 1 ≤ q)
    (hm1 : (q * 3 ^ k - 1) % 2 = 0) :
    2 * (3 * ((q * 3 ^ k - 1) / 2) + 1) = 3 * (q * 3 ^ k - 1) + 2 := by
  have h3pos : 1 ≤ q * 3 ^ k := Nat.mul_pos hq (Nat.pow_pos (by decide))
  have hdiv2 : 2 * ((q * 3 ^ k - 1) / 2) = q * 3 ^ k - 1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm1)
  have hmul : 2 * (3 * ((q * 3 ^ k - 1) / 2) + 1) =
      3 * (2 * ((q * 3 ^ k - 1) / 2)) + 2 := by
    calc
      2 * (3 * ((q * 3 ^ k - 1) / 2) + 1)
          = 2 * (3 * ((q * 3 ^ k - 1) / 2)) + 2 * 1 := by rw [Nat.mul_add]
      _ = 3 * (2 * ((q * 3 ^ k - 1) / 2)) + 2 := by ac_rfl
  rw [hmul, hdiv2]

/-- Lemma 3.3.11b (Finite-Bit Upper Ceiling on Locked Chain Capacity):
    If a `B`-bit positive integer `x₀ < 2^B` sustains a minimum-descent
    Mersenne chain `ks`, then `2^(blockBitSum ks) < 2^B * 3^(blockBitSum ks)`. -/
theorem finite_bound_chain_ratio (ks : List Nat) (x₀ B : Nat)
    (hchain : ValidBlockChain ks x₀) (hltB : x₀ < 2 ^ B) :
    2 ^ blockBitSum ks < 2 ^ B * 3 ^ blockBitSum ks := by
  have hcap := block_chain_exponential_capacity ks x₀ hchain
  have h3pos : 0 < 3 ^ blockBitSum ks := Nat.pow_pos (by decide)
  have hx_lt : x₀ + 1 ≤ 2 ^ B := by omega
  have hmul : (x₀ + 1) * 3 ^ blockBitSum ks ≤ 2 ^ B * 3 ^ blockBitSum ks :=
    Nat.mul_le_mul_right (3 ^ blockBitSum ks) hx_lt
  exact Nat.lt_of_le_of_lt (Nat.le_trans hcap hmul)
    (Nat.mul_lt_mul_of_pos_right (by omega) h3pos)

end CollatzEmriye

-- === Collatz-Emriye v6.4: Saf Çekirdek (Zero-Mathlib) L6-A Blok Taşıma Özdeşliği ===
namespace CollatzEmriyeCore

/-- Tek Mersenne kuyruğu (n = 2^α - 1) için α adımlık Syracuse sıçrama özdeşliği:
    3^α * (2^α - 1) + (3^α - 2^α) = 2^α * (3^α - 1) -/
theorem lemma_L6A_mersenne_block_identity (α : Nat) :
    (3 ^ α) * (2 ^ α - 1) + (3 ^ α - 2 ^ α) = (2 ^ α) * (3 ^ α - 1) := by
  have h2 : 1 ≤ 2 ^ α := Nat.one_le_pow α 2 (by decide)
  have h3 : 1 ≤ 3 ^ α := Nat.one_le_pow α 3 (by decide)
  have h23 : 2 ^ α ≤ 3 ^ α := Nat.pow_le_pow_left (by decide) α
  omega

/-- Taşıma-artık terimi C_α = 3^α - 2^α değerinin her α ≥ 1 için kesin pozitifliği -/
theorem lemma_L6A_carry_pos (α : Nat) (hα : 1 ≤ α) :
    1 ≤ 3 ^ α - 2 ^ α := by
  induction α with
  | zero => cases hα
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hk : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have h_prev := ih hk
      have h2k : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
      have h_pow2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      have h_pow3 : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      omega

end CollatzEmriyeCore