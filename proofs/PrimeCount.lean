namespace PrimeCountProof

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def noDivFrom (n d fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 1) fuel

def isPrimeB (n : Nat) : Bool :=
  if n < 2 then false else noDivFrom n 2 n

private theorem noDivFrom_iff (n d fuel : Nat)
    (hcov : ∀ k : Nat, d ≤ k → k * k ≤ n → k < d + fuel) :
    noDivFrom n d fuel = true ↔ ∀ k : Nat, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    constructor
    · intro _ k hdk hkk
      have := hcov k hdk hkk
      omega
    · intro _; rfl
  | succ f ih =>
    unfold noDivFrom
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte, true_iff]
      intro k hdk hkk
      have hle : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte]
      by_cases hmod : n % d = 0
      · simp only [hmod, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro h
        exact h d (Nat.le_refl d) (by omega) (Nat.dvd_of_mod_eq_zero hmod)
      · have hbeq : (n % d == 0) = false := by
          simp [hmod]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hcov' : ∀ k : Nat, d + 1 ≤ k → k * k ≤ n → k < d + 1 + f := by
          intro k hdk hkk
          have := hcov k (by omega) hkk
          omega
        rw [ih (d + 1) hcov']
        constructor
        · intro h k hdk hkk hdvd
          by_cases heq : k = d
          · subst heq
            exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
          · exact h k (by omega) hkk hdvd
        · intro h k hdk hkk hdvd
          exact h k (by omega) hkk hdvd

theorem isPrimeB_iff_IsPrime (n : Nat) : isPrimeB n = true ↔ IsPrime n := by
  unfold isPrimeB IsPrime
  by_cases hlt : n < 2
  · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff]
    omega
  · simp only [hlt, ↓reduceIte]
    have hcov : ∀ k : Nat, 2 ≤ k → k * k ≤ n → k < 2 + n := by
      intro k hk hkk
      have hle : k ≤ k * k := Nat.le_mul_of_pos_right k (by omega)
      omega
    rw [noDivFrom_iff n 2 n hcov]
    constructor
    · intro h
      refine ⟨by omega, ?_⟩
      intro d hdvd
      by_cases h1 : d = 0
      · subst h1
        rcases hdvd with ⟨q, hq⟩
        simp at hq
        omega
      · by_cases h2 : d = 1
        · exact Or.inl h2
        · by_cases h3 : d = n
          · exact Or.inr h3
          · exfalso
            rcases hdvd with ⟨q, hq⟩
            have hq2 : q ≥ 2 := by
              cases q with
              | zero => simp at hq; omega
              | succ m =>
                cases m with
                | zero => simp at hq; omega
                | succ j => omega
            by_cases hdq : d ≤ q
            · have hsq : d * d ≤ n := by
                calc d * d ≤ d * q := Nat.mul_le_mul_left d hdq
                  _ = n := hq.symm
              exact h d (by omega) hsq ⟨q, hq⟩
            · have hsq : q * q ≤ n := by
                calc q * q ≤ d * q := Nat.mul_le_mul_right q (by omega)
                  _ = n := hq.symm
              exact h q hq2 hsq ⟨d, by rw [Nat.mul_comm]; exact hq⟩
    · intro ⟨_, hdiv⟩ k hk _ hdvd
      rcases hdiv k hdvd with h1 | h2
      · omega
      · subst h2
        have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
        omega

private theorem prime_dvd_mul {q a b : Nat} (hq : IsPrime q) (h : q ∣ a * b) :
    q ∣ a ∨ q ∣ b := by
  by_cases ha : q ∣ a
  · exact Or.inl ha
  · right
    have hgcd_dvd_q : Nat.gcd q a ∣ q := Nat.gcd_dvd_left q a
    have hgcd_eq : Nat.gcd q a = 1 := by
      rcases hq.2 _ hgcd_dvd_q with h1 | hqeq
      · exact h1
      · exfalso
        have : q ∣ a := hqeq ▸ Nat.gcd_dvd_right q a
        exact ha this
    have hmul_gcd : Nat.gcd (q * b) (a * b) = b := by
      rw [Nat.gcd_mul_right, hgcd_eq, Nat.one_mul]
    rw [← hmul_gcd]
    exact Nat.dvd_gcd (Nat.dvd_mul_right q b) h

private theorem prime_dvd_prime_eq {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) :
    p = q := by
  rcases hq.2 p h with h1 | h2
  · have := hp.1; omega
  · exact h2

private theorem prime_coprime_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    ¬ (p ∣ q) := by
  intro h
  exact hne (prime_dvd_prime_eq hp hq h)

private theorem isPrime_2 : IsPrime 2 := (isPrimeB_iff_IsPrime 2).mp (by decide)
private theorem isPrime_3 : IsPrime 3 := (isPrimeB_iff_IsPrime 3).mp (by decide)
private theorem isPrime_5 : IsPrime 5 := (isPrimeB_iff_IsPrime 5).mp (by decide)
private theorem isPrime_7 : IsPrime 7 := (isPrimeB_iff_IsPrime 7).mp (by decide)
private theorem isPrime_11 : IsPrime 11 := (isPrimeB_iff_IsPrime 11).mp (by decide)

def countFilter (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countFilter P n + if P (n + 1) then 1 else 0

private theorem countFilter_add (P Q : Nat → Bool) (n : Nat)
    (hdisj : ∀ m, 1 ≤ m → m ≤ n → ¬ (P m = true ∧ Q m = true)) :
    countFilter (fun m => P m || Q m) n = countFilter P n + countFilter Q n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [countFilter]
    rw [ih (fun m h1 h2 => hdisj m h1 (by omega))]
    have hd := hdisj (k + 1) (by omega) (Nat.le_refl _)
    by_cases hP : P (k + 1) = true <;> by_cases hQ : Q (k + 1) = true
    · exact False.elim (hd ⟨hP, hQ⟩)
    · simp only [hP, hQ, Bool.or_false, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
      omega
    · simp only [hP, hQ, Bool.false_or, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
      omega
    · simp only [hP, hQ, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem countFilter_congr (P Q : Nat → Bool) (n : Nat)
    (heq : ∀ m, 1 ≤ m → m ≤ n → P m = Q m) :
    countFilter P n = countFilter Q n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [countFilter]
    rw [ih (fun m h1 h2 => heq m h1 (by omega)), heq (k + 1) (by omega) (Nat.le_refl _)]

private theorem countFilter_eq_zero (P : Nat → Bool) (n : Nat)
    (hf : ∀ m, 1 ≤ m → m ≤ n → P m = false) :
    countFilter P n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [countFilter]
    rw [ih (fun m h1 h2 => hf m h1 (by omega)), hf (k + 1) (by omega) (Nat.le_refl _)]
    simp

private theorem countFilter_all_true (P : Nat → Bool) (n : Nat)
    (ht : ∀ m, 1 ≤ m → m ≤ n → P m = true) :
    countFilter P n = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [countFilter]
    rw [ih (fun m h1 h2 => ht m h1 (by omega)), ht (k + 1) (by omega) (Nat.le_refl _)]
    simp

private theorem countFilter_le (P : Nat → Bool) (n : Nat) :
    countFilter P n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [countFilter]
    cases P (k + 1) <;> simp <;> omega

private theorem countFilter_pos_of_mem (P : Nat → Bool) (n m : Nat)
    (h1 : 1 ≤ m) (h2 : m ≤ n) (hm : P m = true) :
    1 ≤ countFilter P n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [countFilter]
    by_cases heq : m = k + 1
    · subst heq
      rw [hm]
      simp
    · have := ih (by omega)
      omega

private theorem countFilter_mono (P : Nat → Bool) {m n : Nat} (h : m ≤ n) :
    countFilter P m ≤ countFilter P n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [countFilter]
    omega

private theorem countFilter_eq_one_of_unique (P : Nat → Bool) (n target : Nat)
    (h1 : 1 ≤ target) (h2 : target ≤ n)
    (hiff : ∀ m, 1 ≤ m → m ≤ n → (P m = true ↔ m = target)) :
    countFilter P n = 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [countFilter]
    by_cases heq : target = k + 1
    · subst heq
      have hrest : countFilter P k = 0 :=
        countFilter_eq_zero P k (fun m hm1 hm2 => by
          cases hP : P m
          · rfl
          · have := (hiff m hm1 (by omega)).mp hP; omega)
      have htop : P (k + 1) = true := (hiff (k + 1) (by omega) (Nat.le_refl _)).mpr rfl
      rw [hrest, htop]; rfl
    · have hrest : countFilter P k = 1 :=
        ih (by omega) (fun m hm1 hm2 => hiff m hm1 (by omega))
      have htop : P (k + 1) = false := by
        cases hP : P (k + 1)
        · rfl
        · have := (hiff (k + 1) (by omega) (Nat.le_refl _)).mp hP; omega
      rw [hrest, htop]; simp

private theorem countFilter_split (P Q : Nat → Bool) (n : Nat) :
    countFilter P n =
      countFilter (fun m => P m && Q m) n + countFilter (fun m => P m && !Q m) n := by
  rw [← countFilter_add (fun m => P m && Q m) (fun m => P m && !Q m) n]
  · apply countFilter_congr
    intro m _ _
    cases P m <;> cases Q m <;> rfl
  · intro m _ _ ⟨h1, h2⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
    rw [h1.2] at h2
    cases h2.2

def primeCount (n : Nat) : Nat :=
  countFilter isPrimeB n

structure SortedPrimes (p : Nat → Nat) : Prop where
  prime : ∀ i : Nat, IsPrime (p i)
  strictMono : ∀ i : Nat, p i < p (i + 1)
  surj : ∀ q : Nat, IsPrime q → ∃ i : Nat, p i = q

private theorem SortedPrimes.lt_of_lt {p : Nat → Nat} (hp : SortedPrimes p) {i j : Nat}
    (h : i < j) : p i < p j := by
  induction h with
  | refl => exact hp.strictMono i
  | step _ ih => exact Nat.lt_trans ih (hp.strictMono _)

private theorem SortedPrimes.le_of_le {p : Nat → Nat} (hp : SortedPrimes p) {i j : Nat}
    (h : i ≤ j) : p i ≤ p j := by
  by_cases heq : i = j
  · subst heq; exact Nat.le_refl _
  · exact Nat.le_of_lt (hp.lt_of_lt (by omega))

private theorem SortedPrimes.lt_iff {p : Nat → Nat} (hp : SortedPrimes p) {i j : Nat} :
    p i < p j ↔ i < j := by
  constructor
  · intro h
    by_cases hlt : i < j
    · exact hlt
    · have := hp.le_of_le (show j ≤ i by omega)
      omega
  · exact hp.lt_of_lt

private theorem SortedPrimes.inj {p : Nat → Nat} (hp : SortedPrimes p) {i j : Nat}
    (h : p i = p j) : i = j := by
  by_cases h1 : i < j
  · have := hp.lt_of_lt h1; omega
  · by_cases h2 : j < i
    · have := hp.lt_of_lt h2; omega
    · omega

private theorem SortedPrimes.ge_add {p : Nat → Nat} (hp : SortedPrimes p) (i : Nat) :
    p i ≥ i + 2 := by
  induction i with
  | zero => exact (hp.prime 0).1
  | succ k ih =>
    have := hp.strictMono k
    omega

private theorem SortedPrimes.p0_eq_2 {p : Nat → Nat} (hp : SortedPrimes p) : p 0 = 2 := by
  rcases hp.surj 2 isPrime_2 with ⟨i, hi⟩
  have hge := hp.ge_add i
  have hi0 : i = 0 := by omega
  subst hi0; exact hi

private theorem SortedPrimes.p1_eq_3 {p : Nat → Nat} (hp : SortedPrimes p) : p 1 = 3 := by
  rcases hp.surj 3 isPrime_3 with ⟨i, hi⟩
  have h0 := hp.p0_eq_2
  have hge := hp.ge_add i
  have hi1 : i = 1 := by
    by_cases hz : i = 0
    · subst hz; omega
    · omega
  subst hi1; exact hi

private theorem SortedPrimes.p2_eq_5 {p : Nat → Nat} (hp : SortedPrimes p) : p 2 = 5 := by
  rcases hp.surj 5 isPrime_5 with ⟨i, hi⟩
  have h1 := hp.p1_eq_3
  have hs1 : p 1 < p 2 := hp.strictMono 1
  have hne4 : p 2 ≠ 4 := by
    intro heq
    have := (hp.prime 2).2 2 (by rw [heq]; decide)
    omega
  by_cases h2 : i = 2
  · subst h2; exact hi
  · by_cases hlt : i < 2
    · have := hp.le_of_le (show i ≤ 1 by omega); omega
    · have := hp.lt_of_lt (show 2 < i by omega); omega

private theorem SortedPrimes.p3_eq_7 {p : Nat → Nat} (hp : SortedPrimes p) : p 3 = 7 := by
  rcases hp.surj 7 isPrime_7 with ⟨i, hi⟩
  have h2 := hp.p2_eq_5
  have hs2 : p 2 < p 3 := hp.strictMono 2
  have hne6 : p 3 ≠ 6 := by
    intro heq
    have := (hp.prime 3).2 2 (by rw [heq]; decide)
    omega
  by_cases h3 : i = 3
  · subst h3; exact hi
  · by_cases hlt : i < 3
    · have := hp.le_of_le (show i ≤ 2 by omega); omega
    · have := hp.lt_of_lt (show 3 < i by omega); omega

private theorem SortedPrimes.p4_eq_11 {p : Nat → Nat} (hp : SortedPrimes p) : p 4 = 11 := by
  rcases hp.surj 11 isPrime_11 with ⟨i, hi⟩
  have h3 := hp.p3_eq_7
  have hs3 : p 3 < p 4 := hp.strictMono 3
  have hne8 : p 4 ≠ 8 := by
    intro heq; have := (hp.prime 4).2 2 (by rw [heq]; decide); omega
  have hne9 : p 4 ≠ 9 := by
    intro heq; have := (hp.prime 4).2 3 (by rw [heq]; decide); omega
  have hne10 : p 4 ≠ 10 := by
    intro heq; have := (hp.prime 4).2 2 (by rw [heq]; decide); omega
  by_cases h4 : i = 4
  · subst h4; exact hi
  · by_cases hlt : i < 4
    · have := hp.le_of_le (show i ≤ 3 by omega); omega
    · have := hp.lt_of_lt (show 4 < i by omega); omega

private theorem SortedPrimes.primeCount_p {p : Nat → Nat} (hp : SortedPrimes p) (a : Nat) :
    primeCount (p a) = a + 1 := by
  induction a with
  | zero =>
    rw [hp.p0_eq_2]
    decide
  | succ k ih =>
    have hprev : primeCount (p k) = k + 1 := ih
    have hstep : ∀ n : Nat, p k ≤ n → n < p (k + 1) → primeCount n = k + 1 := by
      intro n hlo hhi
      induction n with
      | zero => have := (hp.prime k).1; omega
      | succ m ihm =>
        by_cases heq : m + 1 = p k
        · rw [heq]; exact hprev
        · have hnot : isPrimeB (m + 1) = false := by
            cases hB : isPrimeB (m + 1)
            · rfl
            · exfalso
              have hpr := (isPrimeB_iff_IsPrime (m + 1)).mp hB
              rcases hp.surj (m + 1) hpr with ⟨j, hj⟩
              have hj1 : k < j := (hp.lt_iff).mp (by omega)
              have hj2 : j < k + 1 := (hp.lt_iff).mp (by omega)
              omega
          unfold primeCount countFilter
          rw [hnot]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ihm (by omega) (by omega)
    have hpred : primeCount (p (k + 1) - 1) = k + 1 :=
      hstep (p (k + 1) - 1) (by have := hp.strictMono k; omega) (by have := (hp.prime (k + 1)).1; omega)
    have hpos : p (k + 1) = (p (k + 1) - 1) + 1 := by have := (hp.prime (k + 1)).1; omega
    unfold primeCount
    rw [hpos, countFilter, ← hpos]
    have hpr : isPrimeB (p (k + 1)) = true := (isPrimeB_iff_IsPrime _).mpr (hp.prime (k + 1))
    rw [hpr]
    change primeCount (p (k + 1) - 1) + 1 = k + 2
    rw [hpred]

private theorem SortedPrimes.primeCount_ge_iff {p : Nat → Nat} (hp : SortedPrimes p) (x i : Nat) :
    primeCount x > i ↔ p i ≤ x := by
  constructor
  · intro h
    by_cases hle : p i ≤ x
    · exact hle
    · exfalso
      have hx : x ≤ p i - 1 := by omega
      have hsub : primeCount x ≤ primeCount (p i) := countFilter_mono isPrimeB (by omega)
      have hp_eq : primeCount (p i) = i + 1 := hp.primeCount_p i
      have hlt_eq : primeCount (p i - 1) = i := by
        have hpos : p i = (p i - 1) + 1 := by have := (hp.prime i).1; omega
        have h1 : primeCount (p i) = primeCount (p i - 1) + if isPrimeB (p i) then 1 else 0 := by
          unfold primeCount
          rw [hpos, countFilter, ← hpos]
        have h2 : isPrimeB (p i) = true := (isPrimeB_iff_IsPrime _).mpr (hp.prime i)
        rw [h2] at h1
        simp at h1
        omega
      have := countFilter_mono isPrimeB hx
      change primeCount x ≤ primeCount (p i - 1) at this
      omega
  · intro h
    have h1 : primeCount (p i) ≤ primeCount x := countFilter_mono isPrimeB h
    rw [hp.primeCount_p i] at h1
    omega

def coprimeFirst (p : Nat → Nat) : Nat → Nat → Bool
  | 0, _ => true
  | a + 1, m => (m % p a != 0) && coprimeFirst p a m

private theorem coprimeFirst_iff (p : Nat → Nat) (a m : Nat) :
    coprimeFirst p a m = true ↔ ∀ i : Nat, i < a → ¬ (p i ∣ m) := by
  induction a with
  | zero =>
    simp [coprimeFirst]
  | succ k ih =>
    simp only [coprimeFirst, Bool.and_eq_true, bne_iff_ne, ne_eq]
    rw [ih]
    constructor
    · intro ⟨h1, h2⟩ i hi
      by_cases heq : i = k
      · subst heq
        intro hdvd
        exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact h2 i (by omega)
    · intro h
      refine ⟨?_, fun i hi => h i (by omega)⟩
      intro hm
      exact h k (by omega) (Nat.dvd_of_mod_eq_zero hm)

private theorem coprimeFirst_one (p : Nat → Nat) (hp : SortedPrimes p) (a : Nat) :
    coprimeFirst p a 1 = true := by
  rw [coprimeFirst_iff]
  intro i _ hdvd
  have h1 : p i = 1 := Nat.eq_one_of_dvd_one hdvd
  have := (hp.prime i).1
  omega

private theorem coprimeFirst_mul_pa (p : Nat → Nat) (hp : SortedPrimes p) (a k : Nat) :
    coprimeFirst p a (k * p a) = coprimeFirst p a k := by
  apply Bool.eq_iff_iff.mpr
  rw [coprimeFirst_iff, coprimeFirst_iff]
  constructor
  · intro h i hi hdvd
    exact h i hi (Nat.dvd_mul_right_of_dvd hdvd (p a))
  · intro h i hi hdvd
    rcases prime_dvd_mul (hp.prime i) hdvd with h1 | h2
    · exact h i hi h1
    · have hne : p i ≠ p a := Nat.ne_of_lt (hp.lt_of_lt hi)
      exact prime_coprime_ne (hp.prime i) (hp.prime a) hne h2

private theorem coprimeFirst_prime_iff (p : Nat → Nat) (hp : SortedPrimes p) (a q : Nat)
    (hq : IsPrime q) :
    coprimeFirst p a q = true ↔ p a ≤ q := by
  rw [coprimeFirst_iff]
  constructor
  · intro h
    rcases hp.surj q hq with ⟨j, hj⟩
    subst hj
    by_cases hja : a ≤ j
    · exact hp.le_of_le hja
    · exfalso
      exact h j (by omega) (Nat.dvd_refl _)
  · intro hle i hi hdvd
    have heq := prime_dvd_prime_eq (hp.prime i) hq hdvd
    have hlt := hp.lt_of_lt hi
    omega

def phi (p : Nat → Nat) (x a : Nat) : Nat :=
  countFilter (fun m => coprimeFirst p a m) x

theorem phi_zero (p : Nat → Nat) (a : Nat) : phi p 0 a = 0 := rfl

private theorem phi_zero_idx (p : Nat → Nat) (x : Nat) : phi p x 0 = x := by
  apply countFilter_all_true
  intro m _ _
  rfl

private theorem phi_pos (p : Nat → Nat) (hp : SortedPrimes p) (x a : Nat) (hx : x ≥ 1) :
    1 ≤ phi p x a :=
  countFilter_pos_of_mem _ x 1 (Nat.le_refl 1) hx (coprimeFirst_one p hp a)

theorem count_multiples_coprime (p : Nat → Nat) (hp : SortedPrimes p) (x a : Nat) :
    countFilter (fun m => coprimeFirst p a m && (m % p a == 0)) x = phi p (x / p a) a := by
  have hpa_pos : p a > 0 := by have := (hp.prime a).1; omega
  induction x with
  | zero =>
    simp [phi, countFilter]
  | succ k ih =>
    simp only [countFilter, ih]
    by_cases hdvd : (k + 1) % p a = 0
    · have hbeq : ((k + 1) % p a == 0) = true := by simp [hdvd]
      simp only [hbeq, Bool.and_true]
      have hdiv_eq : (k + 1) / p a = k / p a + 1 := by
        have h1 : p a * ((k + 1) / p a) = k + 1 := by
          have := Nat.div_add_mod (k + 1) (p a); omega
        have h2 : p a * (k / p a) + k % p a = k := Nat.div_add_mod k (p a)
        have h3 : k % p a < p a := Nat.mod_lt k hpa_pos
        have hlt1 : k / p a < (k + 1) / p a := by
          by_cases hc : k / p a < (k + 1) / p a
          · exact hc
          · have hle : (k + 1) / p a ≤ k / p a := by omega
            have := Nat.mul_le_mul_left (p a) hle
            omega
        have hle2 : (k + 1) / p a ≤ k / p a + 1 := by
          have : p a * ((k + 1) / p a) ≤ p a * (k / p a + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          exact Nat.le_of_mul_le_mul_left this hpa_pos
        omega
      unfold phi
      rw [hdiv_eq, countFilter]
      have hmul : (k / p a + 1) * p a = k + 1 := by
        have := Nat.div_add_mod (k + 1) (p a)
        rw [hdvd, Nat.add_zero, Nat.mul_comm] at this
        rw [← hdiv_eq]
        exact this
      have hcop : coprimeFirst p a (k + 1) = coprimeFirst p a (k / p a + 1) := by
        rw [← hmul]
        exact coprimeFirst_mul_pa p hp a (k / p a + 1)
      rw [hcop]
    · have hbeq : ((k + 1) % p a == 0) = false := by simp [hdvd]
      simp only [hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hdiv_eq : (k + 1) / p a = k / p a := by
        have h1 : p a * ((k + 1) / p a) + (k + 1) % p a = k + 1 := Nat.div_add_mod (k + 1) (p a)
        have h2 : p a * (k / p a) + k % p a = k := Nat.div_add_mod k (p a)
        have hm1 : (k + 1) % p a < p a := Nat.mod_lt (k + 1) hpa_pos
        have hm2 : k % p a < p a := Nat.mod_lt k hpa_pos
        by_cases hlt : k / p a < (k + 1) / p a
        · exfalso
          have hge : k / p a + 1 ≤ (k + 1) / p a := hlt
          have := Nat.mul_le_mul_left (p a) hge
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
        · by_cases hgt : (k + 1) / p a < k / p a
          · exfalso
            have hge : (k + 1) / p a + 1 ≤ k / p a := hgt
            have := Nat.mul_le_mul_left (p a) hge
            rw [Nat.mul_add, Nat.mul_one] at this
            omega
          · omega
      rw [hdiv_eq]

theorem legendre_recurrence (p : Nat → Nat) (hp : SortedPrimes p) (x a : Nat) :
    phi p x (a + 1) + phi p (x / p a) a = phi p x a := by
  have hsp := countFilter_split (fun m => coprimeFirst p a m) (fun m => m % p a != 0) x
  have h1 : countFilter (fun m => coprimeFirst p a m && (m % p a != 0)) x = phi p x (a + 1) := by
    apply countFilter_congr
    intro m _ _
    simp [coprimeFirst, Bool.and_comm]
  have h2 : countFilter (fun m => coprimeFirst p a m && !(m % p a != 0)) x = phi p (x / p a) a := by
    rw [← count_multiples_coprime p hp x a]
    apply countFilter_congr
    intro m _ _
    simp [bne]
  rw [h1, h2] at hsp
  exact hsp.symm

def spfFrom (n d fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel + 1 =>
    if d * d > n then n
    else if n % d == 0 then d
    else spfFrom n (d + 1) fuel

def lpf (n : Nat) : Nat :=
  if n < 2 then n else spfFrom n 2 n

private theorem spfFrom_spec (n d fuel : Nat) (hn : n ≥ 2) (hd : d ≥ 2)
    (hmin : ∀ k : Nat, 2 ≤ k → k < d → ¬ (k ∣ n))
    (hcov : ∀ k : Nat, d ≤ k → k * k ≤ n → k < d + fuel) :
    IsPrime (spfFrom n d fuel) ∧ spfFrom n d fuel ∣ n ∧
    (∀ k : Nat, 2 ≤ k → k ∣ n → spfFrom n d fuel ≤ k) := by
  induction fuel generalizing d with
  | zero =>
    have hpr : IsPrime n := by
      refine ⟨hn, ?_⟩
      intro k hk
      by_cases h1 : k = 1
      · exact Or.inl h1
      · by_cases hkn : k = n
        · exact Or.inr hkn
        · exfalso
          rcases hk with ⟨q, hq⟩
          have hk2 : k ≥ 2 := by
            cases k with
            | zero => simp at hq; omega
            | succ m =>
              cases m with
              | zero => exact False.elim (h1 rfl)
              | succ j => omega
          have hq2 : q ≥ 2 := by
            cases q with
            | zero => simp at hq; omega
            | succ m =>
              cases m with
              | zero => simp at hq; omega
              | succ j => omega
          by_cases hkq : k ≤ q
          · have hsq : k * k ≤ n := by
              calc k * k ≤ k * q := Nat.mul_le_mul_left k hkq
                _ = n := hq.symm
            by_cases hkd : k < d
            · exact hmin k hk2 hkd ⟨q, hq⟩
            · have := hcov k (by omega) hsq; omega
          · have hsq : q * q ≤ n := by
              calc q * q ≤ k * q := Nat.mul_le_mul_right q (by omega)
                _ = n := hq.symm
            by_cases hqd : q < d
            · exact hmin q hq2 hqd ⟨k, by rw [Nat.mul_comm]; exact hq⟩
            · have := hcov q (by omega) hsq; omega
    refine ⟨hpr, Nat.dvd_refl n, ?_⟩
    intro k hk hdvd
    change n ≤ k
    by_cases hkn : k = n
    · omega
    · exfalso
      rcases hpr.2 k hdvd with h1 | h2 <;> omega
  | succ f ih =>
    unfold spfFrom
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte]
      have hpr : IsPrime n := by
        refine ⟨hn, ?_⟩
        intro k hk
        by_cases h1 : k = 1
        · exact Or.inl h1
        · by_cases hkn : k = n
          · exact Or.inr hkn
          · exfalso
            rcases hk with ⟨q, hq⟩
            have hk2 : k ≥ 2 := by
              cases k with
              | zero => simp at hq; omega
              | succ m =>
                cases m with
                | zero => exact False.elim (h1 rfl)
                | succ j => omega
            have hq2 : q ≥ 2 := by
              cases q with
              | zero => simp at hq; omega
              | succ m =>
                cases m with
                | zero => simp at hq; omega
                | succ j => omega
            by_cases hkq : k ≤ q
            · have hsq : k * k ≤ n := by
                calc k * k ≤ k * q := Nat.mul_le_mul_left k hkq
                  _ = n := hq.symm
              by_cases hkd : k < d
              · exact hmin k hk2 hkd ⟨q, hq⟩
              · have := Nat.mul_le_mul (show d ≤ k by omega) (show d ≤ k by omega); omega
            · have hsq : q * q ≤ n := by
                calc q * q ≤ k * q := Nat.mul_le_mul_right q (by omega)
                  _ = n := hq.symm
              by_cases hqd : q < d
              · exact hmin q hq2 hqd ⟨k, by rw [Nat.mul_comm]; exact hq⟩
              · have := Nat.mul_le_mul (show d ≤ q by omega) (show d ≤ q by omega); omega
      exact ⟨hpr, Nat.dvd_refl n, fun k hk hdvd => by
        rcases hpr.2 k hdvd with h1 | h2 <;> omega⟩
    · simp only [hgt, ↓reduceIte]
      by_cases hmod : n % d = 0
      · simp only [hmod, beq_self_eq_true, ↓reduceIte]
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        have hpr : IsPrime d := by
          refine ⟨hd, ?_⟩
          intro k hk
          by_cases h1 : k = 1
          · exact Or.inl h1
          · by_cases hkd : k = d
            · exact Or.inr hkd
            · exfalso
              have hk2 : k ≥ 2 := by
                rcases hk with ⟨q, hq⟩
                cases k with
                | zero => simp at hq; omega
                | succ m =>
                  cases m with
                  | zero => exact False.elim (h1 rfl)
                  | succ j => omega
              have hlt : k < d := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hk) hkd
              exact hmin k hk2 hlt (Nat.dvd_trans hk hdvd)
        refine ⟨hpr, hdvd, ?_⟩
        intro k hk hkn
        by_cases hlt : k < d
        · exact False.elim (hmin k hk hlt hkn)
        · omega
      · have hbeq : (n % d == 0) = false := by simp [hmod]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hmin' : ∀ k : Nat, 2 ≤ k → k < d + 1 → ¬ (k ∣ n) := by
          intro k hk1 hk2 hkn
          by_cases heq : k = d
          · subst heq; exact hmod (Nat.mod_eq_zero_of_dvd hkn)
          · exact hmin k hk1 (by omega) hkn
        have hcov' : ∀ k : Nat, d + 1 ≤ k → k * k ≤ n → k < d + 1 + f := by
          intro k hk1 hk2
          have := hcov k (by omega) hk2; omega
        exact ih (d + 1) (by omega) hmin' hcov'

private theorem lpf_spec {n : Nat} (hn : n ≥ 2) :
    IsPrime (lpf n) ∧ lpf n ∣ n ∧ (∀ k : Nat, 2 ≤ k → k ∣ n → lpf n ≤ k) := by
  unfold lpf
  simp only [show ¬ (n < 2) by omega, ↓reduceIte]
  exact spfFrom_spec n 2 n hn (by omega)
    (fun k h1 h2 => by omega)
    (fun k h1 h2 => by
      have : k ≤ k * k := Nat.le_mul_of_pos_right k (by omega)
      omega)

private theorem lpf_ge_two {n : Nat} (hn : n ≥ 2) : 2 ≤ lpf n :=
  (lpf_spec hn).1.1

private theorem lpf_eq_self_iff_prime {n : Nat} (hn : n ≥ 2) :
    lpf n = n ↔ IsPrime n := by
  constructor
  · intro h
    rw [← h]
    exact (lpf_spec hn).1
  · intro hpr
    have ⟨_, hdvd, _⟩ := lpf_spec hn
    rcases hpr.2 (lpf n) hdvd with h1 | h2
    · have := lpf_ge_two hn; omega
    · exact h2

private theorem lpf_eq_of_min_prime {n q : Nat} (hn : n ≥ 2) (hq : IsPrime q) (hdvd : q ∣ n)
    (hmin : ∀ k : Nat, IsPrime k → k ∣ n → q ≤ k) : lpf n = q := by
  have ⟨hlpr, hldvd, hlmin⟩ := lpf_spec hn
  have h1 : lpf n ≤ q := hlmin q hq.1 hdvd
  have h2 : q ≤ lpf n := hmin (lpf n) hlpr hldvd
  omega

private theorem lpf_sq_le_of_not_prime {n : Nat} (hn : n ≥ 2) (hnp : ¬ IsPrime n) :
    lpf n * lpf n ≤ n := by
  have ⟨hlpr, hldvd, hlmin⟩ := lpf_spec hn
  rcases hldvd with ⟨q, hq⟩
  have hq2 : q ≥ 2 := by
    cases q with
    | zero => simp at hq; omega
    | succ m =>
      cases m with
      | zero => rw [Nat.mul_one] at hq; rw [← hq] at hlpr; exact False.elim (hnp hlpr)
      | succ j => omega
  have hqdvd : q ∣ n := ⟨lpf n, by rw [Nat.mul_comm]; exact hq⟩
  have hle : lpf n ≤ q := hlmin q hq2 hqdvd
  calc lpf n * lpf n ≤ lpf n * q := Nat.mul_le_mul_left _ hle
    _ = n := hq.symm

private theorem coprimeFirst_lpf_ge (p : Nat → Nat) (hp : SortedPrimes p) (a m : Nat)
    (hm : m ≥ 2) :
    coprimeFirst p a m = true ↔ p a ≤ lpf m := by
  rw [coprimeFirst_iff]
  have ⟨hlpr, hldvd, hlmin⟩ := lpf_spec hm
  constructor
  · intro h
    rcases hp.surj (lpf m) hlpr with ⟨j, hj⟩
    by_cases hja : a ≤ j
    · rw [← hj]; exact hp.le_of_le hja
    · exfalso; exact h j (by omega) (hj ▸ hldvd)
  · intro hle i hi hdvd
    have h1 : lpf m ≤ p i := hlmin (p i) (hp.prime i).1 hdvd
    have h2 : p i < p a := hp.lt_of_lt hi
    omega

private theorem count_primes_lt_pa (p : Nat → Nat) (hp : SortedPrimes p) (x a : Nat)
    (_hx : x ≥ 1) (hlo : ∀ i : Nat, i < a → p i ≤ x) :
    countFilter (fun m => isPrimeB m && !coprimeFirst p a m) x = a := by
  have heq_lt : ∀ m : Nat, 1 ≤ m → m ≤ x →
      (isPrimeB m && !coprimeFirst p a m) = (isPrimeB m && decide (m < p a)) := by
    intro m _ _
    cases hB : isPrimeB m
    · simp
    · simp only [Bool.true_and]
      have hpm : IsPrime m := (isPrimeB_iff_IsPrime m).mp hB
      have hiff := coprimeFirst_prime_iff p hp a m hpm
      cases hC : coprimeFirst p a m
      · have hlt : m < p a := by
          by_cases hge : p a ≤ m
          · have := hiff.mpr hge; rw [this] at hC; cases hC
          · omega
        simp [hlt]
      · have hge : p a ≤ m := hiff.mp hC
        simp [show ¬ (m < p a) by omega]
  rw [countFilter_congr _ _ x heq_lt]
  cases a with
  | zero =>
    apply countFilter_eq_zero
    intro m _ _
    rw [hp.p0_eq_2]
    cases hB : isPrimeB m
    · simp
    · have := ((isPrimeB_iff_IsPrime m).mp hB).1
      simp [show ¬ (m < 2) by omega]
  | succ k =>
    have hpk : p k ≤ x := hlo k (by omega)
    have hcut : ∀ n : Nat, p k ≤ n → n < p (k + 1) →
        countFilter (fun m => isPrimeB m && decide (m < p (k + 1))) n = k + 1 := by
      intro n h1 h2
      rw [countFilter_congr _ isPrimeB n (fun m _ hm2 => by
        simp [show m < p (k + 1) by omega])]
      have hpc := hp.primeCount_p k
      have hle1 : primeCount (p k) ≤ primeCount n := countFilter_mono isPrimeB h1
      have hle2 : primeCount n ≤ k + 1 := by
        have : ¬ (primeCount n > k + 1) := by
          intro hg
          have := (hp.primeCount_ge_iff n (k + 1)).mp hg
          omega
        omega
      change primeCount n = k + 1
      omega
    have hstep : ∀ n : Nat, p k ≤ n →
        countFilter (fun m => isPrimeB m && decide (m < p (k + 1))) n = k + 1 := by
      intro n hpk_n
      induction n with
      | zero => have := (hp.prime k).1; omega
      | succ m ihm =>
        by_cases hlt : m + 1 < p (k + 1)
        · exact hcut (m + 1) hpk_n hlt
        · rw [countFilter]
          simp only [show ¬ (m + 1 < p (k + 1)) by omega, decide_false, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have hpk' : p k ≤ m := by have := hp.strictMono k; omega
          exact ihm hpk'
    exact hstep x hpk

theorem legendre_pi (p : Nat → Nat) (hp : SortedPrimes p) (x a : Nat)
    (hx : x ≥ 1) (hlo : ∀ i : Nat, i < a → p i ≤ x) (hhi : x < p a * p a) :
    primeCount x = phi p x a + a - 1 := by
  have ha_le : a ≤ primeCount x := by
    cases a with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hk := hlo k (by omega)
      have := (hp.primeCount_ge_iff x k).mpr hk
      omega
  have hphi_eq : phi p x a = 1 + (primeCount x - a) := by
    have hsp := countFilter_split (fun m => coprimeFirst p a m) isPrimeB x
    have hnp : countFilter (fun m => coprimeFirst p a m && !isPrimeB m) x = 1 := by
      apply countFilter_eq_one_of_unique _ x 1 (Nat.le_refl 1) hx
      intro m hm1 hm2
      constructor
      · intro h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        by_cases heq : m = 1
        · exact heq
        · exfalso
          have hmge : m ≥ 2 := by omega
          have hnotp : ¬ IsPrime m := fun hp' => by
            have := (isPrimeB_iff_IsPrime m).mpr hp'
            rw [this] at h; simp at h
          have hlge : p a ≤ lpf m := (coprimeFirst_lpf_ge p hp a m hmge).mp h.1
          have hsq : lpf m * lpf m ≤ m := lpf_sq_le_of_not_prime hmge hnotp
          have := Nat.mul_le_mul hlge hlge
          omega
      · intro heq
        subst heq
        simp only [Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨coprimeFirst_one p hp a, ?_⟩
        decide
    have hpr_add : countFilter (fun m => coprimeFirst p a m && isPrimeB m) x + a = primeCount x := by
      have hsp2 := countFilter_split isPrimeB (fun m => coprimeFirst p a m) x
      have hcomm : countFilter (fun m => isPrimeB m && coprimeFirst p a m) x =
          countFilter (fun m => coprimeFirst p a m && isPrimeB m) x := by
        apply countFilter_congr
        intro m _ _
        exact Bool.and_comm _ _
      rw [hcomm, count_primes_lt_pa p hp x a hx hlo] at hsp2
      exact hsp2.symm
    change phi p x a = _ at hsp
    omega
  have h1 : 1 ≤ phi p x a := phi_pos p hp x a hx
  omega

def omega (n : Nat) : Nat :=
  if n < 2 then 0
  else 1 + omega (n / lpf n)
termination_by n
decreasing_by
  have h := lpf_ge_two (by omega : n ≥ 2)
  exact Nat.div_lt_self (by omega) (by omega)

private theorem omega_zero : omega 0 = 0 := by unfold omega; rfl
private theorem omega_one : omega 1 = 0 := by unfold omega; rfl

private theorem omega_eq_zero_iff (n : Nat) (hn : n ≥ 1) : omega n = 0 ↔ n = 1 := by
  constructor
  · intro h
    by_cases hlt : n < 2
    · omega
    · exfalso
      rw [omega] at h
      simp only [hlt, ↓reduceIte] at h
      omega
  · intro h; subst h; exact omega_one

private theorem omega_eq_one_iff (n : Nat) (hn : n ≥ 1) : omega n = 1 ↔ IsPrime n := by
  by_cases hlt : n < 2
  · have h1 : n = 1 := by omega
    subst h1
    constructor
    · intro h; rw [omega_one] at h; omega
    · intro h; have := h.1; omega
  · have hn2 : n ≥ 2 := by omega
    have ⟨hlpr, hldvd, _⟩ := lpf_spec hn2
    have hstep : omega n = 1 + omega (n / lpf n) := by
      conv => lhs; unfold omega
      simp [hlt]
    have hqpos : n / lpf n ≥ 1 := by
      have hle : lpf n ≤ n := Nat.le_of_dvd (by omega) hldvd
      exact Nat.div_pos hle (by have := hlpr.1; omega)
    rw [hstep]
    constructor
    · intro h
      have hz : omega (n / lpf n) = 0 := by omega
      have h1 : n / lpf n = 1 := (omega_eq_zero_iff _ hqpos).mp hz
      have hmul : lpf n * (n / lpf n) = n := Nat.mul_div_cancel' hldvd
      rw [h1, Nat.mul_one] at hmul
      rw [← hmul]; exact hlpr
    · intro hpr
      have heq : lpf n = n := (lpf_eq_self_iff_prime hn2).mpr hpr
      rw [heq, Nat.div_self (by omega), omega_one]

private theorem omega_mul_prime {q r : Nat} (hq : IsPrime q) (hr : r ≥ 1)
    (hle : ∀ k : Nat, IsPrime k → k ∣ r → q ≤ k) :
    omega (q * r) = 1 + omega r := by
  have hge2 : q * r ≥ 2 := by
    have := Nat.mul_le_mul hq.1 hr
    omega
  have hl : lpf (q * r) = q := by
    apply lpf_eq_of_min_prime hge2 hq ⟨r, rfl⟩
    intro k hk hdvd
    rcases prime_dvd_mul hk hdvd with h1 | h2
    · have := prime_dvd_prime_eq hk hq h1; omega
    · exact hle k hk h2
  conv => lhs; unfold omega
  simp only [show ¬ (q * r < 2) by omega, ↓reduceIte, hl]
  rw [Nat.mul_div_cancel_left r (by have := hq.1; omega)]

private theorem pow_omega_le_of_min_factor (n m : Nat) (hn : n ≥ 1)
    (hmin : ∀ q : Nat, IsPrime q → q ∣ n → m ≤ q) :
    m ^ omega n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < 2
    · have h1 : n = 1 := by omega
      subst h1
      rw [omega_one, Nat.pow_zero]
      exact Nat.le_refl 1
    · have hn2 : n ≥ 2 := by omega
      have ⟨hlpr, hldvd, _⟩ := lpf_spec hn2
      have hqm : m ≤ lpf n := hmin (lpf n) hlpr hldvd
      have hdiv_lt : n / lpf n < n := Nat.div_lt_self (by omega) (by have := hlpr.1; omega)
      have hdiv_pos : n / lpf n ≥ 1 :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hldvd) (by have := hlpr.1; omega)
      have hmin' : ∀ q : Nat, IsPrime q → q ∣ (n / lpf n) → m ≤ q := by
        intro q hq hqd
        exact hmin q hq (Nat.dvd_trans hqd (Nat.div_dvd_of_dvd hldvd))
      have hih := ih (n / lpf n) hdiv_lt hdiv_pos hmin'
      have hstep : omega n = 1 + omega (n / lpf n) := by
        conv => lhs; unfold omega
        simp [hlt]
      rw [hstep, Nat.add_comm, Nat.pow_succ]
      calc m ^ omega (n / lpf n) * m
          ≤ (n / lpf n) * lpf n := Nat.mul_le_mul hih hqm
        _ = n := by rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hldvd

theorem omega_ge_of_min_factor (n m k : Nat) (hn : n ≥ 1) (hm : m ≥ 1)
    (hmin : ∀ q : Nat, IsPrime q → q ∣ n → m ≤ q) (hge : omega n ≥ k) :
    m ^ k ≤ n := by
  have h1 : m ^ k ≤ m ^ omega n := Nat.pow_le_pow_right hm hge
  exact Nat.le_trans h1 (pow_omega_le_of_min_factor n m hn hmin)

def Pk (p : Nat → Nat) (x a k : Nat) : Nat :=
  countFilter (fun m => coprimeFirst p a m && (omega m == k)) x

def P2 (p : Nat → Nat) (x a : Nat) : Nat :=
  Pk p x a 2

theorem P_ge_three_eq_zero (p : Nat → Nat) (hp : SortedPrimes p) (x a k : Nat)
    (hk : k ≥ 3) (hhi : x < p a * p a * p a) :
    Pk p x a k = 0 := by
  apply countFilter_eq_zero
  intro m hm1 hm2
  cases hC : coprimeFirst p a m
  · simp
  · simp only [Bool.true_and]
    by_cases heq : omega m = k
    · exfalso
      have hmin : ∀ q : Nat, IsPrime q → q ∣ m → p a ≤ q := by
        intro q hq hqd
        have hm2' : m ≥ 2 := Nat.le_trans hq.1 (Nat.le_of_dvd (by omega) hqd)
        have hle := (coprimeFirst_lpf_ge p hp a m hm2').mp hC
        have hspec := lpf_spec hm2'
        exact Nat.le_trans hle (hspec.2.2 q hq.1 hqd)
      have hpow := omega_ge_of_min_factor m (p a) 3 hm1 (by have := (hp.prime a).1; omega) hmin (by omega)
      have hcube : p a ^ 3 = p a * p a * p a := by
        simp [Nat.pow_succ, Nat.pow_zero]
      rw [hcube] at hpow
      omega
    · simp [heq]

theorem meissel_lehmer_pi (p : Nat → Nat) (hp : SortedPrimes p) (x a : Nat)
    (hx : x ≥ 1) (hlo : ∀ i : Nat, i < a → p i ≤ x) (hhi : x < p a * p a * p a) :
    primeCount x = phi p x a + a - 1 - P2 p x a := by
  have hpart : phi p x a = 1 + (primeCount x - a) + P2 p x a := by
    have hsp0 := countFilter_split (fun m => coprimeFirst p a m) (fun m => omega m == 0) x
    have h0 : countFilter (fun m => coprimeFirst p a m && (omega m == 0)) x = 1 := by
      apply countFilter_eq_one_of_unique _ x 1 (Nat.le_refl 1) hx
      intro m hm1 _
      constructor
      · intro h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact (omega_eq_zero_iff m hm1).mp h.2
      · intro heq
        subst heq
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨coprimeFirst_one p hp a, omega_one⟩
    have hsp1 := countFilter_split
      (fun m => coprimeFirst p a m && !(omega m == 0)) (fun m => omega m == 1) x
    have h1 : countFilter (fun m => (coprimeFirst p a m && !(omega m == 0)) && (omega m == 1)) x + a =
        primeCount x := by
      have heq1 : countFilter (fun m => (coprimeFirst p a m && !(omega m == 0)) && (omega m == 1)) x =
          countFilter (fun m => coprimeFirst p a m && isPrimeB m) x := by
        apply countFilter_congr
        intro m hm1 _
        cases hC : coprimeFirst p a m
        · simp
        · simp only [Bool.true_and]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
          rw [isPrimeB_iff_IsPrime, omega_eq_one_iff m hm1]
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨by rw [(omega_eq_one_iff m hm1).mpr h]; decide, h⟩
      rw [heq1]
      have hsp2 := countFilter_split isPrimeB (fun m => coprimeFirst p a m) x
      have hcomm : countFilter (fun m => isPrimeB m && coprimeFirst p a m) x =
          countFilter (fun m => coprimeFirst p a m && isPrimeB m) x := by
        apply countFilter_congr; intro m _ _; exact Bool.and_comm _ _
      rw [hcomm, count_primes_lt_pa p hp x a hx hlo] at hsp2
      exact hsp2.symm
    have h2 : countFilter (fun m => (coprimeFirst p a m && !(omega m == 0)) && !(omega m == 1)) x =
        P2 p x a := by
      apply countFilter_congr
      intro m hm1 hm2
      cases hC : coprimeFirst p a m
      · simp
      · simp only [Bool.true_and]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
        constructor
        · intro ⟨hne0, hne1⟩
          by_cases h2eq : omega m = 2
          · exact h2eq
          · exfalso
            have hge3 : omega m ≥ 3 := by omega
            have hmin : ∀ q : Nat, IsPrime q → q ∣ m → p a ≤ q := by
              intro q hq hqd
              have hm2' : m ≥ 2 := Nat.le_trans hq.1 (Nat.le_of_dvd (by omega) hqd)
              have hle := (coprimeFirst_lpf_ge p hp a m hm2').mp hC
              have ⟨_, _, hlmin⟩ := lpf_spec hm2'
              exact Nat.le_trans hle (hlmin q hq.1 hqd)
            have hpow := omega_ge_of_min_factor m (p a) 3 hm1 (by have := (hp.prime a).1; omega) hmin hge3
            have hcube : p a ^ 3 = p a * p a * p a := by
              simp [Nat.pow_succ, Nat.pow_zero]
            rw [hcube] at hpow
            have hle_x : p a * p a * p a ≤ x := Nat.le_trans hpow hm2
            exact False.elim (Nat.not_lt_of_le hle_x hhi)
        · intro h2eq
          rw [h2eq]; omega
    change phi p x a = _ at hsp0
    rw [h0, hsp1, h2] at hsp0
    omega
  have ha_le : a ≤ primeCount x := by
    cases a with
    | zero => exact Nat.zero_le _
    | succ k =>
      have := (hp.primeCount_ge_iff x k).mpr (hlo k (by omega))
      omega
  omega

def sumPiQuot (p : Nat → Nat) (x i len : Nat) : Nat :=
  match len with
  | 0 => 0
  | len + 1 => primeCount (x / p i) + sumPiQuot p x (i + 1) len

private def sumIdx (i : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => i + sumIdx (i + 1) len

private theorem sumIdx_eq (i len : Nat) :
    2 * sumIdx i len = (i + len) * (i + len - 1) - i * (i - 1) := by
  induction len generalizing i with
  | zero =>
    simp [sumIdx]
  | succ k ih =>
    simp only [sumIdx]
    have h := ih (i + 1)
    have h1 : i + 1 + k = i + (k + 1) := by omega
    rw [h1] at h
    have hstep : 2 * (i + sumIdx (i + 1) k) = 2 * i + 2 * sumIdx (i + 1) k := Nat.mul_add 2 _ _
    rw [hstep, h]
    have htri : (i + 1) * i = i * (i - 1) + 2 * i := by
      cases i with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_comm (m + 1 + 1) (m + 1), Nat.mul_add, Nat.mul_one]
        have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := Nat.mul_succ (m + 1) m
        omega
    have hle1 : i * (i - 1) ≤ (i + 1) * i := by omega
    have hle2 : (i + 1) * i ≤ (i + (k + 1)) * (i + (k + 1) - 1) := by
      apply Nat.mul_le_mul <;> omega
    have hsub : (i + 1 + k - 1) = i + k := by omega
    have heq_sub : (i + 1) * (i + 1 - 1) = (i + 1) * i := by simp
    rw [heq_sub] at h ⊢
    omega

private theorem sumIdx_two_dvd (i len : Nat) :
    sumIdx i len + i * (i - 1) / 2 = (i + len) * (i + len - 1) / 2 := by
  have heven : ∀ n : Nat, 2 ∣ n * (n - 1) := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      by_cases hpar : m % 2 = 0
      · exact ⟨(m + 1) * (m / 2), by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 (m + 1), Nat.mul_assoc]
          congr 1; omega⟩
      · exact ⟨((m + 1) / 2) * m, by
          rw [← Nat.mul_assoc]
          congr 1; omega⟩
  have h1 := heven i
  have h2 := heven (i + len)
  have h3 := sumIdx_eq i len
  have hle : i * (i - 1) ≤ (i + len) * (i + len - 1) := by
    apply Nat.mul_le_mul <;> omega
  omega

private theorem P2_with_lpf (p : Nat → Nat) (hp : SortedPrimes p) (x i : Nat)
    (hsq : p i * p i ≤ x) :
    countFilter (fun m => (omega m == 2) && (lpf m == p i)) x = primeCount (x / p i) - i := by
  have hpi_pr : IsPrime (p i) := hp.prime i
  have hpi_pos : p i > 0 := by have := hpi_pr.1; omega
  have hge_i : ∀ y : Nat, p i ≤ y →
      countFilter (fun m => (omega m == 2) && (lpf m == p i)) y = primeCount (y / p i) - i := by
    intro y hy
    induction y with
    | zero => omega
    | succ k ih =>
      by_cases hlt : k + 1 < p i * p i
      · have hzero : countFilter (fun m => (omega m == 2) && (lpf m == p i)) (k + 1) = 0 := by
          apply countFilter_eq_zero
          intro m hm1 hm2
          by_cases heq : omega m = 2 ∧ lpf m = p i
          · exfalso
            have hm2' : m ≥ 2 := by
              by_cases h1 : m = 1
              · subst h1; rw [omega_one] at heq; omega
              · omega
            have hnp : ¬ IsPrime m := fun hpr => by
              have := (omega_eq_one_iff m hm1).mpr hpr; omega
            have hsq_m : lpf m * lpf m ≤ m := lpf_sq_le_of_not_prime hm2' hnp
            rw [heq.2] at hsq_m
            omega
          · cases h1 : (omega m == 2) <;> cases h2 : (lpf m == p i) <;> simp at *
            exact heq h1 h2
        have hqlt : (k + 1) / p i < p i := by
          rw [Nat.div_lt_iff_lt_mul hpi_pos]
          exact hlt
        have hpq : primeCount ((k + 1) / p i) ≤ i := by
          by_cases hg : primeCount ((k + 1) / p i) > i
          · exfalso
            have := (hp.primeCount_ge_iff ((k + 1) / p i) i).mp hg
            omega
          · omega
        rw [hzero]
        omega
      · have hge_sq : p i * p i ≤ k + 1 := by omega
        by_cases heq_sq : k + 1 = p i * p i
        · have hprev_zero : countFilter (fun m => (omega m == 2) && (lpf m == p i)) k = 0 := by
            apply countFilter_eq_zero
            intro m hm1 hm2
            by_cases heq : omega m = 2 ∧ lpf m = p i
            · exfalso
              have hm2' : m ≥ 2 := by
                by_cases h1 : m = 1
                · subst h1; rw [omega_one] at heq; omega
                · omega
              have hnp : ¬ IsPrime m := fun hpr => by
                have := (omega_eq_one_iff m hm1).mpr hpr; omega
              have hsq_m : lpf m * lpf m ≤ m := lpf_sq_le_of_not_prime hm2' hnp
              rw [heq.2] at hsq_m
              omega
            · cases h1 : (omega m == 2) <;> cases h2 : (lpf m == p i) <;> simp at *
              exact heq h1 h2
          rw [countFilter, hprev_zero]
          have homega : omega (k + 1) = 2 := by
            rw [heq_sq, omega_mul_prime hpi_pr (by omega)]
            · rw [(omega_eq_one_iff (p i) (by omega)).mpr hpi_pr]
            · intro q hq hqd
              have := prime_dvd_prime_eq hq hpi_pr hqd; omega
          have hlpf_eq : lpf (k + 1) = p i := by
            rw [heq_sq]
            apply lpf_eq_of_min_prime (by have := hpi_pr.1; have := Nat.mul_le_mul hpi_pr.1 hpi_pr.1; omega)
              hpi_pr ⟨p i, rfl⟩
            intro q hq hqd
            rcases prime_dvd_mul hq hqd with h1 | h2
            · have := prime_dvd_prime_eq hq hpi_pr h1; omega
            · have := prime_dvd_prime_eq hq hpi_pr h2; omega
          have hqeq : (k + 1) / p i = p i := by
            rw [heq_sq, Nat.mul_div_cancel_left _ hpi_pos]
          rw [homega, hlpf_eq, hqeq, hp.primeCount_p i]
          simp
        · have hk_ge : p i * p i ≤ k := by omega
          have hk_ge_pi : p i ≤ k := Nat.le_trans (Nat.le_mul_of_pos_right _ hpi_pos) hk_ge
          rw [countFilter, ih hk_ge_pi]
          by_cases hdvd : (k + 1) % p i = 0
          · have hdiv_eq : (k + 1) / p i = k / p i + 1 := by
              have h1 : p i * ((k + 1) / p i) = k + 1 := by
                have := Nat.div_add_mod (k + 1) (p i); omega
              have h2 : p i * (k / p i) + k % p i = k := Nat.div_add_mod k (p i)
              have h3 : k % p i < p i := Nat.mod_lt k hpi_pos
              have hlt1 : k / p i < (k + 1) / p i := by
                by_cases hc : k / p i < (k + 1) / p i
                · exact hc
                · have := Nat.mul_le_mul_left (p i) (show (k + 1) / p i ≤ k / p i by omega)
                  omega
              have hle2 : (k + 1) / p i ≤ k / p i + 1 := by
                have : p i * ((k + 1) / p i) ≤ p i * (k / p i + 1) := by
                  rw [Nat.mul_add, Nat.mul_one]; omega
                exact Nat.le_of_mul_le_mul_left this hpi_pos
              omega
            have hmul : p i * ((k + 1) / p i) = k + 1 := by
              have := Nat.div_add_mod (k + 1) (p i); omega
            have hq_ge : p i ≤ (k + 1) / p i := by
              have : p i * p i ≤ p i * ((k + 1) / p i) := by rw [hmul]; exact hge_sq
              exact Nat.le_of_mul_le_mul_left this hpi_pos
            have hprev_ge : i + 1 ≤ primeCount (k / p i) := by
              have hkp : p i ≤ k / p i := by
                have : p i * p i ≤ p i * (k / p i) := by
                  have h1 : p i * (k / p i + 1) = k + 1 := by rw [← hdiv_eq]; exact hmul
                  have h2 : k ≥ p i * p i := hk_ge
                  rw [Nat.mul_add, Nat.mul_one] at h1
                  have h3 : k % p i = p i - 1 := by
                    have := Nat.div_add_mod k (p i); omega
                  have h4 : p i * (k / p i) = k - (p i - 1) := by
                    have := Nat.div_add_mod k (p i); omega
                  by_cases hc : p i ≤ k / p i
                  · exact Nat.mul_le_mul_left _ hc
                  · exfalso
                    have := Nat.mul_le_mul_left (p i) (show k / p i + 1 ≤ p i by omega)
                    rw [Nat.mul_add, Nat.mul_one, h1] at this; omega
                exact Nat.le_of_mul_le_mul_left this hpi_pos
              have := (hp.primeCount_ge_iff (k / p i) i).mpr hkp
              omega
            have hcond : ((omega (k + 1) == 2) && (lpf (k + 1) == p i)) = isPrimeB ((k + 1) / p i) := by
              apply Bool.eq_iff_iff.mpr
              rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, isPrimeB_iff_IsPrime]
              constructor
              · intro ⟨ho2, hl⟩
                have hstep : omega (k + 1) = 1 + omega ((k + 1) / lpf (k + 1)) := by
                  conv => lhs; unfold omega
                  have hge2 : k + 1 ≥ 2 := by
                    have h1' := hpi_pr.1
                    have h2' := Nat.mul_le_mul h1' h1'
                    omega
                  simp [show ¬ (k + 1 < 2) by omega]
                rw [hl] at hstep
                have ho1 : omega ((k + 1) / p i) = 1 := by omega
                exact (omega_eq_one_iff _ (by omega)).mp ho1
              · intro hqpr
                have hmin : ∀ r : Nat, IsPrime r → r ∣ ((k + 1) / p i) → p i ≤ r := by
                  intro r hr hrd
                  have := prime_dvd_prime_eq hr hqpr hrd
                  omega
                have hl : lpf (k + 1) = p i := by
                  rw [← hmul]
                  apply lpf_eq_of_min_prime (by rw [hmul]; have := hpi_pr.1; have := Nat.mul_le_mul hpi_pr.1 hpi_pr.1; omega)
                    hpi_pr ⟨_, rfl⟩
                  intro r hr hrd
                  rcases prime_dvd_mul hr hrd with h1 | h2
                  · have := prime_dvd_prime_eq hr hpi_pr h1; omega
                  · exact hmin r hr h2
                have ho : omega (k + 1) = 2 := by
                  rw [← hmul, omega_mul_prime hpi_pr (by omega) hmin]
                  rw [(omega_eq_one_iff _ (by omega)).mpr hqpr]
                exact ⟨ho, hl⟩
            rw [hcond]
            unfold primeCount
            rw [hdiv_eq, countFilter]
            change (countFilter isPrimeB (k / p i) - i) + (if isPrimeB (k / p i + 1) then 1 else 0) =
              (countFilter isPrimeB (k / p i) + if isPrimeB (k / p i + 1) then 1 else 0) - i
            change i + 1 ≤ countFilter isPrimeB (k / p i) at hprev_ge
            omega
          · have hdiv_eq : (k + 1) / p i = k / p i := by
              have h1 : p i * ((k + 1) / p i) + (k + 1) % p i = k + 1 := Nat.div_add_mod (k + 1) (p i)
              have h2 : p i * (k / p i) + k % p i = k := Nat.div_add_mod k (p i)
              have hm1 : (k + 1) % p i < p i := Nat.mod_lt (k + 1) hpi_pos
              have hm2 : k % p i < p i := Nat.mod_lt k hpi_pos
              by_cases hlt' : k / p i < (k + 1) / p i
              · exfalso
                have := Nat.mul_le_mul_left (p i) (show k / p i + 1 ≤ (k + 1) / p i by omega)
                rw [Nat.mul_add, Nat.mul_one] at this; omega
              · by_cases hgt' : (k + 1) / p i < k / p i
                · exfalso
                  have := Nat.mul_le_mul_left (p i) (show (k + 1) / p i + 1 ≤ k / p i by omega)
                  rw [Nat.mul_add, Nat.mul_one] at this; omega
                · omega
            have hfalse : (lpf (k + 1) == p i) = false := by
              cases hB : (lpf (k + 1) == p i)
              · rfl
              · exfalso
                have heq := beq_iff_eq.mp hB
                have hge2 : k + 1 ≥ 2 := by
                  have := Nat.mul_le_mul hpi_pr.1 hpi_pr.1; omega
                have ⟨_, hldvd, _⟩ := lpf_spec hge2
                rw [heq] at hldvd
                exact hdvd (Nat.mod_eq_zero_of_dvd hldvd)
            rw [hfalse, Bool.and_false, hdiv_eq]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  exact hge_i x (Nat.le_trans (Nat.le_mul_of_pos_right _ hpi_pos) hsq)

private theorem P2_eq_sum (p : Nat → Nat) (hp : SortedPrimes p) (x a b : Nat)
    (hab : a ≤ b)
    (hble : ∀ i : Nat, i < b → p i * p i ≤ x)
    (hbgt : x < p b * p b) :
    P2 p x a + sumIdx a (b - a) = sumPiQuot p x a (b - a) := by
  have hgen : ∀ a : Nat, a ≤ b →
      P2 p x a + sumIdx a (b - a) = sumPiQuot p x a (b - a) := by
    intro a' ha'
    have hdiff : ∃ d, b - a' = d := ⟨b - a', rfl⟩
    rcases hdiff with ⟨d, hd⟩
    induction d generalizing a' with
    | zero =>
      have heq : a' = b := by omega
      rw [heq, Nat.sub_self]
      simp only [sumIdx, sumPiQuot, Nat.add_zero]
      apply countFilter_eq_zero
      intro m hm1 hm2
      cases hC : coprimeFirst p b m
      · simp
      · simp only [Bool.true_and]
        by_cases ho : omega m = 2
        · exfalso
          have hm2' : m ≥ 2 := by
            by_cases h1 : m = 1
            · subst h1; rw [omega_one] at ho; omega
            · omega
          have hnp : ¬ IsPrime m := fun hpr => by
            have := (omega_eq_one_iff m hm1).mpr hpr; omega
          have hsq_m := lpf_sq_le_of_not_prime hm2' hnp
          have hlge := (coprimeFirst_lpf_ge p hp b m hm2').mp hC
          have := Nat.mul_le_mul hlge hlge
          omega
        · rw [show (omega m == 2) = false by simp [ho]]
    | succ k ih =>
      have hlt_b : a' < b := by omega
      have hsp := countFilter_split
        (fun m => coprimeFirst p a' m && (omega m == 2))
        (fun m => m % p a' == 0) x
      have hleft : countFilter (fun m => (coprimeFirst p a' m && (omega m == 2)) && (m % p a' == 0)) x =
          primeCount (x / p a') - a' := by
        rw [← P2_with_lpf p hp x a' (hble a' hlt_b)]
        apply countFilter_congr
        intro m hm1 _
        by_cases hm2 : m ≥ 2
        · apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, beq_iff_eq]
          constructor
          · intro ⟨⟨hC, ho⟩, hmod⟩
            refine ⟨ho, ?_⟩
            have hlge := (coprimeFirst_lpf_ge p hp a' m hm2).mp hC
            have ⟨_, _, hlmin⟩ := lpf_spec hm2
            have hlle := hlmin (p a') (hp.prime a').1 (Nat.dvd_of_mod_eq_zero hmod)
            omega
          · intro ⟨ho, hl⟩
            have ⟨_, hldvd, _⟩ := lpf_spec hm2
            rw [hl] at hldvd
            refine ⟨⟨(coprimeFirst_lpf_ge p hp a' m hm2).mpr (by omega), ho⟩,
              Nat.mod_eq_zero_of_dvd hldvd⟩
        · have h1 : m = 1 := by omega
          subst h1
          rw [omega_one]
          simp only [show ((0 : Nat) == 2) = false by rfl, Bool.and_false, Bool.false_and]
      have hright : countFilter (fun m => (coprimeFirst p a' m && (omega m == 2)) && !(m % p a' == 0)) x =
          P2 p x (a' + 1) := by
        apply countFilter_congr
        intro m _ _
        simp only [coprimeFirst, bne]
        by_cases hmod : m % p a' = 0 <;> simp [hmod, Bool.and_comm, Bool.and_assoc]
      have hih := ih (a' + 1) (by omega) (by omega)
      have hge_q : a' ≤ primeCount (x / p a') := by
        have hsq := hble a' hlt_b
        have hpos : p a' > 0 := by have := (hp.prime a').1; omega
        have hle : p a' ≤ x / p a' := by
          rw [Nat.le_div_iff_mul_le hpos]; exact hsq
        have := (hp.primeCount_ge_iff (x / p a') a').mpr hle
        omega
      change P2 p x a' = _ at hsp
      rw [hleft, hright] at hsp
      rw [hd]
      change P2 p x a' + (a' + sumIdx (a' + 1) k) = primeCount (x / p a') + sumPiQuot p x (a' + 1) k
      have hsub_eq : b - (a' + 1) = k := by omega
      rw [hsub_eq] at hih
      omega
  exact hgen a hab

theorem P2_closed_form (p : Nat → Nat) (hp : SortedPrimes p) (x a b : Nat)
    (hab : a ≤ b)
    (hble : ∀ i : Nat, i < b → p i * p i ≤ x)
    (hbgt : x < p b * p b) :
    P2 p x a + b * (b - 1) / 2 = sumPiQuot p x a (b - a) + a * (a - 1) / 2 := by
  have h1 := P2_eq_sum p hp x a b hab hble hbgt
  have h2 := sumIdx_two_dvd a (b - a)
  rw [Nat.add_sub_of_le hab] at h2
  omega

def mu (n : Nat) : Int :=
  if n = 0 then 0
  else if n = 1 then 1
  else
    let q := lpf n
    let r := n / q
    if r % q = 0 then 0 else -mu r
termination_by n
decreasing_by
  have h := lpf_ge_two (by omega : n ≥ 2)
  exact Nat.div_lt_self (by omega) (by omega)

private theorem mu_zero : mu 0 = 0 := by unfold mu; rfl
private theorem mu_one : mu 1 = 1 := by unfold mu; rfl

private theorem mu_mul_prime_of_min {q r : Nat} (hq : IsPrime q) (hr : r ≥ 1)
    (hle : ∀ k : Nat, IsPrime k → k ∣ r → q ≤ k) :
    mu (q * r) = if r % q = 0 then 0 else -mu r := by
  have hge2 : q * r ≥ 2 := by
    have := Nat.mul_le_mul hq.1 hr
    omega
  have hl : lpf (q * r) = q := by
    apply lpf_eq_of_min_prime hge2 hq ⟨r, rfl⟩
    intro k hk hdvd
    rcases prime_dvd_mul hk hdvd with h1 | h2
    · have := prime_dvd_prime_eq hk hq h1; omega
    · exact hle k hk h2
  conv => lhs; unfold mu
  simp only [show ¬ (q * r = 0) by omega, show ¬ (q * r = 1) by omega, ↓reduceIte, hl]
  rw [Nat.mul_div_cancel_left r (by have := hq.1; omega)]

private theorem mu_mul_pa_eq_neg (p : Nat → Nat) (hp : SortedPrimes p) (a d : Nat)
    (hd : d ≥ 1) (hmin : ∀ k : Nat, IsPrime k → k ∣ d → p a < k) :
    mu (p a * d) = -mu d := by
  rw [mu_mul_prime_of_min (hp.prime a) hd (fun k hk hkd => Nat.le_of_lt (hmin k hk hkd))]
  have hndvd : d % p a ≠ 0 := by
    intro h0
    have := hmin (p a) (hp.prime a) (Nat.dvd_of_mod_eq_zero h0)
    omega
  simp [hndvd]

private theorem mu_mul_pa_of_coprime (p : Nat → Nat) (hp : SortedPrimes p) (a d : Nat)
    (hd : d ≥ 1) (hge : ∀ k : Nat, IsPrime k → k ∣ d → p a ≤ k) (hndvd : ¬ (p a ∣ d)) :
    mu (p a * d) = -mu d := by
  apply mu_mul_pa_eq_neg p hp a d hd
  intro k hk hkd
  have h1 := hge k hk hkd
  by_cases heq : k = p a
  · subst heq; exact False.elim (hndvd hkd)
  · omega

def phiExpand (p : Nat → Nat) (x : Nat) : Nat → Int
  | 0 => (x : Int)
  | a + 1 => phiExpand p x a - phiExpand p (x / p a) a

theorem phiExpand_eq_phi (p : Nat → Nat) (hp : SortedPrimes p) (x a : Nat) :
    phiExpand p x a = (phi p x a : Int) := by
  induction a generalizing x with
  | zero =>
    simp [phiExpand, phi_zero_idx]
  | succ k ih =>
    simp only [phiExpand, ih]
    have hrec := legendre_recurrence p hp x k
    omega

def phiMuSum (p : Nat → Nat) (x : Nat) : Nat → Nat → Int
  | 0, d => mu d * (x / d : Nat)
  | a + 1, d => phiMuSum p x a d + phiMuSum p x a (p a * d)

private theorem phiMuSum_eq_mu_phi (p : Nat → Nat) (hp : SortedPrimes p) (x a d : Nat)
    (hd : d ≥ 1) (hmin : ∀ k : Nat, IsPrime k → k ∣ d → p a ≤ k) :
    phiMuSum p x a d = mu d * (phi p (x / d) a : Int) := by
  induction a generalizing d with
  | zero =>
    simp [phiMuSum, phi_zero_idx]
  | succ k ih =>
    simp only [phiMuSum]
    have hmin_k : ∀ q : Nat, IsPrime q → q ∣ d → p k ≤ q := by
      intro q hq hqd
      exact Nat.le_trans (Nat.le_of_lt (hp.strictMono k)) (hmin q hq hqd)
    have hmin_pk : ∀ q : Nat, IsPrime q → q ∣ p k * d → p k ≤ q := by
      intro q hq hqd
      rcases prime_dvd_mul hq hqd with h1 | h2
      · have := prime_dvd_prime_eq hq (hp.prime k) h1; omega
      · exact hmin_k q hq h2
    have hndvd : ¬ (p k ∣ d) := by
      intro hdvd
      have h1 := hmin (p k) (hp.prime k) hdvd
      have h2 := hp.strictMono k
      omega
    rw [ih d hd hmin_k, ih (p k * d) (by
      have hpk := (hp.prime k).1
      have hmul := Nat.mul_le_mul hpk hd
      omega) hmin_pk]
    rw [mu_mul_pa_of_coprime p hp k d hd hmin_k hndvd]
    have hdiv : x / (p k * d) = (x / d) / p k := by
      rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
    rw [hdiv]
    have hrec := legendre_recurrence p hp (x / d) k
    have hrecI : (phi p (x / d) (k + 1) : Int) = (phi p (x / d) k : Int) - (phi p ((x / d) / p k) k : Int) := by
      omega
    rw [hrecI, Int.mul_sub, Int.neg_mul]
    omega

theorem phiMuSum_eq_phi (p : Nat → Nat) (hp : SortedPrimes p) (x a : Nat) :
    phiMuSum p x a 1 = (phi p x a : Int) := by
  rw [phiMuSum_eq_mu_phi p hp x a 1 (Nat.le_refl 1) (fun q hq hqd => by
    have := Nat.eq_one_of_dvd_one hqd; have := hq.1; omega)]
  rw [mu_one, Nat.div_one, Int.one_mul]

def s0Tree (p : Nat → Nat) (x y : Nat) : Nat → Nat → Int
  | 0, m => mu m * (x / m : Nat)
  | b + 1, m =>
    s0Tree p x y b m +
    if p b * m ≤ y then s0Tree p x y b (p b * m) else 0

def specialTree (p : Nat → Nat) (x y : Nat) : Nat → Nat → Int
  | 0, _ => 0
  | b + 1, m =>
    specialTree p x y b m +
    if p b * m ≤ y then specialTree p x y b (p b * m)
    else -mu m * (phi p (x / (p b * m)) b : Int)

def specialLeaves (p : Nat → Nat) (y : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | b + 1, m =>
    specialLeaves p y b m ++
    if p b * m ≤ y then specialLeaves p y b (p b * m)
    else [(m, b)]

def evalLeaf (p : Nat → Nat) (x : Nat) (leaf : Nat × Nat) : Int :=
  -mu leaf.1 * (phi p (x / (p leaf.2 * leaf.1)) leaf.2 : Int)

def sumLeaves (p : Nat → Nat) (x : Nat) : List (Nat × Nat) → Int
  | [] => 0
  | l :: ls => evalLeaf p x l + sumLeaves p x ls

private theorem sumLeaves_append (p : Nat → Nat) (x : Nat) (l1 l2 : List (Nat × Nat)) :
    sumLeaves p x (l1 ++ l2) = sumLeaves p x l1 + sumLeaves p x l2 := by
  induction l1 with
  | nil => simp [sumLeaves]
  | cons a t ih => simp only [List.cons_append, sumLeaves, ih]; omega

theorem specialTree_eq_sumLeaves (p : Nat → Nat) (x y b m : Nat) :
    specialTree p x y b m = sumLeaves p x (specialLeaves p y b m) := by
  induction b generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [specialTree, specialLeaves, sumLeaves_append, ih]
    split <;> simp [sumLeaves, evalLeaf]

private theorem phi_eq_S0_add_special_aux (p : Nat → Nat) (hp : SortedPrimes p) (x y b m : Nat)
    (hm : m ≥ 1) (hmin : ∀ q : Nat, IsPrime q → q ∣ m → p b ≤ q) :
    mu m * (phi p (x / m) b : Int) = s0Tree p x y b m + specialTree p x y b m := by
  induction b generalizing m with
  | zero =>
    simp [s0Tree, specialTree, phi_zero_idx]
  | succ k ih =>
    simp only [s0Tree, specialTree]
    have hmin_k : ∀ q : Nat, IsPrime q → q ∣ m → p k ≤ q := by
      intro q hq hqd
      exact Nat.le_trans (Nat.le_of_lt (hp.strictMono k)) (hmin q hq hqd)
    have hmin_pk : ∀ q : Nat, IsPrime q → q ∣ p k * m → p k ≤ q := by
      intro q hq hqd
      rcases prime_dvd_mul hq hqd with h1 | h2
      · have := prime_dvd_prime_eq hq (hp.prime k) h1; omega
      · exact hmin_k q hq h2
    have hndvd : ¬ (p k ∣ m) := by
      intro hdvd
      have h1 := hmin (p k) (hp.prime k) hdvd
      have h2 := hp.strictMono k
      omega
    have hrec := legendre_recurrence p hp (x / m) k
    have hdiv : x / (p k * m) = (x / m) / p k := by
      rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
    have hleft := ih m hm hmin_k
    have hmu := mu_mul_pa_of_coprime p hp k m hm hmin_k hndvd
    have hsplit : mu m * (phi p (x / m) (k + 1) : Int) =
        mu m * (phi p (x / m) k : Int) + (-mu m * (phi p (x / (p k * m)) k : Int)) := by
      rw [hdiv]
      have hrecI : (phi p (x / m) (k + 1) : Int) =
          (phi p (x / m) k : Int) - (phi p ((x / m) / p k) k : Int) := by omega
      rw [hrecI, Int.mul_sub, Int.neg_mul]
      omega
    rw [hsplit, hleft]
    by_cases hle : p k * m ≤ y
    · simp only [hle, ↓reduceIte]
      have hright := ih (p k * m) (by
        have hpk := (hp.prime k).1
        have hmul := Nat.mul_le_mul hpk hm
        omega) hmin_pk
      rw [hmu] at hright
      omega
    · simp only [hle, ↓reduceIte]
      omega

theorem phi_eq_S0_add_special (p : Nat → Nat) (hp : SortedPrimes p) (x y a : Nat) :
    (phi p x a : Int) = s0Tree p x y a 1 + specialTree p x y a 1 := by
  have h := phi_eq_S0_add_special_aux p hp x y a 1 (Nat.le_refl 1) (fun q hq hqd => by
    have := Nat.eq_one_of_dvd_one hqd; have := hq.1; omega)
  rw [mu_one, Nat.div_one, Int.one_mul] at h
  exact h

private theorem specialLeaves_mem_props (p : Nat → Nat) (hp : SortedPrimes p) (y b m : Nat)
    (hm : m ≥ 1) (hmy : m ≤ y)
    (leaf : Nat × Nat) (hmem : leaf ∈ specialLeaves p y b m) :
    leaf.2 < b ∧ m ∣ leaf.1 ∧ leaf.1 ≤ y ∧ p leaf.2 * leaf.1 > y ∧
    (∀ i : Nat, i ≥ b → ¬ (p i ∣ m) → ¬ (p i ∣ leaf.1)) := by
  induction b generalizing m with
  | zero =>
    simp [specialLeaves] at hmem
  | succ k ih =>
    simp only [specialLeaves, List.mem_append] at hmem
    rcases hmem with hl | hr
    · have ⟨h1, h2, h3, h4, h5⟩ := ih m hm hmy hl
      refine ⟨by omega, h2, h3, h4, ?_⟩
      intro i hi hnd
      exact h5 i (by omega) hnd
    · by_cases hle : p k * m ≤ y
      · simp only [hle, ↓reduceIte] at hr
        have ⟨h1, h2, h3, h4, h5⟩ := ih (p k * m)
          (by have hpk := (hp.prime k).1; have hmul := Nat.mul_le_mul hpk hm; omega) hle hr
        refine ⟨by omega, Nat.dvd_trans ⟨p k, by rw [Nat.mul_comm]⟩ h2, h3, h4, ?_⟩
        intro i hi hnd
        have hnd' : ¬ (p i ∣ p k * m) := by
          intro hdvd
          rcases prime_dvd_mul (hp.prime i) hdvd with ha | hb
          · have hne : p i ≠ p k := Nat.ne_of_gt (hp.lt_of_lt (by omega))
            exact prime_coprime_ne (hp.prime i) (hp.prime k) hne ha
          · exact hnd hb
        exact h5 i (by omega) hnd'
      · simp only [hle, ↓reduceIte, List.mem_singleton] at hr
        subst hr
        refine ⟨by omega, Nat.dvd_refl m, hmy, ?_, ?_⟩
        · dsimp only; omega
        · intro i _ hnd; exact hnd

private theorem specialLeaves_nodup_aux (p : Nat → Nat) (hp : SortedPrimes p) (y b m : Nat)
    (hm : m ≥ 1) (hmy : m ≤ y)
    (hmin : ∀ i : Nat, i < b → ¬ (p i ∣ m)) :
    (specialLeaves p y b m).Nodup := by
  induction b generalizing m with
  | zero =>
    simp [specialLeaves]
  | succ k ih =>
    simp only [specialLeaves]
    have hnd_l : (specialLeaves p y k m).Nodup :=
      ih m hm hmy (fun i hi => hmin i (by omega))
    by_cases hle : p k * m ≤ y
    · simp only [hle, ↓reduceIte]
      have hmin_r : ∀ i : Nat, i < k → ¬ (p i ∣ p k * m) := by
        intro i hi hdvd
        rcases prime_dvd_mul (hp.prime i) hdvd with h1 | h2
        · exact prime_coprime_ne (hp.prime i) (hp.prime k) (Nat.ne_of_lt (hp.lt_of_lt hi)) h1
        · exact hmin i (by omega) h2
      have hpm_pos : p k * m ≥ 1 := by
        have hpk := (hp.prime k).1; have hmul := Nat.mul_le_mul hpk hm; omega
      have hnd_r : (specialLeaves p y k (p k * m)).Nodup :=
        ih (p k * m) hpm_pos hle hmin_r
      apply List.nodup_append.mpr
      refine ⟨hnd_l, hnd_r, ?_⟩
      intro a ha b' hb' heq
      subst heq
      have hno := (specialLeaves_mem_props p hp y k m hm hmy a ha).2.2.2.2 k (Nat.le_refl k) (hmin k (by omega))
      have hdvd := (specialLeaves_mem_props p hp y k (p k * m) hpm_pos hle a hb').2.1
      exact hno (Nat.dvd_trans ⟨m, rfl⟩ hdvd)
    · simp only [hle, ↓reduceIte]
      apply List.nodup_append.mpr
      refine ⟨hnd_l, by simp [List.Nodup], ?_⟩
      intro a ha b' hb' heq
      rw [List.mem_singleton] at hb'
      subst hb' heq
      have hlt := (specialLeaves_mem_props p hp y k m hm hmy (m, k) ha).1
      omega

theorem special_nodup (p : Nat → Nat) (hp : SortedPrimes p) (y a : Nat) (hy : y ≥ 1) :
    (specialLeaves p y a 1).Nodup :=
  specialLeaves_nodup_aux p hp y a 1 (Nat.le_refl 1) hy (fun i _ hdvd => by
    have := Nat.eq_one_of_dvd_one hdvd
    have := (hp.prime i).1
    omega)

inductive LeafClass where
  | S1
  | Trivial
  | Easy
  | Hard
  deriving DecidableEq, Repr

def classifyLeaf (p : Nat → Nat) (x c : Nat) (leaf : Nat × Nat) : LeafClass :=
  let m := leaf.1
  let b := leaf.2
  let q := x / (p b * m)
  if b < c then LeafClass.S1
  else if q < p b then LeafClass.Trivial
  else if q < p b * p b then LeafClass.Easy
  else LeafClass.Hard

def isS1 (p : Nat → Nat) (x c : Nat) (leaf : Nat × Nat) : Bool :=
  classifyLeaf p x c leaf == LeafClass.S1

def isTrivial (p : Nat → Nat) (x c : Nat) (leaf : Nat × Nat) : Bool :=
  classifyLeaf p x c leaf == LeafClass.Trivial

def isEasy (p : Nat → Nat) (x c : Nat) (leaf : Nat × Nat) : Bool :=
  classifyLeaf p x c leaf == LeafClass.Easy

def isHard (p : Nat → Nat) (x c : Nat) (leaf : Nat × Nat) : Bool :=
  classifyLeaf p x c leaf == LeafClass.Hard

theorem leaf_partition (p : Nat → Nat) (x c : Nat) (leaf : Nat × Nat) :
    (isS1 p x c leaf = true ∨ isTrivial p x c leaf = true ∨
     isEasy p x c leaf = true ∨ isHard p x c leaf = true) ∧
    ¬ (isS1 p x c leaf = true ∧ isTrivial p x c leaf = true) ∧
    ¬ (isS1 p x c leaf = true ∧ isEasy p x c leaf = true) ∧
    ¬ (isS1 p x c leaf = true ∧ isHard p x c leaf = true) ∧
    ¬ (isTrivial p x c leaf = true ∧ isEasy p x c leaf = true) ∧
    ¬ (isTrivial p x c leaf = true ∧ isHard p x c leaf = true) ∧
    ¬ (isEasy p x c leaf = true ∧ isHard p x c leaf = true) := by
  unfold isS1 isTrivial isEasy isHard
  cases classifyLeaf p x c leaf <;> simp

theorem sumLeaves_partition (p : Nat → Nat) (x c : Nat) (leaves : List (Nat × Nat)) :
    sumLeaves p x leaves =
      sumLeaves p x (leaves.filter (isS1 p x c)) +
      sumLeaves p x (leaves.filter (isTrivial p x c)) +
      sumLeaves p x (leaves.filter (isEasy p x c)) +
      sumLeaves p x (leaves.filter (isHard p x c)) := by
  induction leaves with
  | nil => simp [sumLeaves]
  | cons l ls ih =>
    simp only [List.filter_cons, sumLeaves]
    cases hc : classifyLeaf p x c l
    · simp only [isS1, isTrivial, isEasy, isHard, hc, beq_self_eq_true, reduceCtorEq,
        beq_iff_eq, ↓reduceIte, sumLeaves]
      rw [ih]; omega
    · simp only [isS1, isTrivial, isEasy, isHard, hc, beq_self_eq_true, reduceCtorEq,
        beq_iff_eq, ↓reduceIte, sumLeaves]
      rw [ih]; omega
    · simp only [isS1, isTrivial, isEasy, isHard, hc, beq_self_eq_true, reduceCtorEq,
        beq_iff_eq, ↓reduceIte, sumLeaves]
      rw [ih]; omega
    · simp only [isS1, isTrivial, isEasy, isHard, hc, beq_self_eq_true, reduceCtorEq,
        beq_iff_eq, ↓reduceIte, sumLeaves]
      rw [ih]; omega

theorem dr_easy_leaf_eval (p : Nat → Nat) (hp : SortedPrimes p) (x b m : Nat)
    (hlo : p b ≤ x / (p b * m)) (hhi : x / (p b * m) < p b * p b) :
    evalLeaf p x (m, b) = -mu m * ((primeCount (x / (p b * m)) - b + 1 : Nat) : Int) := by
  unfold evalLeaf
  dsimp only
  have hqpos : x / (p b * m) ≥ 1 := by
    have := (hp.prime b).1; omega
  have hleg := legendre_pi p hp (x / (p b * m)) b hqpos
    (fun i hi => Nat.le_trans (Nat.le_of_lt (hp.lt_of_lt hi)) hlo) hhi
  have hb_le : b ≤ primeCount (x / (p b * m)) := by
    cases b with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hk : p k ≤ x / (p (k + 1) * m) := Nat.le_trans (Nat.le_of_lt (hp.strictMono k)) hlo
      have := (hp.primeCount_ge_iff (x / (p (k + 1) * m)) k).mpr hk
      omega
  have hphi_eq : phi p (x / (p b * m)) b = primeCount (x / (p b * m)) - b + 1 := by
    have h1 := phi_pos p hp (x / (p b * m)) b hqpos
    omega
  rw [hphi_eq]

theorem dr_trivial_leaf_eval (p : Nat → Nat) (hp : SortedPrimes p) (x b m : Nat)
    (hlo : 1 ≤ x / (p b * m)) (hhi : x / (p b * m) < p b) :
    evalLeaf p x (m, b) = -mu m := by
  unfold evalLeaf
  dsimp only
  have hphi1 : phi p (x / (p b * m)) b = 1 := by
    apply countFilter_eq_one_of_unique _ (x / (p b * m)) 1 (Nat.le_refl 1) hlo
    intro k hk1 hk2
    constructor
    · intro hC
      by_cases heq : k = 1
      · exact heq
      · exfalso
        have hk2' : k ≥ 2 := by omega
        have hlge := (coprimeFirst_lpf_ge p hp b k hk2').mp hC
        have ⟨_, hldvd, _⟩ := lpf_spec hk2'
        have hlle := Nat.le_of_dvd (by omega) hldvd
        omega
    · intro heq; subst heq; exact coprimeFirst_one p hp b
  rw [hphi1]
  simp

theorem pure_prime_S2_322 (m : Nat)
    (hle : m ≤ 322) (hpos : m ≥ 1) (hsf : mu m ≠ 0)
    (hlpf : m = 1 ∨ lpf m ≥ 17) :
    m = 1 ∨ IsPrime m := by
  rcases hlpf with h1 | h17
  · exact Or.inl h1
  · by_cases hm1 : m = 1
    · exact Or.inl hm1
    · right
      have hm2 : m ≥ 2 := by omega
      have ⟨hqpr, hqdvd, hqmin⟩ := lpf_spec hm2
      let q := lpf m
      let r := m / q
      have hmul : q * r = m := Nat.mul_div_cancel' hqdvd
      have hrpos : r ≥ 1 := Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) (by have := hqpr.1; omega)
      by_cases hr1 : r = 1
      · rw [hr1, Nat.mul_one] at hmul
        rw [← hmul]; exact hqpr
      · exfalso
        have hr2 : r ≥ 2 := by omega
        have hndvd : ¬ (r % q = 0) := by
          intro h0
          apply hsf
          conv => lhs; unfold mu
          simp only [show ¬ (m = 0) by omega, show ¬ (m = 1) by omega, ↓reduceIte]
          change (if r % q = 0 then (0 : Int) else -mu r) = 0
          simp [h0]
        have ⟨hrpr, hrdvd, _⟩ := lpf_spec hr2
        have hq2_ge : q ≤ lpf r := hqmin (lpf r) hrpr.1 (Nat.dvd_trans hrdvd (Nat.div_dvd_of_dvd hqdvd))
        have hq2_ne : lpf r ≠ q := by
          intro heq
          apply hndvd
          rw [← heq]
          exact Nat.mod_eq_zero_of_dvd hrdvd
        have hq2_ge19 : lpf r ≥ 19 := by
          by_cases h18 : lpf r = 18
          · exfalso
            have := hrpr.2 2 (by rw [h18]; decide)
            omega
          · omega
        have hr_ge19 : r ≥ 19 := Nat.le_trans hq2_ge19 (Nat.le_of_dvd (by omega) hrdvd)
        have hprod : 17 * 19 ≤ q * r := Nat.mul_le_mul h17 hr_ge19
        omega

theorem S2_semiprimes_lpf13_le_322 :
    (13 * 17 = 221 ∧ 221 ≤ 322) ∧
    (13 * 19 = 247 ∧ 247 ≤ 322) ∧
    (13 * 23 = 299 ∧ 299 ≤ 322) ∧
    (13 * 29 = 377 ∧ 377 > 322) ∧
    (17 * 19 = 323 ∧ 323 > 322) := by
  decide

private def checkWheel30 : Nat → Bool
  | 0 => true
  | n + 1 =>
    (n % 2 == 0 || n % 3 == 0 || n % 5 == 0 ||
     n == 1 || n == 7 || n == 11 || n == 13 ||
     n == 17 || n == 19 || n == 23 || n == 29) && checkWheel30 n

private theorem checkWheel30_sound (k r : Nat) (hk : checkWheel30 k = true) (hr : r < k) :
    (r % 2 == 0 || r % 3 == 0 || r % 5 == 0 ||
     r == 1 || r == 7 || r == 11 || r == 13 ||
     r == 17 || r == 19 || r == 23 || r == 29) = true := by
  induction k with
  | zero => omega
  | succ m ih =>
    unfold checkWheel30 at hk
    simp only [Bool.and_eq_true] at hk
    by_cases hm : r = m
    · subst hm; exact hk.1
    · exact ih hk.2 (by omega)

private theorem checkWheel30_30 : checkWheel30 30 = true := by decide

theorem prime_gt_5_wheel30 (q : Nat) (hq : IsPrime q) (hgt : q > 5) :
    q % 30 = 1 ∨ q % 30 = 7 ∨ q % 30 = 11 ∨ q % 30 = 13 ∨
    q % 30 = 17 ∨ q % 30 = 19 ∨ q % 30 = 23 ∨ q % 30 = 29 := by
  have h2 : q % 2 ≠ 0 := by
    intro h0
    have := hq.2 2 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 : q % 3 ≠ 0 := by
    intro h0
    have := hq.2 3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h5 : q % 5 ≠ 0 := by
    intro h0
    have := hq.2 5 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hm2 : q % 30 % 2 = q % 2 := Nat.mod_mod_of_dvd q (by decide)
  have hm3 : q % 30 % 3 = q % 3 := Nat.mod_mod_of_dvd q (by decide)
  have hm5 : q % 30 % 5 = q % 5 := Nat.mod_mod_of_dvd q (by decide)
  have hlt : q % 30 < 30 := Nat.mod_lt q (by decide)
  rw [← hm2] at h2
  rw [← hm3] at h3
  rw [← hm5] at h5
  have hc := checkWheel30_sound 30 (q % 30) checkWheel30_30 hlt
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  omega

theorem prime_gt_7_wheel210 (q : Nat) (hq : IsPrime q) (hgt : q > 7) :
    q % 2 ≠ 0 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧ q % 7 ≠ 0 ∧ Nat.gcd (q % 210) 210 = 1 := by
  have h2 : q % 2 ≠ 0 := by intro h0; have := hq.2 2 (Nat.dvd_of_mod_eq_zero h0); omega
  have h3 : q % 3 ≠ 0 := by intro h0; have := hq.2 3 (Nat.dvd_of_mod_eq_zero h0); omega
  have h5 : q % 5 ≠ 0 := by intro h0; have := hq.2 5 (Nat.dvd_of_mod_eq_zero h0); omega
  have h7 : q % 7 ≠ 0 := by intro h0; have := hq.2 7 (Nat.dvd_of_mod_eq_zero h0); omega
  refine ⟨h2, h3, h5, h7, ?_⟩
  have hcop : ∀ r : Nat, r < 210 → r % 2 ≠ 0 → r % 3 ≠ 0 → r % 5 ≠ 0 → r % 7 ≠ 0 →
      Nat.gcd r 210 = 1 := by
    intro r hr r2 r3 r5 r7
    by_cases heq : Nat.gcd r 210 = 1
    · exact heq
    · exfalso
      have hdvd_210 : Nat.gcd r 210 ∣ 210 := Nat.gcd_dvd_right r 210
      have hdvd_r : Nat.gcd r 210 ∣ r := Nat.gcd_dvd_left r 210
      have hg2 : Nat.gcd r 210 ≥ 2 := by
        cases h : Nat.gcd r 210 with
        | zero => simp [h] at hdvd_210
        | succ m =>
          cases m with
          | zero => exact False.elim (heq h)
          | succ j => omega
      have ⟨glpr, gldvd, _⟩ := lpf_spec hg2
      have h210 : lpf (Nat.gcd r 210) ∣ 2 * (3 * (5 * 7)) := by
        exact Nat.dvd_trans gldvd hdvd_210
      have hgr : lpf (Nat.gcd r 210) ∣ r := Nat.dvd_trans gldvd hdvd_r
      rcases prime_dvd_mul glpr h210 with h_2 | h_rest
      · have heq' := prime_dvd_prime_eq glpr isPrime_2 h_2; rw [heq'] at hgr; exact r2 (Nat.mod_eq_zero_of_dvd hgr)
      · rcases prime_dvd_mul glpr h_rest with h_3 | h_rest2
        · have heq' := prime_dvd_prime_eq glpr isPrime_3 h_3; rw [heq'] at hgr; exact r3 (Nat.mod_eq_zero_of_dvd hgr)
        · rcases prime_dvd_mul glpr h_rest2 with h_5 | h_7
          · have heq' := prime_dvd_prime_eq glpr isPrime_5 h_5; rw [heq'] at hgr; exact r5 (Nat.mod_eq_zero_of_dvd hgr)
          · have heq' := prime_dvd_prime_eq glpr isPrime_7 h_7; rw [heq'] at hgr; exact r7 (Nat.mod_eq_zero_of_dvd hgr)
  apply hcop (q % 210) (Nat.mod_lt q (by decide)) <;> omega

private theorem coprimeFirst_add_mul (p : Nat → Nat) (c M k m : Nat)
    (hdiv : ∀ i : Nat, i < c → p i ∣ M) :
    coprimeFirst p c (m + k * M) = coprimeFirst p c m := by
  apply Bool.eq_iff_iff.mpr
  rw [coprimeFirst_iff, coprimeFirst_iff]
  constructor
  · intro h i hi hdvd
    exact h i hi (Nat.dvd_add hdvd (Nat.dvd_mul_left_of_dvd (hdiv i hi) k))
  · intro h i hi hdvd
    have h2 : p i ∣ k * M := Nat.dvd_mul_left_of_dvd (hdiv i hi) k
    exact h i hi ((Nat.dvd_add_left h2).mp hdvd)

private theorem coprimeFirst_sub_mod (p : Nat → Nat) (c M m : Nat)
    (hdiv : ∀ i : Nat, i < c → p i ∣ M) (hm : m ≤ M) :
    coprimeFirst p c (M - m) = coprimeFirst p c m := by
  apply Bool.eq_iff_iff.mpr
  rw [coprimeFirst_iff, coprimeFirst_iff]
  constructor
  · intro h i hi hdvd
    have hd : p i ∣ M - m := Nat.dvd_sub (hdiv i hi) hdvd
    exact h i hi hd
  · intro h i hi hdvd
    have hadd : (M - m) + m = M := Nat.sub_add_cancel hm
    have hd : p i ∣ m := (Nat.dvd_add_right hdvd).mp (hadd.symm ▸ hdiv i hi)
    exact h i hi hd

private theorem phi_add_mul (p : Nat → Nat) (c M x : Nat)
    (hdiv : ∀ i : Nat, i < c → p i ∣ M) :
    phi p (x + M) c = phi p x c + phi p M c := by
  induction x with
  | zero =>
    simp [phi_zero]
  | succ k ih =>
    unfold phi
    rw [show k + 1 + M = (k + M) + 1 by omega, countFilter]
    change phi p (k + M) c + _ = _
    rw [ih]
    have hcop : coprimeFirst p c (k + M + 1) = coprimeFirst p c (k + 1) := by
      have := coprimeFirst_add_mul p c M 1 (k + 1) hdiv
      rw [Nat.one_mul] at this
      rw [show k + M + 1 = k + 1 + M by omega]
      exact this
    rw [hcop]
    unfold phi
    rw [countFilter]
    omega

theorem phi_periodic (p : Nat → Nat) (x c M : Nat)
    (_hM : M > 0) (hdiv : ∀ i : Nat, i < c → p i ∣ M) :
    phi p x c = (x / M) * phi p M c + phi p (x % M) c := by
  have hq : ∀ q r : Nat, phi p (r + q * M) c = q * phi p M c + phi p r c := by
    intro q r
    induction q with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, phi_add_mul p c M _ hdiv, ih, Nat.succ_mul]
      omega
  have hx : x = x % M + (x / M) * M := by
    have := Nat.div_add_mod x M
    rw [Nat.mul_comm] at this
    omega
  conv => lhs; rw [hx]
  exact hq (x / M) (x % M)

private theorem phi_2_2 (p : Nat → Nat) (hp : SortedPrimes p) : phi p 2 1 = 1 := by
  rw [phi, countFilter, countFilter, countFilter]
  simp [coprimeFirst, hp.p0_eq_2]

private theorem phi_6_2 (p : Nat → Nat) (hp : SortedPrimes p) : phi p 6 2 = 2 := by
  have h1 : phi p 6 1 = 3 := by
    have := phi_periodic p 6 1 2 (by decide) (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; rw [hp.p0_eq_2]; decide)
    rw [this, phi_2_2 p hp]
    simp [phi_zero]
  have h2 : phi p 2 1 = 1 := phi_2_2 p hp
  have hrec := legendre_recurrence p hp 6 1
  rw [hp.p1_eq_3, show (6 : Nat) / 3 = 2 by decide, h1, h2] at hrec
  change phi p 6 2 + 1 = 3 at hrec
  omega

private theorem phi_30_3 (p : Nat → Nat) (hp : SortedPrimes p) : phi p 30 3 = 8 := by
  have hdiv2 : ∀ i : Nat, i < 2 → p i ∣ 6 := fun i hi => by
    by_cases h0 : i = 0
    · subst h0; rw [hp.p0_eq_2]; decide
    · have h1 : i = 1 := by omega
      subst h1; rw [hp.p1_eq_3]; decide
  have h30_2 : phi p 30 2 = 10 := by
    rw [phi_periodic p 30 2 6 (by decide) hdiv2, phi_6_2 p hp]
    simp [phi_zero]
  have hrec := legendre_recurrence p hp 30 2
  rw [hp.p2_eq_5, show (30 : Nat) / 5 = 6 by decide, h30_2, phi_6_2 p hp] at hrec
  change phi p 30 3 + 2 = 10 at hrec
  omega

private theorem phi_210_4 (p : Nat → Nat) (hp : SortedPrimes p) : phi p 210 4 = 48 := by
  have hdiv3 : ∀ i : Nat, i < 3 → p i ∣ 30 := fun i hi => by
    by_cases h0 : i = 0
    · subst h0; rw [hp.p0_eq_2]; decide
    · by_cases h1 : i = 1
      · subst h1; rw [hp.p1_eq_3]; decide
      · have h2 : i = 2 := by omega
        subst h2; rw [hp.p2_eq_5]; decide
  have h210_3 : phi p 210 3 = 56 := by
    rw [phi_periodic p 210 3 30 (by decide) hdiv3, phi_30_3 p hp]
    simp [phi_zero]
  have hrec := legendre_recurrence p hp 210 3
  rw [hp.p3_eq_7, show (210 : Nat) / 7 = 30 by decide, h210_3, phi_30_3 p hp] at hrec
  change phi p 210 4 + 8 = 56 at hrec
  omega

private theorem phi_2310_5 (p : Nat → Nat) (hp : SortedPrimes p) : phi p 2310 5 = 480 := by
  have hdiv4 : ∀ i : Nat, i < 4 → p i ∣ 210 := fun i hi => by
    by_cases h0 : i = 0
    · subst h0; rw [hp.p0_eq_2]; decide
    · by_cases h1 : i = 1
      · subst h1; rw [hp.p1_eq_3]; decide
      · by_cases h2 : i = 2
        · subst h2; rw [hp.p2_eq_5]; decide
        · have h3 : i = 3 := by omega
          subst h3; rw [hp.p3_eq_7]; decide
  have h2310_4 : phi p 2310 4 = 528 := by
    rw [phi_periodic p 2310 4 210 (by decide) hdiv4, phi_210_4 p hp]
    simp [phi_zero]
  have hrec := legendre_recurrence p hp 2310 4
  rw [hp.p4_eq_11, show (2310 : Nat) / 11 = 210 by decide, h2310_4, phi_210_4 p hp] at hrec
  change phi p 2310 5 + 48 = 528 at hrec
  omega

theorem phi3_eq_wheel30 (p : Nat → Nat) (hp : SortedPrimes p) (x : Nat) :
    phi p x 3 = (x / 30) * 8 + phi p (x % 30) 3 := by
  have hdiv3 : ∀ i : Nat, i < 3 → p i ∣ 30 := fun i hi => by
    by_cases h0 : i = 0
    · subst h0; rw [hp.p0_eq_2]; decide
    · by_cases h1 : i = 1
      · subst h1; rw [hp.p1_eq_3]; decide
      · have h2 : i = 2 := by omega
        subst h2; rw [hp.p2_eq_5]; decide
  rw [phi_periodic p x 3 30 (by decide) hdiv3, phi_30_3 p hp]

theorem phi4_eq_wheel210 (p : Nat → Nat) (hp : SortedPrimes p) (x : Nat) :
    phi p x 4 = (x / 210) * 48 + phi p (x % 210) 4 := by
  have hdiv4 : ∀ i : Nat, i < 4 → p i ∣ 210 := fun i hi => by
    by_cases h0 : i = 0
    · subst h0; rw [hp.p0_eq_2]; decide
    · by_cases h1 : i = 1
      · subst h1; rw [hp.p1_eq_3]; decide
      · by_cases h2 : i = 2
        · subst h2; rw [hp.p2_eq_5]; decide
        · have h3 : i = 3 := by omega
          subst h3; rw [hp.p3_eq_7]; decide
  rw [phi_periodic p x 4 210 (by decide) hdiv4, phi_210_4 p hp]

theorem phi5_eq_wheel2310 (p : Nat → Nat) (hp : SortedPrimes p) (x : Nat) :
    phi p x 5 = (x / 2310) * 480 + phi p (x % 2310) 5 := by
  have hdiv5 : ∀ i : Nat, i < 5 → p i ∣ 2310 := fun i hi => by
    by_cases h0 : i = 0
    · subst h0; rw [hp.p0_eq_2]; decide
    · by_cases h1 : i = 1
      · subst h1; rw [hp.p1_eq_3]; decide
      · by_cases h2 : i = 2
        · subst h2; rw [hp.p2_eq_5]; decide
        · by_cases h3 : i = 3
          · subst h3; rw [hp.p3_eq_7]; decide
          · have h4 : i = 4 := by omega
            subst h4; rw [hp.p4_eq_11]; decide
  rw [phi_periodic p x 5 2310 (by decide) hdiv5, phi_2310_5 p hp]

theorem phi_symmetry (p : Nat → Nat) (M c r : Nat)
    (hc : c ≥ 1) (hdiv : ∀ i : Nat, i < c → p i ∣ M) (hr : r < M) :
    phi p (M - 1 - r) c + phi p r c = phi p M c := by
  induction r with
  | zero =>
    rw [phi_zero, Nat.add_zero, Nat.sub_zero]
    have hM_pos : M ≥ 1 := by omega
    have hM_eq : M = (M - 1) + 1 := by omega
    conv => rhs; unfold phi; rw [hM_eq, countFilter, ← hM_eq]
    have hM_not : coprimeFirst p c M = false := by
      cases hC : coprimeFirst p c M
      · rfl
      · exfalso
        exact (coprimeFirst_iff p c M).mp hC 0 (by omega) (hdiv 0 (by omega))
    rw [hM_not]; simp [phi]
  | succ k ih =>
    have hih := ih (by omega)
    have hstep1 : M - 1 - k = (M - 1 - (k + 1)) + 1 := by omega
    have hphi1 : phi p (M - 1 - k) c =
        phi p (M - 1 - (k + 1)) c + if coprimeFirst p c (M - 1 - k) then 1 else 0 := by
      unfold phi
      rw [hstep1, countFilter, ← hstep1]
    have hphi2 : phi p (k + 1) c =
        phi p k c + if coprimeFirst p c (k + 1) then 1 else 0 := by
      unfold phi; rw [countFilter]
    have hsym : coprimeFirst p c (M - 1 - k) = coprimeFirst p c (k + 1) := by
      have := coprimeFirst_sub_mod p c M (k + 1) hdiv (by omega)
      rw [show M - (k + 1) = M - 1 - k by omega] at this
      exact this
    rw [hphi1, hsym] at hih
    rw [hphi2]
    omega

theorem phi_symmetry_c2 (p : Nat → Nat) (hp : SortedPrimes p) (M r : Nat)
    (h2 : 2 ∣ M) (h3 : 3 ∣ M) (hr : r < M) :
    phi p (M - 1 - r) 2 + phi p r 2 = phi p M 2 :=
  phi_symmetry p M 2 r (by decide) (fun i hi => by
    by_cases h0 : i = 0
    · subst h0; rw [hp.p0_eq_2]; exact h2
    · have h1 : i = 1 := by omega
      subst h1; rw [hp.p1_eq_3]; exact h3) hr

def recip (k d : Nat) : Nat :=
  (2 ^ k + d - 1) / d

def MAGIC_30 : Nat := 143165577
def MAGIC_2310 : Nat := 14874346

private theorem recip_mul_ge (k d : Nat) (hd : d > 0) : 2 ^ k ≤ recip k d * d := by
  unfold recip
  have h1 := Nat.div_add_mod (2 ^ k + d - 1) d
  have h2 := Nat.mod_lt (2 ^ k + d - 1) hd
  rw [Nat.mul_comm] at h1
  omega

private theorem recip_err_lt (k d : Nat) (hd : d > 0) : recip k d * d - 2 ^ k < d := by
  unfold recip
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  have h1 := Nat.div_add_mod (2 ^ k + d - 1) d
  rw [Nat.mul_comm] at h1
  omega

theorem fast_div_exact_general (k d x : Nat) (hd : d > 0)
    (he : x * (recip k d * d - 2 ^ k) < (d - x % d) * 2 ^ k) :
    (x * recip k d) / 2 ^ k = x / d := by
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  have hge : 2 ^ k ≤ recip k d * d := recip_mul_ge k d hd
  have hrd : recip k d * d = 2 ^ k + (recip k d * d - 2 ^ k) := (Nat.add_sub_of_le hge).symm
  have hq : x = (x / d) * d + x % d := by
    have := Nat.div_add_mod x d; rw [Nat.mul_comm] at this; omega
  have hrem_lt : x % d < d := Nat.mod_lt x hd
  have hlo : (x / d) * 2 ^ k ≤ x * recip k d := by
    have hmul : (x / d) * 2 ^ k * d ≤ x * recip k d * d := by
      calc (x / d) * 2 ^ k * d
          = (x / d) * d * 2 ^ k := by rw [Nat.mul_right_comm]
        _ ≤ x * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
        _ ≤ x * (recip k d * d) := Nat.mul_le_mul_left x hge
        _ = x * recip k d * d := (Nat.mul_assoc _ _ _).symm
    exact Nat.le_of_mul_le_mul_right hmul hd
  have hhi : x * recip k d < (x / d + 1) * 2 ^ k := by
    have hmul : x * recip k d * d < (x / d + 1) * 2 ^ k * d := by
      calc x * recip k d * d
          = x * (recip k d * d) := Nat.mul_assoc _ _ _
        _ = x * (2 ^ k + (recip k d * d - 2 ^ k)) := by congr 1
        _ = x * 2 ^ k + x * (recip k d * d - 2 ^ k) := Nat.mul_add _ _ _
        _ < x * 2 ^ k + (d - x % d) * 2 ^ k := by omega
        _ = (x + (d - x % d)) * 2 ^ k := (Nat.add_mul _ _ _).symm
        _ = ((x / d + 1) * d) * 2 ^ k := by
            congr 1
            rw [Nat.add_mul, Nat.one_mul]
            omega
        _ = (x / d + 1) * 2 ^ k * d := by rw [Nat.mul_right_comm]
    exact Nat.lt_of_mul_lt_mul_right hmul
  rw [Nat.div_eq_iff hpow]
  refine ⟨hlo, ?_⟩
  rw [Nat.add_mul, Nat.one_mul] at hhi
  omega

theorem fast_div_sufficient (k d x : Nat) (hd : d > 0) (hx : x * (d - 1) < 2 ^ k) :
    (x * recip k d) / 2 ^ k = x / d := by
  apply fast_div_exact_general k d x hd
  have herr : recip k d * d - 2 ^ k ≤ d - 1 := by
    have := recip_err_lt k d hd
    omega
  have h1 : x * (recip k d * d - 2 ^ k) ≤ x * (d - 1) := Nat.mul_le_mul_left x herr
  have hrem : x % d < d := Nat.mod_lt x hd
  have h2 : 2 ^ k ≤ (d - x % d) * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem fast_div_k32_cube_root (x p : Nat) (hx : x ≤ 10000000) (hp1 : 1 ≤ p) (hp2 : p ≤ 429) :
    (x * recip 32 p) / 2 ^ 32 = x / p := by
  apply fast_div_sufficient 32 p x (by omega)
  have h := Nat.mul_le_mul hx (show p - 1 ≤ 428 by omega)
  have hb : 10000000 * 428 < 2 ^ 32 := by decide
  omega

theorem fast_div_k32_p3121_counterexample :
    (1388844 * recip 32 3121) / 2 ^ 32 ≠ 1388844 / 3121 := by
  decide

theorem fast_div_k35_sqrt (x p : Nat) (hx : x ≤ 10000000) (hp1 : 1 ≤ p) (hp2 : p ≤ 3162) :
    (x * recip 35 p) / 2 ^ 35 = x / p := by
  apply fast_div_sufficient 35 p x (by omega)
  have h := Nat.mul_le_mul hx (show p - 1 ≤ 3161 by omega)
  have hb : 10000000 * 3161 < 2 ^ 35 := by decide
  omega

private theorem two_pow_40_eq : (2 : Nat) ^ 40 = 1099511627776 := by rfl
private theorem two_pow_35_eq : (2 : Nat) ^ 35 = 34359738368 := by rfl

private def checkK40Tree (depth lo : Nat) : Bool :=
  match depth with
  | 0 => (90 * lo - 1) * (((1099511627776 + lo - 1) / lo) * lo - 1099511627776) < 1099511627776
  | d + 1 => checkK40Tree d lo && checkK40Tree d (lo + 2 ^ d)

private theorem checkK40Tree_sound (depth lo p : Nat)
    (hcheck : checkK40Tree depth lo = true) (hlo : lo ≤ p) (hhi : p < lo + 2 ^ depth) :
    (90 * p - 1) * (recip 40 p * p - 2 ^ 40) < 2 ^ 40 := by
  induction depth generalizing lo with
  | zero =>
    have heq : p = lo := by simp at hhi; omega
    subst heq
    unfold checkK40Tree at hcheck
    simp only [decide_eq_true_eq] at hcheck
    unfold recip
    rw [two_pow_40_eq]
    exact hcheck
  | succ d ih =>
    unfold checkK40Tree at hcheck
    simp only [Bool.and_eq_true] at hcheck
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
      rw [Nat.pow_succ, Nat.mul_two]
    by_cases hmid : p < lo + 2 ^ d
    · exact ih lo hcheck.1 hlo hmid
    · exact ih (lo + 2 ^ d) hcheck.2 (by omega) (by omega)

private theorem k40_t0 : checkK40Tree 9 109952 = true := by decide
private theorem k40_t1 : checkK40Tree 8 110464 = true := by decide
private theorem k40_t2 : checkK40Tree 7 110720 = true := by decide
private theorem k40_t3 : checkK40Tree 5 110848 = true := by decide
private theorem k40_t4 : checkK40Tree 3 110880 = true := by decide

private theorem k40_tail_ok (p : Nat) (hlo : 109952 ≤ p) (hhi : p ≤ 110887) :
    (90 * p - 1) * (recip 40 p * p - 2 ^ 40) < 2 ^ 40 := by
  by_cases h0 : p < 110464
  · exact checkK40Tree_sound 9 109952 p k40_t0 hlo (by simp; omega)
  · by_cases h1 : p < 110720
    · exact checkK40Tree_sound 8 110464 p k40_t1 (by omega) (by simp; omega)
    · by_cases h2 : p < 110848
      · exact checkK40Tree_sound 7 110720 p k40_t2 (by omega) (by simp; omega)
      · by_cases h3 : p < 110880
        · exact checkK40Tree_sound 5 110848 p k40_t3 (by omega) (by simp; omega)
        · exact checkK40Tree_sound 3 110880 p k40_t4 (by omega) (by simp; omega)

theorem fast_div_k40_all_p (x p : Nat) (hx : x ≤ 10000000) (hp1 : 1 ≤ p) (hp2 : p ≤ 110887) :
    (x * recip 40 p) / 2 ^ 40 = x / p := by
  by_cases hsmall : p ≤ 109951
  · apply fast_div_sufficient 40 p x (by omega)
    have h := Nat.mul_le_mul hx (show p - 1 ≤ 109950 by omega)
    have hb : 10000000 * 109950 < 2 ^ 40 := by decide
    omega
  · apply fast_div_exact_general 40 p x (by omega)
    by_cases hlast : x % p = p - 1
    · have hq_le : x / p ≤ 89 := by
        have h1 : p * (x / p) + x % p = x := Nat.div_add_mod x p
        have h2 : 90 * 109952 ≤ 90 * p := Nat.mul_le_mul_left 90 (by omega)
        by_cases hc : x / p ≤ 89
        · exact hc
        · exfalso
          have h3 : 90 ≤ x / p := by omega
          have h4 : p * 90 ≤ p * (x / p) := Nat.mul_le_mul_left p h3
          rw [Nat.mul_comm p 90] at h4
          omega
      have hxmax : x ≤ 90 * p - 1 := by
        have h1 : p * (x / p) + x % p = x := Nat.div_add_mod x p
        have h2 : p * (x / p) ≤ p * 89 := Nat.mul_le_mul_left p hq_le
        rw [Nat.mul_comm p 89] at h2
        omega
      have h1 := Nat.mul_le_mul_right (recip 40 p * p - 2 ^ 40) hxmax
      have h2 := k40_tail_ok p (by omega) hp2
      omega
    · have herr : recip 40 p * p - 2 ^ 40 ≤ p - 1 := by
        have := recip_err_lt 40 p (by omega)
        omega
      have hrem : x % p < p := Nat.mod_lt x (by omega)
      have hgap : 2 ≤ p - x % p := by omega
      have h1 : x * (recip 40 p * p - 2 ^ 40) ≤ 10000000 * 110886 :=
        Nat.mul_le_mul hx (by omega)
      have h2 : 10000000 * 110886 < 2 * 2 ^ 40 := by decide
      have h3 : 2 * 2 ^ 40 ≤ (p - x % p) * 2 ^ 40 := Nat.mul_le_mul_right _ hgap
      omega

theorem fast_div_k40_signed (x p : Nat) (hx : x ≤ 10000000) (hp1 : 2 ≤ p) (hp2 : p ≤ 110887) :
    x * recip 40 p < 2 ^ 63 ∧ (x * recip 40 p) / 2 ^ 40 = x / p := by
  refine ⟨?_, fast_div_k40_all_p x p hx (by omega) hp2⟩
  have hrec_le : recip 40 p ≤ recip 40 2 := by
    have hp_pos : p > 0 := by omega
    have hr2 : recip 40 2 = 2 ^ 39 := by decide
    rw [hr2]
    unfold recip
    have : 2 ^ 40 = 2 * 2 ^ 39 := by decide
    rw [Nat.div_le_iff_le_mul hp_pos]
    have : 2 ^ 39 * 2 ≤ 2 ^ 39 * p := Nat.mul_le_mul_left _ hp1
    omega
  have h1 := Nat.mul_le_mul hx hrec_le
  have hb : 10000000 * recip 40 2 < 2 ^ 63 := by decide
  omega

theorem div30_magic_exact (x : Nat) (hx : x ≤ 10000000) :
    (x * MAGIC_30) / 2 ^ 32 = x / 30 := by
  have heq : MAGIC_30 = recip 32 30 := by decide
  rw [heq]
  apply fast_div_sufficient 32 30 x (by decide)
  have h := Nat.mul_le_mul_right 29 hx
  have hb : 10000000 * 29 < 2 ^ 32 := by decide
  omega

theorem div2310_magic_exact (x : Nat) (hx : x ≤ 10000000) :
    (x * MAGIC_2310) / 2 ^ 35 = x / 2310 := by
  have heq : MAGIC_2310 = recip 35 2310 := by
    unfold MAGIC_2310 recip
    rw [two_pow_35_eq]
  rw [heq]
  apply fast_div_sufficient 35 2310 x (by decide)
  have h := Nat.mul_le_mul_right 2309 hx
  have hb : 10000000 * 2309 < 2 ^ 35 := by
    rw [two_pow_35_eq]; decide
  exact Nat.lt_of_le_of_lt h hb

def wasmCost (hostBase pageCost pages computeNs : Nat) : Nat :=
  hostBase + pageCost * pages + computeNs

theorem one_page_sublinear_dominates_sieve
    (hostBase pageCost sievePages sublinearCompute sieveCompute : Nat)
    (hpages : sievePages ≥ 2)
    (hcost : sublinearCompute < pageCost * (sievePages - 1) + sieveCompute) :
    wasmCost hostBase pageCost 1 sublinearCompute <
    wasmCost hostBase pageCost sievePages sieveCompute := by
  unfold wasmCost
  have hsplit : pageCost * sievePages = pageCost * 1 + pageCost * (sievePages - 1) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  rw [hsplit]
  omega

#print axioms isPrimeB_iff_IsPrime
#print axioms phi_zero
#print axioms count_multiples_coprime
#print axioms legendre_recurrence
#print axioms legendre_pi
#print axioms omega_ge_of_min_factor
#print axioms P_ge_three_eq_zero
#print axioms meissel_lehmer_pi
#print axioms P2_closed_form
#print axioms phiExpand_eq_phi
#print axioms phiMuSum_eq_phi
#print axioms phi_eq_S0_add_special
#print axioms specialTree_eq_sumLeaves
#print axioms special_nodup
#print axioms leaf_partition
#print axioms sumLeaves_partition
#print axioms dr_easy_leaf_eval
#print axioms dr_trivial_leaf_eval
#print axioms pure_prime_S2_322
#print axioms prime_gt_5_wheel30
#print axioms phi3_eq_wheel30
#print axioms prime_gt_7_wheel210
#print axioms phi4_eq_wheel210
#print axioms phi5_eq_wheel2310
#print axioms phi_symmetry
#print axioms phi_symmetry_c2
#print axioms fast_div_exact_general
#print axioms fast_div_sufficient
#print axioms fast_div_k32_cube_root
#print axioms fast_div_k32_p3121_counterexample
#print axioms fast_div_k35_sqrt
#print axioms fast_div_k40_all_p
#print axioms fast_div_k40_signed
#print axioms div30_magic_exact
#print axioms div2310_magic_exact
#print axioms one_page_sublinear_dominates_sieve

end PrimeCountProof
