import Target
open PowerSeries
open scoped BigOperators

lemma coeff_geom (sign : Int) (step t : Nat) :
    coeff t (tripodGeometric sign step) = if step ∣ t then sign ^ (t / step) else 0 := by
  simp [tripodGeometric]

lemma coeff_X_pow_mul' (p : PowerSeries Int) (n t : Nat) :
    coeff t ((X : PowerSeries Int) ^ n * p) = if n <= t then coeff (t - n) p else 0 := by
  by_cases h : n <= t
  · rw [ite_eq_left h]
    have ht : t = (t - n) + n := (Nat.sub_add_cancel h).symm
    conv_lhs => rw [ht]
    exact coeff_X_pow_mul p n (t - n)
  · rw [ite_eq_right h]
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hx1 : x.1 + x.2 = t := Finset.mem_antidiagonal.mp hx
    have hxlt : x.1 < n := by omega
    have hxpow : coeff x.1 ((X : PowerSeries Int) ^ n) = 0 := by
      simp [coeff_X_pow, Nat.ne_of_lt hxlt]
    exact mul_eq_zero.mpr (Or.inl hxpow)

lemma geom_mul (sign : Int) (step : Nat) (hs : 0 < step) :
    (1 - C sign * (X : PowerSeries Int) ^ step) * tripodGeometric sign step = 1 := by
  ext t
  rw [sub_mul, one_mul, map_sub, coeff_one]
  have hmul : coeff t ((C sign * (X : PowerSeries Int) ^ step) * tripodGeometric sign step) =
      if step <= t then sign * coeff (t - step) (tripodGeometric sign step) else 0 := by
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs <;> simp
  rw [hmul, coeff_geom]
  by_cases ht : t = 0
  · subst ht
    have : Not (step <= 0) := Nat.not_le.mpr hs
    simp [this]
  · rw [ite_eq_right ht]
    by_cases hd : step ∣ t
    · have hle : step <= t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht) hd
      rw [ite_eq_left hd, ite_eq_left hle, coeff_geom]
      have hd' : step ∣ (t - step) := Nat.dvd_sub hd (dvd_refl step)
      rw [ite_eq_left hd']
      have hdiv0 := Nat.div_eq_sub_div hs hle
      have hdiv : (t - step) / step = t / step - 1 := by
        apply Nat.eq_sub_of_add_eq
        omega
      rw [hdiv]
      have hpos : 1 <= t / step := (Nat.one_le_div_iff hs).mpr hle
      have hpow : sign * sign ^ (t / step - 1) = sign ^ (t / step) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hpow, sub_self]
    · rw [ite_eq_right hd]
      by_cases hle : step <= t
      · rw [ite_eq_left hle, coeff_geom]
        have hnd : Not (step ∣ (t - step)) := by
          intro h
          apply hd
          have := Nat.dvd_add h (dvd_refl step)
          rwa [Nat.sub_add_cancel hle] at this
        rw [ite_eq_right hnd]
        simp
      · rw [ite_eq_right hle]
        simp
noncomputable def sideGeom (n : Nat) : PowerSeries Int :=
  ∏ j ∈ Finset.range n, tripodGeometric 1 (j + 1)

noncomputable def sideDen (n : Nat) : PowerSeries Int :=
  ∏ j ∈ Finset.range n, (1 - (X : PowerSeries Int) ^ (j + 1))

lemma side_mul (n : Nat) : sideDen n * sideGeom n = 1 := by
  induction n with
  | zero => simp [sideDen, sideGeom]
  | succ n ih =>
    simp [sideDen, sideGeom, Finset.prod_range_succ]
    -- rearrange
    have hstep : 0 < n + 1 := Nat.succ_pos n
    have hg := geom_mul (1 : Int) (n + 1) hstep
    -- hg : (1 - C 1 * X^(n+1)) * geom = 1
    simp at hg
    calc
      (∏ j ∈ Finset.range n, (1 - (X : PowerSeries Int) ^ (j + 1))) * (1 - (X : PowerSeries Int) ^ (n + 1)) *
        ((∏ j ∈ Finset.range n, tripodGeometric 1 (j + 1)) * tripodGeometric 1 (n + 1))
        = ((∏ j ∈ Finset.range n, (1 - (X : PowerSeries Int) ^ (j + 1))) * (∏ j ∈ Finset.range n, tripodGeometric 1 (j + 1))) *
          ((1 - (X : PowerSeries Int) ^ (n + 1)) * tripodGeometric 1 (n + 1)) := by ring
      _ = 1 := by
        rw [show (∏ j ∈ Finset.range n, (1 - (X : PowerSeries Int) ^ (j + 1))) * (∏ j ∈ Finset.range n, tripodGeometric 1 (j + 1)) = 1 from ih, hg, mul_one]

lemma geom_one_nonneg (step t : Nat) : 0 <= coeff t (tripodGeometric 1 step) := by
  rw [coeff_geom]
  split_ifs <;> simp

lemma coeff_mul_nonneg (f g : PowerSeries Int)
    (hf : forall t, 0 <= coeff t f) (hg : forall t, 0 <= coeff t g) :
    forall t, 0 <= coeff t (f * g) := by
  intro t
  rw [coeff_mul]
  apply Finset.sum_nonneg
  intro p hp
  exact mul_nonneg (hf _) (hg _)

lemma coeff_prod_nonneg {ι : Type} (s : Finset ι) (f : ι -> PowerSeries Int)
    (hf : forall i, i ∈ s -> forall t, 0 <= coeff t (f i)) :
    forall t, 0 <= coeff t (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro t
    simp [coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    intro t
    rw [Finset.prod_insert ha]
    apply coeff_mul_nonneg
    · exact hf a (Finset.mem_insert_self a s)
    · apply ih
      intro i hi
      exact hf i (Finset.mem_insert_of_mem hi)

lemma sideGeom_nonneg (n : Nat) : forall t, 0 <= coeff t (sideGeom n) := by
  apply coeff_prod_nonneg
  intro i hi t
  exact geom_one_nonneg _ _

lemma coeff_X_pow_nonneg (n t : Nat) : 0 <= coeff t ((X : PowerSeries Int) ^ n) := by
  rw [coeff_X_pow]
  split_ifs <;> simp

lemma coeff_sum_nonneg {ι : Type} (s : Finset ι) (f : ι -> PowerSeries Int)
    (hf : forall i, i ∈ s -> forall t, 0 <= coeff t (f i)) :
    forall t, 0 <= coeff t (∑ i ∈ s, f i) := by
  intro t
  rw [map_sum]
  apply Finset.sum_nonneg
  intro i hi
  exact hf i hi t

noncomputable def poch (a : Int) (start len : Nat) : PowerSeries Int :=
  ∏ j ∈ Finset.range len, (1 - C a * (X : PowerSeries Int) ^ (start + j))

noncomputable def qsum (a : Int) (start N : Nat) : PowerSeries Int :=
  ∑ n ∈ Finset.range (N + 1),
    (X : PowerSeries Int) ^ n * sideGeom n * poch a start n

lemma poch_succ (a : Int) (start len : Nat) :
    poch a start (len + 1) = poch a start len * (1 - C a * (X : PowerSeries Int) ^ (start + len)) := by
  simp [poch, Finset.prod_range_succ]

lemma poch_shift (a : Int) (start len : Nat) :
    poch a start (len + 1) = (1 - C a * (X : PowerSeries Int) ^ start) * poch a (start + 1) len := by
  induction len with
  | zero => simp [poch]
  | succ len ih =>
    rw [poch_succ, ih, poch_succ]
    ring_nf

lemma sideDen_succ (n : Nat) :
    sideDen (n + 1) = sideDen n * (1 - (X : PowerSeries Int) ^ (n + 1)) := by
  simp [sideDen, Finset.prod_range_succ]

lemma sideGeom_succ (n : Nat) :
    sideGeom (n + 1) = sideGeom n * tripodGeometric 1 (n + 1) := by
  simp [sideGeom, Finset.prod_range_succ]

lemma sideDen_mul_sideGeom_le (n k : Nat) (h : n <= k) :
    sideDen k * sideGeom n = ∏ j ∈ Finset.range (k - n), (1 - (X : PowerSeries Int) ^ (n + j + 1)) := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := Nat.eq_zero_of_le_zero h
    subst this
    simp [sideDen, sideGeom]
  | succ k ih =>
    by_cases hn : n = k + 1
    · subst hn
      simp [side_mul]
    · have hnk : n <= k := by omega
      rw [sideDen_succ, mul_assoc, mul_comm (1 - (X : PowerSeries Int) ^ (k + 1)), ← mul_assoc, ih n hnk]
      -- product range (k-n) times last factor equals range (k+1-n)
      have hlen : k + 1 - n = (k - n) + 1 := by omega
      rw [hlen, Finset.prod_range_succ]
      congr 1
      congr 1
      congr 1
      omega

lemma qsum_succ (a : Int) (start N : Nat) :
    qsum a start (N + 1) = qsum a start N +
      (X : PowerSeries Int) ^ (N + 1) * sideGeom (N + 1) * poch a start (N + 1) := by
  simp [qsum, Finset.sum_range_succ]

lemma finite_qbinom (a : Int) (start N : Nat) :
    sideDen N * qsum a start N = poch a (start + 1) N := by
  induction N with
  | zero =>
    simp [sideDen, qsum, poch, sideGeom]
  | succ N ih =>
    rw [qsum_succ, mul_add, sideDen_succ]
    have h1 : sideDen N * (1 - (X : PowerSeries Int) ^ (N + 1)) * qsum a start N =
        (1 - (X : PowerSeries Int) ^ (N + 1)) * (sideDen N * qsum a start N) := by ring
    rw [h1, ih]
    have hside : sideDen (N + 1) * sideGeom (N + 1) = 1 := side_mul (N + 1)
    have hterm : sideDen (N + 1) * ((X : PowerSeries Int) ^ (N + 1) * sideGeom (N + 1) * poch a start (N + 1)) =
        (X : PowerSeries Int) ^ (N + 1) * poch a start (N + 1) := by
      calc
        sideDen (N + 1) * ((X : PowerSeries Int) ^ (N + 1) * sideGeom (N + 1) * poch a start (N + 1))
          = (X : PowerSeries Int) ^ (N + 1) * (sideDen (N + 1) * sideGeom (N + 1)) * poch a start (N + 1) := by ring
        _ = (X : PowerSeries Int) ^ (N + 1) * poch a start (N + 1) := by rw [hside, mul_one]
    have hterm2 : sideDen N * (1 - (X : PowerSeries Int) ^ (N + 1)) *
        ((X : PowerSeries Int) ^ (N + 1) * sideGeom (N + 1) * poch a start (N + 1)) =
        (X : PowerSeries Int) ^ (N + 1) * poch a start (N + 1) := by
      rw [← sideDen_succ]
      exact hterm
    rw [hterm2]
    -- goal: (1 - X^(N+1)) * poch a (start+1) N + X^(N+1) * poch a start (N+1) = poch a (start+1) (N+1)
    have hp : poch a start (N + 1) = (1 - C a * (X : PowerSeries Int) ^ start) * poch a (start + 1) N :=
      poch_shift a start N
    rw [hp, poch_succ]
    -- poch a (start+1) (N+1) = poch a (start+1) N * (1 - C a * X^(start+1+N))
    ring_nf

noncomputable def tower (sign : Int) (start len : Nat) : PowerSeries Int :=
  ∏ j ∈ Finset.range len, tripodGeometric sign (start + j)

lemma tower_succ (sign : Int) (start len : Nat) :
    tower sign start (len + 1) = tower sign start len * tripodGeometric sign (start + len) := by
  simp [tower, Finset.prod_range_succ]

lemma tower_prefix (sign : Int) (start len : Nat) :
    tower sign start (len + 1) = tripodGeometric sign start * tower sign (start + 1) len := by
  unfold tower
  rw [Finset.prod_range_succ']
  simp
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  congr 1
  omega

lemma poch_geom_cancel (sign : Int) (start n : Nat) (hs : 0 < start) :
    poch sign start n * (∏ j ∈ Finset.range n, tripodGeometric sign (start + j)) = 1 := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [poch_succ, Finset.prod_range_succ]
    have hg := geom_mul sign (start + n) (by omega)
    calc
      poch sign start n * (1 - C sign * (X : PowerSeries Int) ^ (start + n)) *
          ((∏ j ∈ Finset.range n, tripodGeometric sign (start + j)) * tripodGeometric sign (start + n))
        = (poch sign start n * (∏ j ∈ Finset.range n, tripodGeometric sign (start + j))) *
          ((1 - C sign * (X : PowerSeries Int) ^ (start + n)) * tripodGeometric sign (start + n)) := by ring
      _ = 1 := by rw [ih, hg, mul_one]

lemma tower_shift (sign : Int) (start n len : Nat) :
    tower sign start (n + len) =
      (∏ j ∈ Finset.range n, tripodGeometric sign (start + j)) * tower sign (start + n) len := by
  induction n generalizing len with
  | zero => simp [tower]
  | succ n ih =>
    rw [show n + 1 + len = n + (len + 1) by omega]
    rw [ih (len + 1)]
    rw [tower_prefix sign (start + n) len]
    rw [Finset.prod_range_succ]
    ring_nf

lemma tower_eq_poch_mul (sign : Int) (start n len : Nat) (hs : 0 < start) :
    tower sign (start + n) len = poch sign start n * tower sign start (n + len) := by
  have hshift := tower_shift sign start n len
  have hcancel := poch_geom_cancel sign start n hs
  rw [hshift]
  symm
  calc
    poch sign start n * ((∏ j ∈ Finset.range n, tripodGeometric sign (start + j)) * tower sign (start + n) len)
        = (poch sign start n * (∏ j ∈ Finset.range n, tripodGeometric sign (start + j))) * tower sign (start + n) len := by ring
    _ = tower sign (start + n) len := by rw [hcancel, one_mul]

lemma coeff_mul_high (f g : PowerSeries Int) (d : Nat)
    (hg0 : coeff 0 g = 1)
    (hg : forall t, 0 < t -> t <= d -> coeff t g = 0) :
    coeff d (f * g) = coeff d f := by
  rw [coeff_mul]
  have hmem : (d, 0) ∈ Finset.antidiagonal d := by simp
  rw [Finset.sum_eq_single (d, 0)]
  · simp [hg0]
  · intro p hp hne
    have hpadd : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
    have hp2 : 0 < p.2 := by
      by_contra h
      have : p.2 = 0 := by omega
      apply hne
      ext <;> omega
    have : coeff p.2 g = 0 := hg p.2 hp2 (by omega)
    rw [this, mul_zero]
  · intro h
    exact (h hmem).elim

lemma geom_high_zero (sign : Int) (step t : Nat) (ht : 0 < t) (hlt : t < step) :
    coeff t (tripodGeometric sign step) = 0 := by
  rw [coeff_geom]
  have : Not (step ∣ t) := by
    intro h
    exact (Nat.not_le_of_gt hlt) (Nat.le_of_dvd ht h)
  simp [this]

lemma geom_coeff0 (sign : Int) (step : Nat) : coeff 0 (tripodGeometric sign step) = 1 := by
  rw [coeff_geom]
  simp

lemma coeff_sum {ι : Type} (s : Finset ι) (f : ι -> PowerSeries Int) (d : Nat) :
    coeff d (∑ i ∈ s, f i) = ∑ i ∈ s, coeff d (f i) := by
  simp

lemma sideGeom_eq_prod (sign : Int) (n : Nat) (h : sign = 1) :
    (∏ j ∈ Finset.range n, tripodGeometric sign (j + 1)) = sideGeom n := by
  subst h
  rfl

lemma qsum_eq (a : Int) (start N : Nat) :
    qsum a start N = sideGeom N * poch a (start + 1) N := by
  have h := finite_qbinom a start N
  have hs := side_mul N
  calc
    qsum a start N = (sideGeom N * sideDen N) * qsum a start N := by
      rw [mul_comm (sideGeom N) (sideDen N), hs, one_mul]
    _ = sideGeom N * (sideDen N * qsum a start N) := by ring
    _ = sideGeom N * poch a (start + 1) N := by rw [h]

lemma tower_high_coeff (sign : Int) (start len d : Nat) (hstart : d < start) :
    coeff 0 (tower sign start len) = 1 ∧ forall t, 0 < t -> t <= d -> coeff t (tower sign start len) = 0 := by
  induction len with
  | zero =>
    constructor
    · simp [tower, coeff_one]
    · intro t ht htd
      simp [tower, coeff_one, Nat.ne_of_gt ht]
  | succ len ih =>
    rw [tower_succ]
    constructor
    · rw [coeff_mul]
      have hmem : (0, 0) ∈ Finset.antidiagonal 0 := by simp
      rw [Finset.sum_eq_single (0, 0)]
      · simp [ih.1, geom_coeff0]
      · intro p hp hne
        have hsum : p.1 + p.2 = 0 := Finset.mem_antidiagonal.mp hp
        have hp1 : p.1 = 0 := by omega
        have hp2 : p.2 = 0 := by omega
        exact (hne (Prod.ext hp1 hp2)).elim
      · intro h; exact (h hmem).elim
    · intro t ht htd
      rw [coeff_mul_high (tower sign start len) (tripodGeometric sign (start + len)) t
        (geom_coeff0 sign (start + len))
        (fun u hu hut => geom_high_zero sign (start + len) u hu (by omega))]
      exact ih.2 t ht htd

lemma coeff_mul_congr_high (f g1 g2 : PowerSeries Int) (d : Nat)
    (h : forall t, t <= d -> coeff t g1 = coeff t g2) :
    coeff d (f * g1) = coeff d (f * g2) := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hpadd : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
  rw [h p.2 (by omega)]

lemma tower_extend_coeff (sign : Int) (start len extra d : Nat) (hstart : d < start + len) :
    coeff d (tower sign start (len + extra)) = coeff d (tower sign start len) := by
  induction extra with
  | zero => simp
  | succ extra ih =>
    rw [show len + (extra + 1) = (len + extra) + 1 by omega, tower_succ]
    rw [coeff_mul_high (tower sign start (len + extra)) (tripodGeometric sign (start + (len + extra))) d]
    · exact ih
    · exact geom_coeff0 _ _
    · intro t ht htd
      exact geom_high_zero sign (start + (len + extra)) t ht (by omega)

noncomputable def innerSum (c : Int) (m d : Nat) : PowerSeries Int :=
  ∑ n ∈ Finset.range (d + 1),
    (X : PowerSeries Int) ^ n * sideGeom n * tower c (m + n + 1) (d + 1)

lemma inner_term_coeff (c : Int) (m n d : Nat) :
    coeff d ((X : PowerSeries Int) ^ n * sideGeom n * tower c (m + n + 1) (d + 1)) =
    coeff d ((X : PowerSeries Int) ^ n * sideGeom n * poch c (m + 1) n * tower c (m + 1) (d + 1)) := by
  have hs : 0 < m + 1 := Nat.succ_pos m
  have htower : tower c (m + n + 1) (d + 1) = poch c (m + 1) n * tower c (m + 1) (n + (d + 1)) := by
    have := tower_eq_poch_mul c (m + 1) n (d + 1) hs
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  rw [htower]
  -- compare tower c (m+1) (n+d+1) with tower c (m+1) (d+1) in coefficients after multiplying by X^n
  have hreassoc :
      (X : PowerSeries Int) ^ n * sideGeom n * (poch c (m + 1) n * tower c (m + 1) (n + (d + 1))) =
      ((X : PowerSeries Int) ^ n * sideGeom n * poch c (m + 1) n) * tower c (m + 1) (n + (d + 1)) := by ring
  have hreassoc2 :
      (X : PowerSeries Int) ^ n * sideGeom n * poch c (m + 1) n * tower c (m + 1) (d + 1) =
      ((X : PowerSeries Int) ^ n * sideGeom n * poch c (m + 1) n) * tower c (m + 1) (d + 1) := by ring
  rw [hreassoc, hreassoc2]
  by_cases hn : n <= d
  · apply coeff_mul_congr_high
    intro t ht
    -- coeff t of extended tower equals coeff t of base tower if t <= d and n+? 
    have hext : coeff t (tower c (m + 1) ((d + 1) + n)) = coeff t (tower c (m + 1) (d + 1)) := by
      apply tower_extend_coeff
      omega
    have hidx : n + (d + 1) = (d + 1) + n := by omega
    rw [hidx, hext]
  · -- n > d, both sides have factor X^n, coefficients at d vanish
    have hlt : d < n := Nat.lt_of_not_ge hn
    have hz : forall f : PowerSeries Int, coeff d ((X : PowerSeries Int) ^ n * f) = 0 := by
      intro f
      rw [_root_.coeff_X_pow_mul']
      simp [Nat.not_le.mpr hlt]
    have hL : ((X : PowerSeries Int) ^ n * sideGeom n * poch c (m + 1) n) * tower c (m + 1) (n + (d + 1)) =
        (X : PowerSeries Int) ^ n * (sideGeom n * poch c (m + 1) n * tower c (m + 1) (n + (d + 1))) := by ring
    have hR : ((X : PowerSeries Int) ^ n * sideGeom n * poch c (m + 1) n) * tower c (m + 1) (d + 1) =
        (X : PowerSeries Int) ^ n * (sideGeom n * poch c (m + 1) n * tower c (m + 1) (d + 1)) := by ring
    rw [hL, hR, hz, hz]

lemma inner_coeff (c : Int) (m d : Nat) :
    coeff d (innerSum c m d) =
    coeff d (qsum c (m + 1) d * tower c (m + 1) (d + 1)) := by
  unfold innerSum
  rw [coeff_sum]
  have hsum :
      ∑ n ∈ Finset.range (d + 1),
        coeff d ((X : PowerSeries Int) ^ n * sideGeom n * tower c (m + n + 1) (d + 1)) =
      ∑ n ∈ Finset.range (d + 1),
        coeff d ((X : PowerSeries Int) ^ n * sideGeom n * poch c (m + 1) n * tower c (m + 1) (d + 1)) := by
    apply Finset.sum_congr rfl
    intro n hn
    exact inner_term_coeff c m n d
  rw [hsum]
  rw [← coeff_sum]
  congr 1
  rw [qsum, Finset.sum_mul]

lemma inner_eval_coeff (c : Int) (m d : Nat) :
    coeff d (innerSum c m d) =
    coeff d (sideGeom d * poch c (m + 2) d * tower c (m + 1) (d + 1)) := by
  rw [inner_coeff, qsum_eq]

noncomputable def leftProd (a : Int) (m : Nat) : PowerSeries Int :=
  ∏ j ∈ Finset.range m, tripodGeometric a (j + 1)

lemma trunc_coeff_eq_sum (a c : Int) (d : Nat) :
    coeff d (tripodTrunc 1 1 1 a 1 c d) =
    ∑ m ∈ Finset.range (d + 1),
      coeff d ((X : PowerSeries Int) ^ m * leftProd a m * innerSum c m d) := by
  unfold tripodTrunc
  rw [coeff_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [coeff_sum]
  -- inner sum
  have : ∑ n ∈ Finset.range (d + 1),
      coeff d (((X : PowerSeries Int) ^ (1 * m + 1 * n)) *
        (∏ j ∈ Finset.range m, tripodGeometric a (1 * (j + 1))) *
        (∏ j ∈ Finset.range n, tripodGeometric 1 (1 * (j + 1))) *
        (∏ j ∈ Finset.range (d + 1), tripodGeometric c (1 * (m + n + j) + 1))) =
    coeff d ((X : PowerSeries Int) ^ m * leftProd a m * innerSum c m d) := by
    rw [innerSum, Finset.mul_sum, coeff_sum]
    apply Finset.sum_congr rfl
    intro n hn
    congr 1
    simp [leftProd, sideGeom, tower]
    ring_nf
  exact this

lemma inner_simplified (c : Int) (m d : Nat) :
    coeff d (innerSum c m d) = coeff d (sideGeom d * tripodGeometric c (m + 1)) := by
  rw [inner_eval_coeff]
  have ht : tower c (m + 1) (d + 1) = tripodGeometric c (m + 1) * tower c (m + 2) d := by
    have := tower_prefix c (m + 1) d
    simpa [Nat.add_assoc] using this
  rw [ht]
  have hcancel : poch c (m + 2) d * tower c (m + 2) d = 1 := by
    simpa [tower] using poch_geom_cancel c (m + 2) d (by omega)
  congr 1
  calc
    sideGeom d * poch c (m + 2) d * (tripodGeometric c (m + 1) * tower c (m + 2) d)
      = sideGeom d * tripodGeometric c (m + 1) * (poch c (m + 2) d * tower c (m + 2) d) := by ring
    _ = sideGeom d * tripodGeometric c (m + 1) := by rw [hcancel, mul_one]

lemma inner_term_coeff_le (c : Int) (m n d t : Nat) (ht : t <= d) :
    coeff t ((X : PowerSeries Int) ^ n * sideGeom n * tower c (m + n + 1) (d + 1)) =
    coeff t ((X : PowerSeries Int) ^ n * sideGeom n * poch c (m + 1) n * tower c (m + 1) (d + 1)) := by
  have hs : 0 < m + 1 := Nat.succ_pos m
  have htower : tower c (m + n + 1) (d + 1) = poch c (m + 1) n * tower c (m + 1) (n + (d + 1)) := by
    have := tower_eq_poch_mul c (m + 1) n (d + 1) hs
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  rw [htower]
  have hreassoc :
      (X : PowerSeries Int) ^ n * sideGeom n * (poch c (m + 1) n * tower c (m + 1) (n + (d + 1))) =
      ((X : PowerSeries Int) ^ n * sideGeom n * poch c (m + 1) n) * tower c (m + 1) (n + (d + 1)) := by ring
  have hreassoc2 :
      (X : PowerSeries Int) ^ n * sideGeom n * poch c (m + 1) n * tower c (m + 1) (d + 1) =
      ((X : PowerSeries Int) ^ n * sideGeom n * poch c (m + 1) n) * tower c (m + 1) (d + 1) := by ring
  rw [hreassoc, hreassoc2]
  by_cases hn : n <= t
  · apply coeff_mul_congr_high
    intro u hu
    have hext : coeff u (tower c (m + 1) ((d + 1) + n)) = coeff u (tower c (m + 1) (d + 1)) := by
      apply tower_extend_coeff
      omega
    have hidx : n + (d + 1) = (d + 1) + n := by omega
    rw [hidx, hext]
  · have hlt : t < n := Nat.lt_of_not_ge hn
    have hz : forall f : PowerSeries Int, coeff t ((X : PowerSeries Int) ^ n * f) = 0 := by
      intro f
      rw [_root_.coeff_X_pow_mul']
      simp [Nat.not_le.mpr hlt]
    have hL : ((X : PowerSeries Int) ^ n * sideGeom n * poch c (m + 1) n) * tower c (m + 1) (n + (d + 1)) =
        (X : PowerSeries Int) ^ n * (sideGeom n * poch c (m + 1) n * tower c (m + 1) (n + (d + 1))) := by ring
    have hR : ((X : PowerSeries Int) ^ n * sideGeom n * poch c (m + 1) n) * tower c (m + 1) (d + 1) =
        (X : PowerSeries Int) ^ n * (sideGeom n * poch c (m + 1) n * tower c (m + 1) (d + 1)) := by ring
    rw [hL, hR, hz, hz]

lemma inner_coeff_le (c : Int) (m d t : Nat) (ht : t <= d) :
    coeff t (innerSum c m d) =
    coeff t (sideGeom d * tripodGeometric c (m + 1)) := by
  have h1 : coeff t (innerSum c m d) = coeff t (qsum c (m + 1) d * tower c (m + 1) (d + 1)) := by
    unfold innerSum
    rw [coeff_sum]
    have hsum :
        ∑ n ∈ Finset.range (d + 1),
          coeff t ((X : PowerSeries Int) ^ n * sideGeom n * tower c (m + n + 1) (d + 1)) =
        ∑ n ∈ Finset.range (d + 1),
          coeff t ((X : PowerSeries Int) ^ n * sideGeom n * poch c (m + 1) n * tower c (m + 1) (d + 1)) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact inner_term_coeff_le c m n d t ht
    rw [hsum, ← coeff_sum]
    congr 1
    rw [qsum, Finset.sum_mul]
  rw [h1, qsum_eq]
  have htower : tower c (m + 1) (d + 1) = tripodGeometric c (m + 1) * tower c (m + 2) d := by
    have := tower_prefix c (m + 1) d
    simpa [Nat.add_assoc] using this
  rw [htower]
  have hcancel : poch c (m + 2) d * tower c (m + 2) d = 1 := by
    simpa [tower] using poch_geom_cancel c (m + 2) d (by omega)
  congr 1
  calc
    sideGeom d * poch c (m + 2) d * (tripodGeometric c (m + 1) * tower c (m + 2) d)
      = sideGeom d * tripodGeometric c (m + 1) * (poch c (m + 2) d * tower c (m + 2) d) := by ring
    _ = sideGeom d * tripodGeometric c (m + 1) := by rw [hcancel, mul_one]

lemma coeff_mul_congr_le (f g1 g2 : PowerSeries Int) (d : Nat)
    (h : forall t, t <= d -> coeff t g1 = coeff t g2) :
    coeff d (f * g1) = coeff d (f * g2) :=
  coeff_mul_congr_high f g1 g2 d h

lemma trunc_term_coeff (a c : Int) (m d : Nat) :
    coeff d ((X : PowerSeries Int) ^ m * leftProd a m * innerSum c m d) =
    coeff d ((X : PowerSeries Int) ^ m * leftProd a m * sideGeom d * tripodGeometric c (m + 1)) := by
  have hassoc1 : (X : PowerSeries Int) ^ m * leftProd a m * innerSum c m d =
      ((X : PowerSeries Int) ^ m * leftProd a m) * innerSum c m d := by ring
  have hassoc2 : (X : PowerSeries Int) ^ m * leftProd a m * sideGeom d * tripodGeometric c (m + 1) =
      ((X : PowerSeries Int) ^ m * leftProd a m) * (sideGeom d * tripodGeometric c (m + 1)) := by ring
  rw [hassoc1, hassoc2]
  apply coeff_mul_congr_le
  intro t ht
  exact inner_coeff_le c m d t ht

lemma trunc_coeff_closed (a c : Int) (d : Nat) :
    coeff d (tripodTrunc 1 1 1 a 1 c d) =
    ∑ m ∈ Finset.range (d + 1),
      coeff d ((X : PowerSeries Int) ^ m * leftProd a m * sideGeom d * tripodGeometric c (m + 1)) := by
  rw [trunc_coeff_eq_sum]
  apply Finset.sum_congr rfl
  intro m hm
  exact trunc_term_coeff a c m d

lemma leftProd_one (m : Nat) : leftProd 1 m = sideGeom m := by
  simp [leftProd, sideGeom]

lemma geom_neg_factor (step : Nat) (hs : 0 < step) :
    tripodGeometric (-1) step = (1 - (X : PowerSeries Int) ^ step) * tripodGeometric 1 (2 * step) := by
  have hneg := geom_mul (-1) step hs
  have hpos := geom_mul 1 step hs
  have hdouble := geom_mul 1 (2 * step) (by omega)
  simp at hneg hpos hdouble
  have hdiff : (1 - (X : PowerSeries Int) ^ step) * (1 + (X : PowerSeries Int) ^ step) =
      1 - (X : PowerSeries Int) ^ (2 * step) := by
    rw [two_mul, pow_add]
    ring
  have hinv : (1 + (X : PowerSeries Int) ^ step) * tripodGeometric (-1) step = 1 := by
    simpa [sub_eq_add_neg, neg_mul] using hneg
  calc
    tripodGeometric (-1) step
      = tripodGeometric (-1) step * ((1 - (X : PowerSeries Int) ^ (2 * step)) * tripodGeometric 1 (2 * step)) := by
          rw [hdouble, mul_one]
    _ = tripodGeometric (-1) step * ((1 - (X : PowerSeries Int) ^ step) * (1 + (X : PowerSeries Int) ^ step)) * tripodGeometric 1 (2 * step) := by
          rw [hdiff]; ring
    _ = (1 - (X : PowerSeries Int) ^ step) * ((1 + (X : PowerSeries Int) ^ step) * tripodGeometric (-1) step) * tripodGeometric 1 (2 * step) := by ring
    _ = (1 - (X : PowerSeries Int) ^ step) * tripodGeometric 1 (2 * step) := by rw [hinv]; ring

lemma sideGeom_split (m d : Nat) (h : m + 1 <= d) :
    sideGeom d = tripodGeometric 1 (m + 1) *
      ((∏ j ∈ Finset.range m, tripodGeometric 1 (j + 1)) *
       (∏ j ∈ Finset.range (d - (m + 1)), tripodGeometric 1 (m + 1 + j + 1))) := by
  -- sideGeom d = prefix m * geom (m+1) * suffix
  have hsplit : d = m + 1 + (d - (m + 1)) := by omega
  unfold sideGeom
  conv_lhs => rw [hsplit]
  rw [Finset.prod_range_add]
  rw [Finset.prod_range_succ]
  -- prefix range (m+1) = range m * geom (m+1)
  have hpref : (∏ j ∈ Finset.range (m + 1), tripodGeometric 1 (j + 1)) =
      (∏ j ∈ Finset.range m, tripodGeometric 1 (j + 1)) * tripodGeometric 1 (m + 1) := by
    rw [Finset.prod_range_succ]
  ring

noncomputable def sideWithout (m d : Nat) : PowerSeries Int :=
  (∏ j ∈ Finset.range m, tripodGeometric 1 (j + 1)) *
    (∏ j ∈ Finset.range (d - (m + 1)), tripodGeometric 1 (m + 1 + j + 1))

lemma sideWithout_nonneg (m d : Nat) : forall t, 0 <= coeff t (sideWithout m d) := by
  apply coeff_mul_nonneg
  · apply coeff_prod_nonneg
    intro i hi t
    exact geom_one_nonneg _ _
  · apply coeff_prod_nonneg
    intro i hi t
    exact geom_one_nonneg _ _

lemma sideGeom_cancel_factor (m d : Nat) (h : m + 1 <= d) :
    sideGeom d * (1 - (X : PowerSeries Int) ^ (m + 1)) = sideWithout m d := by
  rw [sideGeom_split m d h]
  have hg := geom_mul 1 (m + 1) (Nat.succ_pos m)
  simp at hg
  unfold sideWithout
  calc
    tripodGeometric 1 (m + 1) *
        ((∏ j ∈ Finset.range m, tripodGeometric 1 (j + 1)) *
          ∏ j ∈ Finset.range (d - (m + 1)), tripodGeometric 1 (m + 1 + j + 1)) *
        (1 - (X : PowerSeries Int) ^ (m + 1))
      = ((1 - (X : PowerSeries Int) ^ (m + 1)) * tripodGeometric 1 (m + 1)) *
        ((∏ j ∈ Finset.range m, tripodGeometric 1 (j + 1)) *
          ∏ j ∈ Finset.range (d - (m + 1)), tripodGeometric 1 (m + 1 + j + 1)) := by ring
    _ = _ := by rw [hg, one_mul]


lemma geom_agrees_one (sign : Int) (step t : Nat) (hlt : t < step) :
    coeff t (tripodGeometric sign step) = coeff t (1 : PowerSeries Int) := by
  by_cases ht : t = 0
  · subst ht
    rw [geom_coeff0, coeff_one]
    simp
  · rw [geom_high_zero sign step t (Nat.pos_of_ne_zero ht) hlt, coeff_one]
    simp [ht]

lemma term_nonneg_plus_plus (m d : Nat) :
    0 <= coeff d ((X : PowerSeries Int) ^ m * leftProd 1 m * sideGeom d * tripodGeometric 1 (m + 1)) := by
  rw [leftProd_one]
  apply coeff_mul_nonneg
  · apply coeff_mul_nonneg
    · apply coeff_mul_nonneg
      · exact coeff_X_pow_nonneg m
      · exact sideGeom_nonneg m
    · exact sideGeom_nonneg d
  · intro t
    exact geom_one_nonneg _ _

lemma term_nonneg_plus_minus (m d : Nat) :
    0 <= coeff d ((X : PowerSeries Int) ^ m * leftProd 1 m * sideGeom d * tripodGeometric (-1) (m + 1)) := by
  rw [leftProd_one]
  have hfac := geom_neg_factor (m + 1) (Nat.succ_pos m)
  rw [hfac]
  by_cases hm : m + 1 <= d
  · have hre :
        (X : PowerSeries Int) ^ m * sideGeom m * sideGeom d *
          ((1 - (X : PowerSeries Int) ^ (m + 1)) * tripodGeometric 1 (2 * (m + 1))) =
        (X : PowerSeries Int) ^ m * sideGeom m * (sideGeom d * (1 - (X : PowerSeries Int) ^ (m + 1))) *
          tripodGeometric 1 (2 * (m + 1)) := by ring
    rw [hre, sideGeom_cancel_factor m d hm]
    apply coeff_mul_nonneg
    · apply coeff_mul_nonneg
      · apply coeff_mul_nonneg
        · exact coeff_X_pow_nonneg m
        · exact sideGeom_nonneg m
      · exact sideWithout_nonneg m d
    · intro t
      exact geom_one_nonneg _ _
  · -- m + 1 > d, so the alternating factor does not affect degrees <= d
    have hgt : d < m + 1 := Nat.lt_of_not_ge hm
    have hcongr :
        coeff d ((X : PowerSeries Int) ^ m * sideGeom m * sideGeom d *
          ((1 - (X : PowerSeries Int) ^ (m + 1)) * tripodGeometric 1 (2 * (m + 1)))) =
        coeff d ((X : PowerSeries Int) ^ m * sideGeom m * sideGeom d) := by
      have hassoc :
          (X : PowerSeries Int) ^ m * sideGeom m * sideGeom d *
            ((1 - (X : PowerSeries Int) ^ (m + 1)) * tripodGeometric 1 (2 * (m + 1))) =
          ((X : PowerSeries Int) ^ m * sideGeom m * sideGeom d) *
            ((1 - (X : PowerSeries Int) ^ (m + 1)) * tripodGeometric 1 (2 * (m + 1))) := by ring
      rw [hassoc]
      apply coeff_mul_high
      · rw [sub_mul, one_mul, map_sub]
        have hx0 : coeff 0 ((X : PowerSeries Int) ^ (m + 1) * tripodGeometric 1 (2 * (m + 1))) = 0 := by
          rw [_root_.coeff_X_pow_mul']
          simp
        rw [hx0, sub_zero, geom_coeff0]
      · intro t ht htd
        have htstep : t < m + 1 := by omega
        have ht2 : t < 2 * (m + 1) := by omega
        -- coeff t of (1 - X^(m+1)) * geom = coeff t of geom, since X^(m+1) starts later
        rw [sub_mul, one_mul, map_sub]
        have hx : coeff t ((X : PowerSeries Int) ^ (m + 1) * tripodGeometric 1 (2 * (m + 1))) = 0 := by
          rw [_root_.coeff_X_pow_mul']
          simp [Nat.not_le.mpr htstep]
        rw [hx, sub_zero, geom_agrees_one 1 (2 * (m + 1)) t ht2, coeff_one]
        simp [Nat.ne_of_gt ht]
    rw [hcongr]
    apply coeff_mul_nonneg
    · apply coeff_mul_nonneg
      · exact coeff_X_pow_nonneg m
      · exact sideGeom_nonneg m
    · exact sideGeom_nonneg d

noncomputable def evenDen (m : Nat) : PowerSeries Int :=
  ∏ j ∈ Finset.range m, (1 - (X : PowerSeries Int) ^ (2 * (j + 1)))

noncomputable def evenGeom (m : Nat) : PowerSeries Int :=
  ∏ j ∈ Finset.range m, tripodGeometric 1 (2 * (j + 1))

lemma even_mul (m : Nat) : evenDen m * evenGeom m = 1 := by
  induction m with
  | zero => simp [evenDen, evenGeom]
  | succ m ih =>
    simp [evenDen, evenGeom, Finset.prod_range_succ]
    have hg := geom_mul 1 (2 * (m + 1)) (by omega)
    simp at hg
    calc
      (∏ j ∈ Finset.range m, (1 - (X : PowerSeries Int) ^ (2 * (j + 1)))) * (1 - (X : PowerSeries Int) ^ (2 * (m + 1))) *
        ((∏ j ∈ Finset.range m, tripodGeometric 1 (2 * (j + 1))) * tripodGeometric 1 (2 * (m + 1)))
        = ((∏ j ∈ Finset.range m, (1 - (X : PowerSeries Int) ^ (2 * (j + 1)))) * (∏ j ∈ Finset.range m, tripodGeometric 1 (2 * (j + 1)))) *
          ((1 - (X : PowerSeries Int) ^ (2 * (m + 1))) * tripodGeometric 1 (2 * (m + 1))) := by ring
      _ = 1 := by rw [show (∏ j ∈ Finset.range m, (1 - (X : PowerSeries Int) ^ (2 * (j + 1)))) * (∏ j ∈ Finset.range m, tripodGeometric 1 (2 * (j + 1))) = 1 from ih, hg, mul_one]

lemma evenGeom_nonneg (m : Nat) : forall t, 0 <= coeff t (evenGeom m) := by
  apply coeff_prod_nonneg
  intro i hi t
  exact geom_one_nonneg _ _

lemma poch_neg_succ (start len : Nat) :
    poch (-1) start (len + 1) = poch (-1) start len * (1 + (X : PowerSeries Int) ^ (start + len)) := by
  rw [poch_succ]
  simp [sub_eq_add_neg]

lemma sideDen_neg_poch (m : Nat) : sideDen m * poch (-1) 1 m = evenDen m := by
  induction m with
  | zero => simp [sideDen, poch, evenDen]
  | succ m ih =>
    rw [sideDen_succ, poch_neg_succ]
    have hdiff : (1 - (X : PowerSeries Int) ^ (m + 1)) * (1 + (X : PowerSeries Int) ^ (m + 1)) =
        1 - (X : PowerSeries Int) ^ (2 * (m + 1)) := by
      rw [two_mul, pow_add]
      ring
    have he : evenDen (m + 1) = evenDen m * (1 - (X : PowerSeries Int) ^ (2 * (m + 1))) := by
      simp [evenDen, Finset.prod_range_succ]
    rw [he]
    calc
      sideDen m * (1 - (X : PowerSeries Int) ^ (m + 1)) * (poch (-1) 1 m * (1 + (X : PowerSeries Int) ^ (1 + m)))
        = (sideDen m * poch (-1) 1 m) * ((1 - (X : PowerSeries Int) ^ (m + 1)) * (1 + (X : PowerSeries Int) ^ (m + 1))) := by
          ring_nf
      _ = evenDen m * (1 - (X : PowerSeries Int) ^ (2 * (m + 1))) := by rw [ih, hdiff]

lemma leftProd_neg_mul (m : Nat) : poch (-1) 1 m * leftProd (-1) m = 1 := by
  induction m with
  | zero => simp [poch, leftProd]
  | succ m ih =>
    rw [poch_neg_succ, leftProd]
    simp [leftProd, Finset.prod_range_succ]
    have hg := geom_mul (-1) (m + 1) (Nat.succ_pos m)
    simp [sub_eq_add_neg] at hg
    calc
      poch (-1) 1 m * (1 + (X : PowerSeries Int) ^ (1 + m)) *
        ((∏ j ∈ Finset.range m, tripodGeometric (-1) (j + 1)) * tripodGeometric (-1) (m + 1))
        = (poch (-1) 1 m * (∏ j ∈ Finset.range m, tripodGeometric (-1) (j + 1))) *
          ((1 + (X : PowerSeries Int) ^ (m + 1)) * tripodGeometric (-1) (m + 1)) := by ring_nf
      _ = 1 := by
        rw [show poch (-1) 1 m * (∏ j ∈ Finset.range m, tripodGeometric (-1) (j + 1)) = 1 from ih]
        simpa [add_comm] using hg

noncomputable def tailGeom (m d : Nat) : PowerSeries Int :=
  ∏ j ∈ Finset.range (d - m), tripodGeometric 1 (m + j + 1)

lemma tailGeom_nonneg (m d : Nat) : forall t, 0 <= coeff t (tailGeom m d) := by
  apply coeff_prod_nonneg
  intro i hi t
  exact geom_one_nonneg _ _

lemma sideDen_split_tail (m d : Nat) (h : m <= d) :
    sideDen d = sideDen m * ∏ j ∈ Finset.range (d - m), (1 - (X : PowerSeries Int) ^ (m + j + 1)) := by
  have hd : d = m + (d - m) := by omega
  unfold sideDen
  conv_lhs => rw [hd]
  rw [Finset.prod_range_add]


lemma tailDen_mul (m k : Nat) :
    (∏ j ∈ Finset.range k, (1 - (X : PowerSeries Int) ^ (m + j + 1))) *
      (∏ j ∈ Finset.range k, tripodGeometric 1 (m + j + 1)) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hg := geom_mul 1 (m + k + 1) (by omega)
    simp at hg
    calc
      (∏ j ∈ Finset.range k, (1 - (X : PowerSeries Int) ^ (m + j + 1))) * (1 - (X : PowerSeries Int) ^ (m + k + 1)) *
        ((∏ j ∈ Finset.range k, tripodGeometric 1 (m + j + 1)) * tripodGeometric 1 (m + k + 1))
        = ((∏ j ∈ Finset.range k, (1 - (X : PowerSeries Int) ^ (m + j + 1))) * (∏ j ∈ Finset.range k, tripodGeometric 1 (m + j + 1))) *
          ((1 - (X : PowerSeries Int) ^ (m + k + 1)) * tripodGeometric 1 (m + k + 1)) := by ring
      _ = 1 := by rw [ih, hg, mul_one]

lemma sideGeom_neg_factor (m d : Nat) (h : m <= d) :
    sideGeom d * leftProd (-1) m = evenGeom m * tailGeom m d := by
  have hden : sideDen d * poch (-1) 1 m =
      evenDen m * ∏ j ∈ Finset.range (d - m), (1 - (X : PowerSeries Int) ^ (m + j + 1)) := by
    rw [sideDen_split_tail m d h, mul_right_comm, sideDen_neg_poch]
  have htail := tailDen_mul m (d - m)
  have heven := even_mul m
  have hleft := leftProd_neg_mul m
  have hside := side_mul d
  -- multiply both sides by the denominator and cancel
  have hmul :
      (sideDen d * poch (-1) 1 m) * (sideGeom d * leftProd (-1) m) =
      (sideDen d * poch (-1) 1 m) * (evenGeom m * tailGeom m d) := by
    have hL : (sideDen d * poch (-1) 1 m) * (sideGeom d * leftProd (-1) m) = 1 := by
      calc
        (sideDen d * poch (-1) 1 m) * (sideGeom d * leftProd (-1) m)
          = (sideDen d * sideGeom d) * (poch (-1) 1 m * leftProd (-1) m) := by ring
        _ = 1 := by rw [hside, hleft, mul_one]
    have hR : (sideDen d * poch (-1) 1 m) * (evenGeom m * tailGeom m d) = 1 := by
      rw [hden]
      unfold tailGeom
      calc
        (evenDen m * ∏ j ∈ Finset.range (d - m), (1 - (X : PowerSeries Int) ^ (m + j + 1))) *
          (evenGeom m * ∏ j ∈ Finset.range (d - m), tripodGeometric 1 (m + j + 1))
          = (evenDen m * evenGeom m) *
            ((∏ j ∈ Finset.range (d - m), (1 - (X : PowerSeries Int) ^ (m + j + 1))) *
              ∏ j ∈ Finset.range (d - m), tripodGeometric 1 (m + j + 1)) := by ring
        _ = 1 := by rw [heven, htail, mul_one]
    rw [hL, hR]
  have hinv : (sideGeom d * leftProd (-1) m) * (sideDen d * poch (-1) 1 m) = 1 := by
    calc
      (sideGeom d * leftProd (-1) m) * (sideDen d * poch (-1) 1 m)
        = (sideDen d * sideGeom d) * (poch (-1) 1 m * leftProd (-1) m) := by ring
      _ = 1 := by rw [hside, hleft, mul_one]
  calc
    sideGeom d * leftProd (-1) m
      = (sideGeom d * leftProd (-1) m) * ((sideDen d * poch (-1) 1 m) * (sideGeom d * leftProd (-1) m)) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = (sideGeom d * leftProd (-1) m) * ((sideDen d * poch (-1) 1 m) * (evenGeom m * tailGeom m d)) := by
        rw [hmul]
    _ = ((sideGeom d * leftProd (-1) m) * (sideDen d * poch (-1) 1 m)) * (evenGeom m * tailGeom m d) := by ring
    _ = evenGeom m * tailGeom m d := by rw [hinv, one_mul]

lemma coeff_X_pow_zero_of_lt (f : PowerSeries Int) (m d : Nat) (h : d < m) :
    coeff d ((X : PowerSeries Int) ^ m * f) = 0 := by
  rw [_root_.coeff_X_pow_mul']
  simp [Nat.not_le.mpr h]

lemma term_nonneg_minus_plus (m d : Nat) :
    0 <= coeff d ((X : PowerSeries Int) ^ m * leftProd (-1) m * sideGeom d * tripodGeometric 1 (m + 1)) := by
  by_cases hm : m <= d
  · have hre :
        (X : PowerSeries Int) ^ m * leftProd (-1) m * sideGeom d * tripodGeometric 1 (m + 1) =
        (X : PowerSeries Int) ^ m * (sideGeom d * leftProd (-1) m) * tripodGeometric 1 (m + 1) := by ring
    rw [hre, sideGeom_neg_factor m d hm]
    apply coeff_mul_nonneg
    · apply coeff_mul_nonneg
      · exact coeff_X_pow_nonneg m
      · exact coeff_mul_nonneg _ _ (evenGeom_nonneg m) (tailGeom_nonneg m d)
    · intro t
      exact geom_one_nonneg _ _
  · have hlt : d < m := Nat.lt_of_not_ge hm
    have hz : coeff d ((X : PowerSeries Int) ^ m * (leftProd (-1) m * sideGeom d * tripodGeometric 1 (m + 1))) = 0 :=
      coeff_X_pow_zero_of_lt _ m d hlt
    have hre :
        (X : PowerSeries Int) ^ m * leftProd (-1) m * sideGeom d * tripodGeometric 1 (m + 1) =
        (X : PowerSeries Int) ^ m * (leftProd (-1) m * sideGeom d * tripodGeometric 1 (m + 1)) := by ring
    rw [hre, hz]

lemma leftProd_neg_succ (m : Nat) :
    leftProd (-1) (m + 1) = leftProd (-1) m * tripodGeometric (-1) (m + 1) := by
  simp [leftProd, Finset.prod_range_succ]

lemma term_nonneg_minus_minus (m d : Nat) :
    0 <= coeff d ((X : PowerSeries Int) ^ m * leftProd (-1) m * sideGeom d * tripodGeometric (-1) (m + 1)) := by
  by_cases hm : m + 1 <= d
  · have hre :
        (X : PowerSeries Int) ^ m * leftProd (-1) m * sideGeom d * tripodGeometric (-1) (m + 1) =
        (X : PowerSeries Int) ^ m * (sideGeom d * leftProd (-1) (m + 1)) := by
      rw [leftProd_neg_succ]
      ring
    rw [hre, sideGeom_neg_factor (m + 1) d hm]
    apply coeff_mul_nonneg
    · exact coeff_X_pow_nonneg m
    · exact coeff_mul_nonneg _ _ (evenGeom_nonneg (m + 1)) (tailGeom_nonneg (m + 1) d)
  · -- either m > d, coefficient vanishes, or m = d and degree drops to 0
    by_cases hmd : m <= d
    · have hmeq : m = d := by omega
      subst hmeq
      have hre :
          (X : PowerSeries Int) ^ m * leftProd (-1) m * sideGeom m * tripodGeometric (-1) (m + 1) =
          (X : PowerSeries Int) ^ m * (leftProd (-1) m * sideGeom m * tripodGeometric (-1) (m + 1)) := by ring
      rw [hre, _root_.coeff_X_pow_mul']
      simp
      have hfac : sideGeom m * leftProd (-1) m = evenGeom m * tailGeom m m := sideGeom_neg_factor m m (le_rfl)
      have hnn : 0 <= coeff 0 (leftProd (-1) m * sideGeom m) := by
        have := coeff_mul_nonneg (evenGeom m) (tailGeom m m) (evenGeom_nonneg m) (tailGeom_nonneg m m) 0
        rw [← hfac] at this
        simpa [mul_comm] using this
      have hg0 : coeff 0 (tripodGeometric (-1) (m + 1)) = 1 := geom_coeff0 _ _
      have hcL : constantCoeff (leftProd (-1) m * sideGeom m) = coeff 0 (leftProd (-1) m * sideGeom m) := by
        rw [coeff_zero_eq_constantCoeff_apply]
      have hcG : constantCoeff (tripodGeometric (-1) (m + 1)) = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, hg0]
      rw [hcG, mul_one, ← map_mul, hcL]
      exact hnn
    · have hlt : d < m := Nat.lt_of_not_ge hmd
      have hre :
          (X : PowerSeries Int) ^ m * leftProd (-1) m * sideGeom d * tripodGeometric (-1) (m + 1) =
          (X : PowerSeries Int) ^ m * (leftProd (-1) m * sideGeom d * tripodGeometric (-1) (m + 1)) := by ring
      rw [hre, coeff_X_pow_zero_of_lt _ m d hlt]

lemma trunc_swap (a b c : Int) (d : Nat) :
    tripodTrunc 1 1 1 a b c d = tripodTrunc 1 1 1 b a c d := by
  unfold tripodTrunc
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro m hm
  simp [Nat.mul_one, Nat.add_comm]
  ring

lemma coeff_b_one_nonneg (a c : Int) (ha : a = 1 ∨ a = -1) (hc : c = 1 ∨ c = -1) (d : Nat) :
    0 <= coeff d (tripodTrunc 1 1 1 a 1 c d) := by
  rw [trunc_coeff_closed]
  apply Finset.sum_nonneg
  intro m hm
  rcases ha with ha | ha <;> rcases hc with hc | hc <;> subst ha <;> subst hc
  · exact term_nonneg_plus_plus m d
  · exact term_nonneg_plus_minus m d
  · exact term_nonneg_minus_plus m d
  · exact term_nonneg_minus_minus m d

theorem wishpool_solution : wishpool_target_prop := by
  intro a b c ha hb hc hab n
  change 0 <= coeff n (tripodTrunc 1 1 1 a b c n)
  rcases hab with ha1 | hb1
  · subst ha1
    have hswap := trunc_swap 1 b c n
    rw [hswap]
    exact coeff_b_one_nonneg b c hb hc n
  · subst hb1
    exact coeff_b_one_nonneg a c ha hc n

