import Mathlib
import Target

private lemma nth_prime_0 : Nat.nth Nat.Prime 0 = 2 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 2) (by norm_num)
  rwa [show Nat.count Nat.Prime 2 = 0 by decide] at h

private lemma nth_prime_1 : Nat.nth Nat.Prime 1 = 3 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 3) (by norm_num)
  rwa [show Nat.count Nat.Prime 3 = 1 by decide] at h

private lemma nth_prime_2 : Nat.nth Nat.Prime 2 = 5 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 5) (by norm_num)
  rwa [show Nat.count Nat.Prime 5 = 2 by decide] at h

private lemma nth_prime_3 : Nat.nth Nat.Prime 3 = 7 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 7) (by norm_num)
  rwa [show Nat.count Nat.Prime 7 = 3 by decide] at h

private lemma nth_prime_4 : Nat.nth Nat.Prime 4 = 11 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 11) (by norm_num)
  rwa [show Nat.count Nat.Prime 11 = 4 by decide] at h

private lemma nth_prime_5 : Nat.nth Nat.Prime 5 = 13 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 13) (by norm_num)
  rwa [show Nat.count Nat.Prime 13 = 5 by decide] at h

private lemma primorial_six : (Finset.range 6).prod (Nat.nth Nat.Prime) = 30030 := by
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero,
      nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_3, nth_prime_4, nth_prime_5]
  norm_num

private lemma coprime_30030_of_not_dvd (c : ℕ)
    (h2 : ¬ 2 ∣ c) (h3 : ¬ 3 ∣ c) (h5 : ¬ 5 ∣ c)
    (h7 : ¬ 7 ∣ c) (h11 : ¬ 11 ∣ c) (h13 : ¬ 13 ∣ c) :
    Nat.Coprime c 30030 := by
  have hfac : (30030 : ℕ) = 2 * (3 * (5 * (7 * (11 * 13)))) := by norm_num
  rw [hfac]
  have c2 : Nat.Coprime c 2 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h2).symm
  have c3 : Nat.Coprime c 3 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h3).symm
  have c5 : Nat.Coprime c 5 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h5).symm
  have c7 : Nat.Coprime c 7 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h7).symm
  have c11 : Nat.Coprime c 11 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h11).symm
  have c13 : Nat.Coprime c 13 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h13).symm
  exact c2.mul_right (c3.mul_right (c5.mul_right (c7.mul_right (c11.mul_right c13))))

private lemma exists_coprime_between_20 (a : ℕ)
    (ha : Nat.Coprime a 30030) (hb : Nat.Coprime (a + 20) 30030) :
    ∃ d : ℕ, 0 < d ∧ d < 20 ∧ Nat.Coprime (a + d) 30030 := by
  have h2 : ¬ 2 ∣ a := fun hd => by
    have : 2 ∣ Nat.gcd a 30030 := Nat.dvd_gcd hd (by norm_num)
    rw [ha.gcd_eq_one] at this; omega
  have h3a : ¬ 3 ∣ a := fun hd => by
    have : 3 ∣ Nat.gcd a 30030 := Nat.dvd_gcd hd (by norm_num)
    rw [ha.gcd_eq_one] at this; omega
  have h3b : ¬ 3 ∣ (a + 20) := fun hd => by
    have : 3 ∣ Nat.gcd (a + 20) 30030 := Nat.dvd_gcd hd (by norm_num)
    rw [hb.gcd_eq_one] at this; omega
  have ha3 : a % 3 = 2 := by omega
  let S : Finset ℕ := {2, 6, 8, 12, 14, 18}
  have hS_card : S.card = 6 := by decide
  have h5_le : (S.filter (fun d => 5 ∣ a + d)).card ≤ 2 := by
    have hr : a % 5 < 5 := Nat.mod_lt a (by norm_num)
    have hmod : ∀ d, (5 ∣ a + d) ↔ (a % 5 + d) % 5 = 0 := fun d => by omega
    simp_rw [hmod]
    generalize a % 5 = r at hr ⊢
    interval_cases r <;> decide
  have h7_le : (S.filter (fun d => 7 ∣ a + d)).card ≤ 1 := by
    have hr : a % 7 < 7 := Nat.mod_lt a (by norm_num)
    have hmod : ∀ d, (7 ∣ a + d) ↔ (a % 7 + d) % 7 = 0 := fun d => by omega
    simp_rw [hmod]
    generalize a % 7 = r at hr ⊢
    interval_cases r <;> decide
  have h11_le : (S.filter (fun d => 11 ∣ a + d)).card ≤ 1 := by
    have hr : a % 11 < 11 := Nat.mod_lt a (by norm_num)
    have hmod : ∀ d, (11 ∣ a + d) ↔ (a % 11 + d) % 11 = 0 := fun d => by omega
    simp_rw [hmod]
    generalize a % 11 = r at hr ⊢
    interval_cases r <;> decide
  have h13_le : (S.filter (fun d => 13 ∣ a + d)).card ≤ 1 := by
    have hr : a % 13 < 13 := Nat.mod_lt a (by norm_num)
    have hmod : ∀ d, (13 ∣ a + d) ↔ (a % 13 + d) % 13 = 0 := fun d => by omega
    simp_rw [hmod]
    generalize a % 13 = r at hr ⊢
    interval_cases r <;> decide
  let bad := (S.filter (fun d => 5 ∣ a + d)) ∪ (S.filter (fun d => 7 ∣ a + d)) ∪
             (S.filter (fun d => 11 ∣ a + d)) ∪ (S.filter (fun d => 13 ∣ a + d))
  have hbad_le : bad.card ≤ 5 := by
    have u1 := Finset.card_union_le ((S.filter (fun d => 5 ∣ a + d)) ∪
      (S.filter (fun d => 7 ∣ a + d)) ∪ (S.filter (fun d => 11 ∣ a + d)))
      (S.filter (fun d => 13 ∣ a + d))
    have u2 := Finset.card_union_le ((S.filter (fun d => 5 ∣ a + d)) ∪
      (S.filter (fun d => 7 ∣ a + d))) (S.filter (fun d => 11 ∣ a + d))
    have u3 := Finset.card_union_le (S.filter (fun d => 5 ∣ a + d))
      (S.filter (fun d => 7 ∣ a + d))
    dsimp only [bad]
    omega
  have hne : (S \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : S ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  rcases hne with ⟨d, hd⟩
  rw [Finset.mem_sdiff] at hd
  rcases hd with ⟨hdS, hdbad⟩
  have h5d : ¬ 5 ∣ a + d := fun h => hdbad (by simp [bad, hdS, h])
  have h7d : ¬ 7 ∣ a + d := fun h => hdbad (by simp [bad, hdS, h])
  have h11d : ¬ 11 ∣ a + d := fun h => hdbad (by simp [bad, hdS, h])
  have h13d : ¬ 13 ∣ a + d := fun h => hdbad (by simp [bad, hdS, h])
  have hd_cases : d = 2 ∨ d = 6 ∨ d = 8 ∨ d = 12 ∨ d = 14 ∨ d = 18 := by
    simpa [S] using hdS
  refine ⟨d, by omega, by omega, coprime_30030_of_not_dvd (a + d) ?_ ?_ h5d h7d h11d h13d⟩
  · rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma mem_zipWith_tail_exists_idx {l : List ℕ} {g : ℕ}
    (hg : g ∈ List.zipWith (fun a b => b - a) l l.tail) :
    ∃ (i : ℕ) (h1 : i + 1 < l.length),
      l[i + 1] - l[i] = g := by
  rw [List.mem_iff_getElem] at hg
  rcases hg with ⟨i, hi, hget⟩
  have hlen : (List.zipWith (fun a b => b - a) l l.tail).length = l.length - 1 := by
    cases l with
    | nil => simp
    | cons _ _ => simp
  have h1 : i + 1 < l.length := by omega
  refine ⟨i, h1, ?_⟩
  rw [List.getElem_zipWith] at hget
  simpa [List.getElem_tail] using hget

private lemma sort_strict_lt {s : Finset ℕ} {i j : ℕ}
    (hi : i < (s.sort (· ≤ ·)).length) (hj : j < (s.sort (· ≤ ·)).length) (hij : i < j) :
    (s.sort (· ≤ ·))[i] < (s.sort (· ≤ ·))[j] := by
  have hle : (s.sort (· ≤ ·))[i] ≤ (s.sort (· ≤ ·))[j] :=
    List.pairwise_iff_getElem.mp (Finset.pairwise_sort s (· ≤ ·)) i j hi hj hij
  have hne : (s.sort (· ≤ ·))[i] ≠ (s.sort (· ≤ ·))[j] :=
    List.pairwise_iff_getElem.mp (Finset.sort_nodup s (· ≤ ·)) i j hi hj hij
  omega

private lemma twenty_not_mem_internalGaps_six :
    let n := 30030
    let residues :=
      ((Finset.range n).filter (fun a => 0 < a ∧ Nat.Coprime a n)).sort (· ≤ ·)
    20 ∉ (List.zipWith (fun a b => b - a) residues residues.tail).toFinset := by
  intro n residues hmem
  rw [List.mem_toFinset] at hmem
  rcases mem_zipWith_tail_exists_idx hmem with ⟨i, hi1, hdiff⟩
  have hi : i < residues.length := by omega
  set a := residues[i]
  set b := residues[i + 1]
  have hab : a < b := sort_strict_lt hi hi1 (by omega)
  have hba : b = a + 20 := by omega
  have ha_mem : a ∈ (Finset.range n).filter (fun x => 0 < x ∧ Nat.Coprime x n) := by
    rw [← Finset.mem_sort (· ≤ ·)]
    exact List.getElem_mem hi
  have hb_mem : b ∈ (Finset.range n).filter (fun x => 0 < x ∧ Nat.Coprime x n) := by
    rw [← Finset.mem_sort (· ≤ ·)]
    exact List.getElem_mem hi1
  rw [Finset.mem_filter, Finset.mem_range] at ha_mem hb_mem
  rcases exists_coprime_between_20 a ha_mem.2.2 (hba ▸ hb_mem.2.2) with ⟨d, hd0, hd20, hcop⟩
  have hc_mem : a + d ∈ residues := by
    rw [Finset.mem_sort]
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega, hcop⟩
  rw [List.mem_iff_getElem] at hc_mem
  rcases hc_mem with ⟨j, hj, hgetj⟩
  have hij : i < j := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · omega
    · have hlt_val : residues[j] < a := sort_strict_lt hj hi hlt
      omega
  have hji1 : j < i + 1 := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · omega
    · have hlt_val : b < residues[j] := sort_strict_lt hi1 hj hlt
      omega
  omega

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hprop
  have h6 := hprop 6 (by norm_num) 20 (by norm_num) ⟨10, by norm_num⟩
  have hth : 20 ≤ 2 * Nat.nth Nat.Prime (6 - 2) := by
    change 20 ≤ 2 * Nat.nth Nat.Prime 4
    rw [nth_prime_4]
    norm_num
  have hmem := h6 hth
  dsimp only at hmem
  rw [primorial_six] at hmem
  rw [Finset.mem_insert] at hmem
  rcases hmem with h20 | h20
  · omega
  · exact twenty_not_mem_internalGaps_six h20
