import EvenDistance

noncomputable section
open Finset Filter Asymptotics
open scoped Topology
namespace EvenDistance

private def delta (j : ℕ) : ℝ := 1 / ((j:ℝ)+1) - 1 / ((j:ℝ)+2)
private lemma delta_nonneg (j : ℕ) : 0 ≤ delta j := by
  unfold delta; apply sub_nonneg.mpr; exact one_div_le_one_div_of_le (by positivity) (by linarith)

private lemma delta_sum (u : ℕ) : HasSum (fun j => delta (j+u)) (1 / ((u:ℝ)+1)) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => delta_nonneg _) _).2
  have h (N : ℕ) : ∑ j ∈ range N, delta (j+u) =
      1 / ((u:ℝ)+1) - 1 / ((N:ℝ)+(u:ℝ)+1) := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; unfold delta; push_cast; ring
  simp_rw [h]
  have hz : Tendsto (fun N : ℕ => 1 / ((N:ℝ)+(u:ℝ)+1)) atTop (𝓝 0) := by
    apply tendsto_one_div_atTop_nhds_zero_nat.comp
      (tendsto_add_atTop_nat (u+1)) |>.congr
    intro n; simp [Nat.cast_add, add_assoc]
  simpa using (tendsto_const_nhds (x := 1 / ((u:ℝ)+1))).sub hz

private lemma truncated_delta (u : ℕ) :
    HasSum (fun j => if u ≤ j then delta j else 0) (1 / ((u:ℝ)+1)) := by
  rw [← hasSum_nat_add_iff' u]
  simpa [Finset.sum_eq_zero (f := fun j => if u ≤ j then delta j else 0)
    (fun j (hj : j ∈ range u) => ite_eq_right (Nat.not_le.mpr (mem_range.mp hj)))] using delta_sum u

private def primePart (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, 1 / ((n/p : ℕ):ℝ)

private lemma prime_layers (n : ℕ) :
    HasSum (fun j => delta j * ((n.primeCounting : ℝ) - ((n/(j+2)).primeCounting : ℝ)))
      (primePart n) := by
  have each (p : ℕ) (hp : p ∈ n.primesLE) :
      HasSum (fun j => if n/(j+2) < p then delta j else 0) (1 / ((n/p:ℕ):ℝ)) := by
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    have hpos := Nat.div_pos hle hprime.pos
    have he (j : ℕ) : n/(j+2) < p ↔ n/p-1 ≤ j := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm]
      have h' := Nat.div_lt_iff_lt_mul (x := n) (y := j+2) hprime.pos
      omega
    simp_rw [he]
    convert truncated_delta (n/p-1) using 2
    rw [Nat.cast_sub (by omega : 1 ≤ n / p)]
    push_cast; ring
  have hsum := hasSum_sum (s := n.primesLE) each
  unfold primePart
  convert hsum using 1
  ext j
  have hp : (n/(j+2)).primesLE ⊆ n.primesLE := fun p hm =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hm).1.trans (Nat.div_le_self ..),
      (Nat.mem_primesLE.mp hm).2⟩
  have he : n.primesLE.filter (fun p => n/(j+2) < p) = n.primesLE \ (n/(j+2)).primesLE := by
    ext p
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
      exact Finset.mem_sdiff.mpr ⟨h1, fun hh => (Nat.not_le.mpr h2) (Nat.mem_primesLE.mp hh).1⟩
    · intro h
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_filter.mpr ⟨h1, lt_of_not_ge (fun hl => h2 (Nat.mem_primesLE.mpr
        ⟨hl,(Nat.mem_primesLE.mp h1).2⟩))⟩
  rw [← Finset.sum_filter, Finset.sum_const, he, Finset.card_sdiff_of_subset hp]
  rw [nsmul_eq_mul, Nat.cast_sub (Finset.card_le_card hp), Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, mul_comm]

private lemma pntRatio (c : ℕ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((n/c).primeCounting:ℝ) / (n.primeCounting:ℝ))
      atTop (𝓝 (1/(c:ℝ))) := by
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have scaled : Tendsto (fun x : ℝ => x / c) atTop atTop := tendsto_id.atTop_div_const hc'
  have he := (Nat.isEquivalent_primeCounting.comp_tendsto scaled).div Nat.isEquivalent_primeCounting
  have hz : Tendsto (fun x : ℝ => Real.log (c:ℝ) / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlim : Tendsto (fun x : ℝ => (x/c / Real.log (x/c)) / (x/ Real.log x))
      atTop (𝓝 (1/(c:ℝ))) := by
    have hh := (tendsto_const_nhds (x := 1/(c:ℝ))).div ((tendsto_const_nhds (x := (1:ℝ))).sub hz)
      (by norm_num : (1:ℝ)-0 ≠ 0)
    apply (show Tendsto _ _ (𝓝 (1/(c:ℝ))) by simpa using hh).congr'
    filter_upwards [eventually_gt_atTop (max (c:ℝ) 1)] with x hx
    have hx' : 1 < x := lt_of_le_of_lt (le_max_right ..) hx
    have hxc : (c:ℝ) < x := lt_of_le_of_lt (le_max_left ..) hx
    have hl := Real.log_pos hx'
    have hl' := Real.log_pos ((lt_div_iff₀ hc').mpr (by linarith : 1*(c:ℝ)<x))
    rw [Real.log_div (by linarith) hc'.ne'] at hl' ⊢
    dsimp
    field_simp
  have hl := he.symm.tendsto_nhds hlim
  simpa [Function.comp_def, Nat.floor_div_natCast] using hl.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

private lemma prime_limit :
    Tendsto (fun n : ℕ => primePart n / (n.primeCounting : ℝ)) atTop (𝓝 (Real.pi^2/6-1)) := by
  let f (n j : ℕ) := delta j * (1 - ((n/(j+2)).primeCounting:ℝ) / (n.primeCounting:ℝ))
  let g (j : ℕ) := 1 / (((j:ℝ)+2)^2)
  have hl (j : ℕ) : Tendsto (fun n => f n j) atTop (𝓝 (g j)) := by
    have hh := (tendsto_const_nhds (x:=delta j)).mul
      ((tendsto_const_nhds (x:=(1:ℝ))).sub (pntRatio (j+2) (by omega)))
    convert hh using 2
    unfold g delta
    push_cast
    field_simp; ring
  have hd := (delta_sum 0).summable
  simp only [add_zero] at hd
  have hb : ∀ᶠ n : ℕ in atTop, ∀ j, ‖f n j‖ ≤ delta j := by
    filter_upwards with n j
    have hm : ((n/(j+2)).primeCounting : ℝ) ≤ (n.primeCounting:ℝ) := by
      exact_mod_cast Nat.monotone_primeCounting (Nat.div_le_self n _)
    have hx : ((n/(j+2)).primeCounting:ℝ)/(n.primeCounting:ℝ) ≤ 1 :=
      div_le_one_of_le₀ hm (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (delta_nonneg j) (sub_nonneg.mpr hx))]
    apply mul_le_of_le_one_right (delta_nonneg j)
    exact sub_le_self _ (by positivity)
  have ht := tendsto_tsum_of_dominated_convergence hd hl hb
  have hg : HasSum g (Real.pi^2/6-1) := by
    have he := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    simpa [g, Finset.sum_range_succ] using he
  rw [hg.tsum_eq] at ht
  apply ht.congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually_ge_atTop 1] with n hn
  have hp : (n.primeCounting:ℝ) ≠ 0 := by exact_mod_cast (show n.primeCounting ≠ 0 by omega)
  have hh := ((prime_layers n).mul_left (1/(n.primeCounting:ℝ)))
  convert hh.tsum_eq using 1
  · congr 1; ext j; dsimp [f]; field_simp
  · ring

private lemma multiples_sub {x p : ℕ} (hp : p.Prime) (hd : p ∣ x) (n : ℕ) :
    ((Ioc 0 n).filter (p ∣ ·)) ⊆ neighborhood n x := by
  intro y hy
  obtain ⟨hy, hpy⟩ := mem_filter.mp hy
  obtain ⟨hy0, hyn⟩ := mem_Ioc.mp hy
  have hle := (Nat.le_of_dvd hy0 hpy)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le.trans hle,hyn⟩, ?_⟩
  intro hc
  have hh := Nat.dvd_gcd hd hpy
  rw [hc.gcd_eq_one] at hh
  exact hp.not_dvd_one hh

private lemma prime_neighbors {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (neighborhood n p).card = n/p := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  congr 1
  apply Finset.Subset.antisymm _ (multiples_sub hp dvd_rfl n)
  intro y hy
  obtain ⟨hy, hc⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by have := mem_Icc.mp hy; omega,(mem_Icc.mp hy).2⟩,
    Classical.byContradiction (fun hh => hc (hp.coprime_iff_not_dvd.mpr hh))⟩

private lemma composite_lower {n x : ℕ} (hx : x ∈ vertices n) (hc : ¬x.Prime) :
    n.sqrt ≤ (neighborhood n x).card := by
  obtain ⟨hx0,hxn⟩ := mem_Icc.mp hx
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  have hd := Finset.card_le_card (multiples_sub hp (Nat.minFac_dvd x) n)
  rw [Nat.Ioc_filter_dvd_card_eq_div] at hd
  apply le_trans _ hd
  apply (Nat.le_div_iff_mul_le hp.pos).mpr
  have hh : x.minFac ≤ n.sqrt := Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hc).trans hxn)
  exact (Nat.mul_le_mul_left n.sqrt hh).trans (Nat.sqrt_le n)

private lemma composite_error {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (graphWeight n : ℝ) - primePart n ∧
    (graphWeight n : ℝ) - primePart n ≤ 2 * Real.sqrt n := by
  rw [graphWeight_eq]
  unfold weight
  push_cast
  let C := (vertices n).filter (fun x => ¬x.Prime)
  let w := fun x => (1:ℝ) / (neighborhood n x).card
  have he : (∑ x ∈ vertices n, w x) = primePart n + ∑ x ∈ C, w x := by
    rw [← Finset.sum_filter_add_sum_filter_not (vertices n) Nat.Prime w,
      ← Nat.primesLE_eq_filter_Icc_two]
    congr 1
    unfold primePart
    apply Finset.sum_congr rfl
    intro p hp
    simp [w, prime_neighbors (Nat.mem_primesLE.mp hp).2]
  change 0 ≤ (∑ x ∈ vertices n, w x) - _ ∧ (∑ x ∈ vertices n, w x) - _ ≤ _
  rw [he, add_sub_cancel_left]
  have hs : (0:ℝ) < n.sqrt := by exact_mod_cast (show 0 < n.sqrt from Nat.le_sqrt.mpr (by omega))
  refine ⟨Finset.sum_nonneg (fun i _ => by dsimp [w]; positivity), ?_⟩
  calc
    _ ≤ ∑ _x ∈ C, (1:ℝ) / n.sqrt := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hm,hc⟩ := mem_filter.mp hx
      exact one_div_le_one_div_of_le hs (by exact_mod_cast composite_lower hm hc)
    _ ≤ (n:ℝ) / n.sqrt := by
      have hcard : C.card ≤ n := by
        have := Finset.card_filter_le (vertices n) (fun x => ¬x.Prime)
        apply this.trans
        simp [vertices, Nat.card_Icc]
      simp only [sum_const, nsmul_eq_mul, mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hs.le
    _ ≤ _ := by
      rw [div_le_iff₀ hs]
      have hh := Real.real_sqrt_lt_nat_sqrt_succ (a:=n)
      have h1 : (1:ℝ) ≤ n.sqrt := by exact_mod_cast (show 1 ≤ n.sqrt from Nat.le_sqrt.mpr (by omega))
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n),
        mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (show 0 ≤ 2*(n.sqrt:ℝ)-Real.sqrt n by linarith)]

private lemma sqrt_ratio :
    Tendsto (fun n : ℕ => Real.sqrt n / (n.primeCounting : ℝ)) atTop (𝓝 0) := by
  have he := (IsEquivalent.refl : (fun x : ℝ => Real.sqrt x) ~[atTop] (fun x : ℝ => Real.sqrt x)).div
    Nat.isEquivalent_primeCounting
  have hz := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have hh : Tendsto (fun x : ℝ => Real.sqrt x / (x/Real.log x)) atTop (𝓝 0) := by
    apply hz.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    change Real.log x / x^(1/2:ℝ) = _
    rw [← Real.sqrt_eq_rpow]
    have hpos := Real.sqrt_pos.mpr (show 0<x by linarith)
    field_simp
    rw [Real.sq_sqrt (by linarith)]
  simpa [Function.comp_def] using (he.symm.tendsto_nhds hh).comp (tendsto_natCast_atTop_atTop (R:=ℝ))

/-- The exact limiting fraction of the 458 upper bound. -/
theorem graphWeight_limit : Tendsto (fun n : ℕ => (graphWeight n : ℝ) / n.primeCounting)
    atTop (𝓝 (Real.pi^2/6-1)) := by
  have hh := (tendsto_const_nhds (x:=(2:ℝ))).mul sqrt_ratio
  have hu := prime_limit.add hh
  simp only [mul_zero, add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' prime_limit hu
  all_goals
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨h1,h2⟩ := composite_error hn
  · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

#print axioms graphWeight_limit

end EvenDistance
