import SpectralGreedy

/-! Every density in [0,1/2] is attained by a full powerset of distinct spectral sets. -/
noncomputable section
open Finset Filter SpectralSet SpectralGreedy
open scoped Topology Classical
namespace SpectralDensities

private lemma mem_cut (S : Set ℕ) (k n : ℕ) :
    k ∈ initialSegment S n ↔ (0 < k ∧ k ≤ n) ∧ k ∈ S := by
  change k ∈ (Ioc 0 n).filter _ ↔ _
  rw [mem_filter,mem_Ioc]

/-- Spectral sets are closed under taking subsets that retain all primes. -/
theorem hereditary {S T : Set ℕ} (ht : IsSpectral T) (h : S ⊆ T)
    (hp : ∀ p : ℕ, p.Prime → p ∈ S) : IsSpectral S := by
  refine ⟨fun k hk => ht.1 k (h hk),hp,?_⟩
  intro n
  have hlo := primes_bound (s := initialSegment S n) (n := n) (by
    intro p hm
    obtain ⟨hpn,hpr⟩ := Nat.mem_primesLE.mp hm
    exact (mem_cut ..).2 ⟨⟨hpr.pos,hpn⟩,hp _ hpr⟩)
  have hsub : initialSegment S n ⊆ initialSegment T n := by
    intro k hk; obtain ⟨hkn,hm⟩ := (mem_cut ..).1 hk; exact (mem_cut ..).2 ⟨hkn,h hm⟩
  exact le_antisymm (((indices_mono hsub).1).trans_eq (ht.2.2 n)) hlo

private def jump (c : ℝ) (j : ℕ) := ⌊c*j⌋₊ < ⌊c*(j+1)⌋₊
private def base (c : ℝ) : Set ℕ := {k | ∃ j, jump c j ∧ k = 2*(j+1)}

private lemma jumps_card {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (m : ℕ) :
    ((range m).filter (jump c)).card = ⌊c*m⌋₊ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hl : ⌊c*(m:ℝ)⌋₊ ≤ ⌊c*((m:ℝ)+1)⌋₊ := Nat.floor_mono (by nlinarith)
    have hu : ⌊c*((m:ℝ)+1)⌋₊ ≤ ⌊c*(m:ℝ)⌋₊+1 := by
      rw [← Nat.floor_add_one (show 0 ≤ c*(m:ℝ) by positivity)]
      apply Nat.floor_mono; nlinarith
    rw [range_add_one, filter_insert]
    push_cast
    split
    next h =>
      rw [card_insert_of_notMem (fun hh => (Nat.lt_irrefl m) (mem_range.mp (mem_filter.mp hh).1)), ih]
      change ⌊c*(m:ℝ)⌋₊ < ⌊c*((m:ℝ)+1)⌋₊ at h
      omega
    next h =>
      rw [ih]; change ¬⌊c*(m:ℝ)⌋₊ < ⌊c*((m:ℝ)+1)⌋₊ at h
      omega

private lemma base_card {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (n : ℕ) :
    (initialSegment (base c) n).card = ⌊c*((n/2:ℕ):ℝ)⌋₊ := by
  rw [← jumps_card hc hc']
  apply Finset.card_bij' (s := initialSegment (base c) n) (t := (range (n/2)).filter (jump c)) (fun k _ => k/2-1) (fun j _ => 2*(j+1))
  · intro k hk
    obtain ⟨⟨_,hb⟩,j,hj,rfl⟩ := (mem_cut ..).1 hk
    have he : 2*(j+1)/2-1=j := by omega
    change 2*(j+1)/2-1 ∈ (range (n/2)).filter (jump c)
    rw [he]; exact mem_filter.mpr ⟨mem_range.mpr (by omega),hj⟩
  · intro j hj
    obtain ⟨ha,hb⟩ := mem_filter.mp hj
    have := mem_range.mp ha
    exact (mem_cut (base c) (2*(j+1)) n).2 ⟨⟨by omega,by omega⟩,j,hb,rfl⟩
  · intro k hk
    obtain ⟨_,j,_,rfl⟩ := (mem_cut ..).1 hk; omega
  · intro j _; omega

private def primeIndex : ℕ ↪ {p : ℕ // p.Prime} := by
  letI : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  exact Infinite.natEmbedding _
private def code (k : ℕ) := 4*(primeIndex k).val
private lemma code_inj : Function.Injective code := by
  intro i j h; apply primeIndex.injective; apply Subtype.ext
  unfold code at h; omega

private lemma code_not_prime (j : ℕ) : ¬(code j).Prime := by
  intro hp
  have hd : 2 ∣ code j := by unfold code; omega
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
  have := (primeIndex j).property.two_le
  unfold code at he; omega

private def family (c : ℝ) (A : Set ℕ) : Set ℕ :=
  {k | k.Prime ∨ (k ∈ base c ∧ k ∉ Set.range code) ∨ k ∈ code '' A}

private lemma family_spectral (c : ℝ) (A : Set ℕ) : IsSpectral (family c A) := by
  apply hereditary witness_spectral _ (fun p hp => Or.inl hp)
  rintro k (hp | ⟨⟨j,_,rfl⟩,_⟩ | ⟨j,_,rfl⟩)
  · exact ⟨hp.pos,Or.inr hp⟩
  · exact ⟨by omega,Or.inl ⟨j+1,rfl⟩⟩
  · have := (primeIndex j).property.pos
    exact ⟨by unfold code; omega, Or.inl (by unfold code; omega)⟩

private lemma family_inj (c : ℝ) : Function.Injective (family c) := by
  have test (A : Set ℕ) (k : ℕ) : code k ∈ family c A ↔ k ∈ A := by
    constructor
    · rintro (hp | ⟨_, hn⟩ | ⟨j,hj,he⟩)
      · exact (code_not_prime k hp).elim
      · exact (hn ⟨k,rfl⟩).elim
      · exact code_inj he ▸ hj
    · exact fun h => Or.inr (Or.inr ⟨k,h,rfl⟩)
  intro A B he; ext k; rw [← test A k,he,test]

private lemma family_bounds (c : ℝ) (A : Set ℕ) (n : ℕ) :
    (initialSegment (base c) n).card ≤ (initialSegment (family c A) n).card + n.primeCounting ∧
    (initialSegment (family c A) n).card ≤ (initialSegment (base c) n).card + 2*n.primeCounting := by
  let K := n.primesLE.image (fun p => 4*p)
  have hk : K.card ≤ n.primeCounting := (Finset.card_image_le).trans_eq (Nat.primesLE_card_eq_primeCounting n)
  have hcode (j : ℕ) (h : code j ≤ n) : code j ∈ K :=
    mem_image.mpr ⟨(primeIndex j).val,Nat.mem_primesLE.mpr ⟨by unfold code at h; omega,
      (primeIndex j).property⟩,rfl⟩
  have h1 : initialSegment (base c) n ⊆ initialSegment (family c A) n ∪ K := by
    intro k hm
    obtain ⟨hb,he⟩ := (mem_cut ..).1 hm
    by_cases hs : k ∈ Set.range code
    · obtain ⟨j,rfl⟩ := hs; exact mem_union_right _ (hcode _ hb.2)
    · exact mem_union_left _ ((mem_cut ..).2 ⟨hb,Or.inr (Or.inl ⟨he,hs⟩)⟩)
  have h2 : initialSegment (family c A) n ⊆ (initialSegment (base c) n ∪ K) ∪ n.primesLE := by
    intro k hm
    obtain ⟨hb,hp | ⟨he,_⟩ | ⟨j,_,rfl⟩⟩ := (mem_cut ..).1 hm
    · exact mem_union_right _ (Nat.mem_primesLE.mpr ⟨hb.2,hp⟩)
    · exact mem_union_left _ (mem_union_left _ ((mem_cut ..).2 ⟨hb,he⟩))
    · exact mem_union_left _ (mem_union_right _ (hcode j hb.2))
  have hx := (card_le_card h1).trans (card_union_le ..)
  have hy := (card_le_card h2).trans (card_union_le ..)
  have hz := card_union_le (initialSegment (base c) n) K
  rw [Nat.primesLE_card_eq_primeCounting] at hy
  omega

private lemma family_density {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1/2) (A : Set ℕ) :
    HasNaturalDensity (family (2*d) A) d := by
  have hlow : Tendsto (fun n : ℕ => d - 2*(1/(n:ℝ)) - (n.primeCounting:ℝ)/n) atTop (𝓝 d) := by
    simpa using ((tendsto_const_nhds (x:=d)).sub
      ((tendsto_const_nhds (x:=(2:ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat)).sub prime_density_zero
  have hhigh : Tendsto (fun n : ℕ => d+2*((n.primeCounting:ℝ)/n)) atTop (𝓝 d) := by
    simpa using (tendsto_const_nhds (x:=d)).add ((tendsto_const_nhds (x:=(2:ℝ))).mul prime_density_zero)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  all_goals
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨h1,h2⟩ := family_bounds (2*d) A n
    rw [base_card (by positivity) (by linarith)] at h1 h2
    have hf := Nat.floor_le (show 0≤(2*d)*((n/2:ℕ):ℝ) by positivity)
    have hg := Nat.lt_floor_add_one ((2*d)*((n/2:ℕ):ℝ))
    have hx : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    have hy : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    have hz : (0:ℝ) < n := by exact_mod_cast hn
    have ha : (⌊2*d*((n/2:ℕ):ℝ)⌋₊:ℝ) ≤ ((initialSegment (family (2*d) A) n).card:ℝ) + n.primeCounting := by exact_mod_cast h1
    have hb : ((initialSegment (family (2*d) A) n).card:ℝ) ≤ (⌊2*d*((n/2:ℕ):ℝ)⌋₊:ℝ) + 2*n.primeCounting := by exact_mod_cast h2
    field_simp
    try rw [mul_comm d 2]
    nlinarith [mul_le_mul_of_nonneg_right hx hd,mul_le_mul_of_nonneg_right hy hd]

/-- At each prescribed density there are continuum many mutually distinct witnesses. -/
theorem continuum_at_each_density {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1/2) :
    ∃ F : Set ℕ → Set ℕ, Function.Injective F ∧
      ∀ A, IsSpectral (F A) ∧ HasNaturalDensity (F A) d :=
  ⟨family (2*d),family_inj _,fun A => ⟨family_spectral _ A,family_density hd hu A⟩⟩

#print axioms continuum_at_each_density
end SpectralDensities
