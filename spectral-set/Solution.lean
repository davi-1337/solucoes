import Mathlib

/-! A positive-density spectral set in the sense of Fajtlowicz (April 1994). -/
noncomputable section
open Finset Matrix Filter Asymptotics
open scoped Matrix Topology
namespace SpectralSet

variable {V : Type*} [Fintype V] [DecidableEq V]
lemma quad_eval (A : Matrix V V ℝ) (x : V → ℝ) :
    A.toQuadraticForm' x = x ⬝ᵥ A *ᵥ x := Matrix.toLinearMap₂'_apply' _ _ _

/-- Count real eigenvalues with their multiplicities, including zero. -/
def nonnegCount {A : Matrix V V ℝ} (h : A.IsHermitian) :=
  {i | 0 ≤ h.eigenvalues i}.ncard

lemma diagonal_equivalent {A : Matrix V V ℝ} (h : A.IsHermitian) :
    QuadraticMap.Equivalent (QuadraticMap.weightedSumSquares ℝ h.eigenvalues) A.toQuadraticForm' := by
  let U : Matrix V V ℝ := h.eigenvectorUnitary
  have hs : (star U) = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial _
  have hL : Uᵀ * U = 1 := hs ▸ Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hR : U * Uᵀ = 1 := hs ▸ Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hd : Uᵀ * A * U = diagonal h.eigenvalues := by
    simpa only [Unitary.conjStarAlgAut_star_apply, ← hs, U, Function.comp_def,
      RCLike.ofReal_real_eq_id, id_eq] using h.conjStarAlgAut_star_eigenvectorUnitary
  let e : (V → ℝ) ≃ₗ[ℝ] (V → ℝ) :=
    { Matrix.mulVecLin U with
      invFun := fun x => Uᵀ *ᵥ x
      left_inv := fun x => by change Uᵀ *ᵥ U *ᵥ x = x; rw [mulVec_mulVec, hL, one_mulVec]
      right_inv := fun x => by change U *ᵥ Uᵀ *ᵥ x = x; rw [mulVec_mulVec, hR, one_mulVec] }
  refine ⟨{ e with map_app' := ?_ }⟩
  intro x
  change A.toQuadraticForm' (U *ᵥ x) = _
  rw [quad_eval, dotProduct_comm, ← dotProduct_transpose_mulVec,
    mulVec_mulVec, mulVec_mulVec, hd]
  simp [QuadraticMap.weightedSumSquares_apply, dotProduct, Matrix.mulVec_diagonal, mul_comm, mul_assoc]

private lemma neg_index {A : Matrix V V ℝ} (h : A.IsHermitian) :
    sigNeg A.toQuadraticForm' = {i | h.eigenvalues i < 0}.ncard :=
  QuadraticForm.sigNeg_of_equiv_weightedSumSquares (diagonal_equivalent h).symm

lemma count_add_sigNeg {A : Matrix V V ℝ} (h : A.IsHermitian) :
    nonnegCount h + sigNeg A.toQuadraticForm' = Fintype.card V := by
  rw [neg_index h, nonnegCount]
  convert Set.ncard_add_ncard_compl {i | 0 ≤ h.eigenvalues i} using 1 <;> simp [Set.compl_ofPred]


/-- An independent set gives a zero restriction of the adjacency form. -/
lemma independent_bound {A : Matrix V V ℝ} (h : A.IsHermitian)
    (P : Set V) (hP : ∀ i ∈ P, ∀ j ∈ P, A i j = 0) :
    P.ncard ≤ nonnegCount h := by
  have hz : ∀ x ∈ Pi.spanSubset ℝ P, (-A.toQuadraticForm') x ≤ 0 := by
    intro x hx
    suffices A.toQuadraticForm' x = 0 by simp [this]
    rw [quad_eval]
    unfold dotProduct Matrix.mulVec
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ P
    · apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j ∈ P
      · simp [hP i hi j hj]
      · simp [Pi.mem_spanSubset_iff.mp hx j hj]
    · simp [Pi.mem_spanSubset_iff.mp hx i hi]
  have hb := QuadraticForm.sigPos_add_finrank_le_of_nonpos hz
  rw [sigPos_neg, Pi.dim_spanSubset, Module.finrank_pi] at hb
  have := count_add_sigNeg h
  omega

private lemma clique_eval {A : Matrix V V ℝ} {C : Set V}
    (hC : ∀ i ∈ C, ∀ j ∈ C, A i j = if i = j then 0 else 1)
    (x : V → ℝ) (hx : x ∈ Pi.spanSubset ℝ C) (hs : ∑ i, x i = 0) :
    A.toQuadraticForm' x = -(∑ i, x i * x i) := by
  rw [quad_eval, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change x i * (∑ j, A i j * x j) = -(x i * x i)
  by_cases hi : i ∈ C
  · have he : ∀ j, A i j * x j = x j - (if j = i then x j else 0) := by
      intro j
      by_cases hj : j ∈ C
      · by_cases hij : i = j
        · subst j; simp [hC i hi i hi]
        · simp [hC i hi j hj, hij, Ne.symm hij]
      · simp [Pi.mem_spanSubset_iff.mp hx j hj]
    simp_rw [he]
    simp [Finset.sum_sub_distrib, hs]
  · simp [Pi.mem_spanSubset_iff.mp hx i hi]

/-- A clique gives a strictly negative subspace of codimension at most one
inside its coordinate space. -/
private lemma clique_bound {A : Matrix V V ℝ} (_h : A.IsHermitian)
    (C : Set V) (hC : ∀ i ∈ C, ∀ j ∈ C, A i j = if i = j then 0 else 1) :
    C.ncard ≤ sigNeg A.toQuadraticForm' + 1 := by
  let W := Pi.spanSubset ℝ C
  let total : W →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, (x : V → ℝ) i
      map_add' := by intro x y; simp [Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [Finset.mul_sum] }
  let K := (LinearMap.ker total).map W.subtype
  have hd : Module.finrank ℝ K = Module.finrank ℝ (LinearMap.ker total) :=
    Submodule.finrank_map_subtype_eq _ _
  have hn : ((-A.toQuadraticForm').restrict K).PosDef := by
    rintro ⟨x, hx⟩ hx0
    obtain ⟨w, hw, rfl⟩ := hx
    change 0 < -A.toQuadraticForm' (w : V → ℝ)
    rw [clique_eval hC _ w.property (show ∑ i, (w : V → ℝ) i = 0 from hw), neg_neg]
    apply Finset.sum_pos' (fun i _ => mul_self_nonneg _)
    have hw0 : (w : V → ℝ) ≠ 0 := by
      intro he
      apply hx0
      exact Subtype.ext he
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
    exact ⟨i, mem_univ _, mul_self_pos.mpr hi⟩
  have hr := total.finrank_range_add_finrank_ker
  have hc : Module.finrank ℝ (LinearMap.range total) ≤ 1 := by
    simpa using (LinearMap.range total).finrank_le
  have ha := le_sigNeg_of_negDef (Q := A.toQuadraticForm') hn
  rw [hd] at ha
  change _ + _ = Module.finrank ℝ (Pi.spanSubset ℝ C) at hr
  rw [Pi.dim_spanSubset] at hr
  omega


def witness : Set ℕ := {k | 0 < k ∧ (2 ∣ k ∨ k.Prime)}

open scoped Classical in
def initialSegment (S : Set ℕ) (n : ℕ) : Finset ℕ :=
  (Ioc 0 n).filter (· ∈ S)

private lemma mem_initialSegment (S : Set ℕ) (k n : ℕ) :
    k ∈ initialSegment S n ↔ k ∈ Ioc 0 n ∧ k ∈ S := by classical exact Finset.mem_filter

/-- Adjacency for the noncoprime graph; the diagonal is zero. -/
def adjacency (s : Finset ℕ) : Matrix (↥s) (↥s) ℝ :=
  fun i j => if i ≠ j ∧ ¬ Nat.Coprime i.val j.val then 1 else 0

theorem adjacency_hermitian (s : Finset ℕ) : (adjacency s).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, adjacency]
  simp only [show (j ≠ i) ↔ (i ≠ j) from ne_comm,
    show Nat.Coprime j.val i.val ↔ Nat.Coprime i.val j.val from Nat.coprime_comm]

def IsSpectral (S : Set ℕ) : Prop :=
  (∀ k ∈ S, 1 < k) ∧ (∀ p, p.Prime → p ∈ S) ∧
    ∀ n, nonnegCount (adjacency_hermitian (initialSegment S n)) = n.primeCounting

private def evens (n : ℕ) : Finset ℕ := (Ioc 0 n).filter (2 ∣ ·)

private lemma prefix_eq (n : ℕ) : initialSegment witness n = n.primesLE ∪ evens n := by
  classical
  ext k
  simp only [mem_initialSegment, witness, evens, mem_union, mem_filter, mem_Ioc,
    Set.mem_ofPred_eq, Nat.mem_primesLE]
  have := Nat.Prime.pos (p := k)
  tauto

private lemma intersection_eq {n : ℕ} (hn : 2 ≤ n) :
    n.primesLE ∩ evens n = {2} := by
  ext k
  simp only [mem_inter, Nat.mem_primesLE, evens, mem_filter, mem_Ioc, mem_singleton]
  constructor
  · rintro ⟨⟨_, hp⟩, _, hd⟩
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  · rintro rfl
    exact ⟨⟨hn, Nat.prime_two⟩, ⟨by decide, hn⟩, dvd_rfl⟩

private lemma prefix_card {n : ℕ} (hn : 2 ≤ n) :
    (initialSegment witness n).card + 1 = n.primeCounting + n / 2 := by
  have h := Finset.card_union_add_card_inter n.primesLE (evens n)
  rwa [← prefix_eq, intersection_eq hn, card_singleton, Nat.primesLE_card_eq_primeCounting,
    evens, Nat.Ioc_filter_dvd_card_eq_div] at h

lemma inside_card {a s : Finset ℕ} (ha : a ⊆ s) :
    ({i : ↥s | i.val ∈ a} : Set ↥s).ncard = a.card := by
  rw [← Set.ncard_image_of_injective _ (Subtype.val_injective)]
  have he : Subtype.val '' {i : ↥s | i.val ∈ a} = (a : Set ℕ) := by
    ext k
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hk; exact ⟨⟨k, ha hk⟩, hk, rfl⟩
  simp [he]

/-- The Fajtlowicz equality holds at every cutoff. -/
theorem spectral_at_every_cutoff (n : ℕ) :
    nonnegCount (adjacency_hermitian (initialSegment witness n)) = n.primeCounting := by
  let s := initialSegment witness n
  let P : Set ↥s := {i | i.val ∈ n.primesLE}
  let C : Set ↥s := {i | i.val ∈ evens n}
  have hP : P.ncard = n.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply inside_card
    rw [show s = n.primesLE ∪ evens n from prefix_eq n]
    exact Finset.subset_union_left
  have hC : C.ncard = n / 2 := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div n 2]
    apply inside_card (a := evens n)
    rw [show s = n.primesLE ∪ evens n from prefix_eq n]
    exact Finset.subset_union_right
  have hl := independent_bound (adjacency_hermitian s) P (by
    intro i hi j hj
    have hpi := (Nat.mem_primesLE.mp (show i.val ∈ n.primesLE from hi)).2
    have hpj := (Nat.mem_primesLE.mp (show j.val ∈ n.primesLE from hj)).2
    by_cases hij : i = j
    · simp [adjacency, hij]
    · have hc := (Nat.coprime_primes hpi hpj).mpr (fun h => hij (Subtype.ext h))
      simp [adjacency, hc])
  have hu := clique_bound (adjacency_hermitian s) C (by
    intro i hi j hj
    have hdi := (Finset.mem_filter.mp (show i.val ∈ evens n from hi)).2
    have hdj := (Finset.mem_filter.mp (show j.val ∈ evens n from hj)).2
    have hc : ¬Nat.Coprime i.val j.val := by
      intro hg
      have hd := Nat.dvd_gcd hdi hdj
      rw [hg.gcd_eq_one] at hd
      exact (by decide : ¬ 2 ∣ 1) hd
    by_cases hij : i = j <;> simp [adjacency, hij, hc])
  rw [hP] at hl
  rw [hC] at hu
  have ht := count_add_sigNeg (adjacency_hermitian s)
  rw [Fintype.card_coe] at ht
  change nonnegCount (adjacency_hermitian s) = _
  by_cases hn : 2 ≤ n
  · have hn' : s.card + 1 = n.primeCounting + n / 2 := prefix_card hn
    omega
  · have hs : s = ∅ := by
      ext k
      simp only [s, mem_initialSegment, witness, mem_Ioc, Set.mem_ofPred_eq, notMem_empty,
        iff_false]
      rintro ⟨⟨hk, hkn⟩, _, hd | hp⟩
      · omega
      · have := hp.two_le; omega
    have hc0 : s.card = 0 := by simp [hs]
    omega

theorem witness_spectral : IsSpectral witness := by
  refine ⟨?_, fun p hp => ⟨hp.pos, Or.inr hp⟩, spectral_at_every_cutoff⟩
  rintro k ⟨hk, hd | hp⟩
  · omega
  · exact hp.one_lt


def HasNaturalDensity (S : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun n : ℕ => ((initialSegment S n).card : ℝ) / (n : ℝ)) atTop (𝓝 d)

private lemma prime_density_zero :
    Tendsto (fun n : ℕ => (n.primeCounting : ℝ) / n) atTop (𝓝 0) := by
  have he := Nat.isEquivalent_primeCounting.div
    (IsEquivalent.refl : (fun x : ℝ => x) ~[atTop] (fun x : ℝ => x))
  have hz : Tendsto (fun x : ℝ => (x / Real.log x) / x) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    change (Real.log x)⁻¹ = x / Real.log x / x
    field_simp [(Real.log_pos hx).ne', (show x ≠ 0 by linarith)]
  have hr := he.symm.tendsto_nhds hz
  simpa [Function.comp_def] using hr.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem witness_density : HasNaturalDensity witness (1 / 2) := by
  have ha : Tendsto (fun n : ℕ => (1/2 : ℝ) - 2 * (1 / (n : ℝ))) atTop (𝓝 (1/2)) := by
    simpa using (tendsto_const_nhds (x := (1/2 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat)
  have hb : Tendsto (fun n : ℕ => (1/2 : ℝ) + (n.primeCounting : ℝ) / n) atTop (𝓝 (1/2)) := by
    simpa using (tendsto_const_nhds (x := (1/2 : ℝ))).add prime_density_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb
  all_goals
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hc : ((initialSegment witness n).card : ℝ) + 1 = (n.primeCounting : ℝ) + ((n/2 : ℕ) : ℝ) :=
      by exact_mod_cast prefix_card hn
    have hlow : (n : ℝ) ≤ 2 * ((n/2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * (n/2) + 1 by omega)
    have hhigh : 2 * ((n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * (n/2) ≤ n by omega)
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n.primeCounting]

/-- The positive-density question following WoW item 470, with exact density. -/
theorem positive_density_spectral_set :
    ∃ S : Set ℕ, IsSpectral S ∧ HasNaturalDensity S (1/2) ∧ (0 : ℝ) < 1/2 :=
  ⟨witness, witness_spectral, witness_density, by norm_num⟩

#print axioms positive_density_spectral_set

end SpectralSet
