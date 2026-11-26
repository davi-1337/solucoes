import Solution

/-! Greedy maximality using the actual eigenvalue test at each finite cutoff. -/
noncomputable section
open Finset Matrix SpectralSet
open scoped Matrix Classical
set_option maxHeartbeats 1200000
namespace SpectralGreedy

def eta (s : Finset ℕ) := nonnegCount (adjacency_hermitian s)

private theorem witnesses {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (h : A.IsHermitian) :
    ∃ W : Submodule ℝ (V → ℝ), Module.finrank ℝ W = nonnegCount h ∧
      ∀ x ∈ W, 0 ≤ A.toQuadraticForm' x := by
  obtain ⟨e⟩ := diagonal_equivalent h
  let I : Set V := {i | 0 ≤ h.eigenvalues i}
  let D := Pi.spanSubset ℝ I
  refine ⟨D.map e.toLinearEquiv.toLinearMap, ?_, ?_⟩
  · rw [e.toLinearEquiv.finrank_map_eq]; exact Pi.dim_spanSubset (R := ℝ) (s := I)
  · rintro _ ⟨v, hv, rfl⟩
    rw [show e.toLinearEquiv.toLinearMap v = e v from rfl, e.map_app]
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    apply sum_nonneg
    intro i _
    by_cases hi : i ∈ I
    · exact mul_nonneg hi (mul_self_nonneg _)
    · simp [Pi.mem_spanSubset_iff.mp hv i hi]

private theorem include_form {s t : Finset ℕ} (hst : s ⊆ t) :
    ∃ f : (↥s → ℝ) →ₗ[ℝ] (↥t → ℝ), Function.Injective f ∧
      ∀ x, (adjacency t).toQuadraticForm' (f x) = (adjacency s).toQuadraticForm' x := by
  let inc (i : ↥s) : ↥t := ⟨i.val, hst i.property⟩
  let D : Matrix (↥t) (↥s) ℝ := fun i j => if i.val = j.val then 1 else 0
  have row (x : ↥s → ℝ) (i : ↥s) : (D *ᵥ x) (inc i) = x i := by
    change (∑ j, (if i.val = j.val then (1:ℝ) else 0) * x j) = _
    simp
  refine ⟨D.mulVecLin, ?_, ?_⟩
  · intro x y h; funext i
    exact (row x i).symm.trans ((congrFun h (inc i)).trans (row y i))
  · intro x
    have hd : Dᵀ * adjacency t * D = adjacency s := by
      ext i j
      have left (k : ↥t) : (Dᵀ * adjacency t) i k = adjacency t (inc i) k := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (inc i)]
        · change (if i.val = i.val then (1:ℝ) else 0) * _ = _
          simp
        · intro b _ hb
          have hn : b.val ≠ i.val := fun hh => hb (Subtype.ext hh)
          change (if b.val = i.val then (1:ℝ) else 0) * _ = 0
          simp [hn]
        · simp
      rw [Matrix.mul_apply, Finset.sum_eq_single (inc j),left]
      · have hh : inc i = inc j ↔ i = j := ⟨fun he => Subtype.ext (congrArg (fun z : ↥t => z.val) he), congrArg inc⟩
        simp only [D, inc, ite_true, mul_one]
        change (if inc i ≠ inc j ∧ ¬i.val.Coprime j.val then 1 else 0) = _
        simp only [ne_eq,hh,adjacency]
      · intro b _ hb
        have hn : b.val ≠ j.val := fun hh => hb (Subtype.ext hh)
        simp [D,hn]
      · simp
    rw [quad_eval, quad_eval]
    change (D *ᵥ x) ⬝ᵥ adjacency t *ᵥ (D *ᵥ x) = _
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, mulVec_mulVec, mulVec_mulVec, hd]

private theorem indices_mono {s t : Finset ℕ} (hst : s ⊆ t) :
    eta s ≤ eta t ∧ sigNeg (adjacency s).toQuadraticForm' ≤ sigNeg (adjacency t).toQuadraticForm' := by
  obtain ⟨f, hf, hq⟩ := include_form hst
  constructor
  · obtain ⟨W, hw, hn⟩ := witnesses (adjacency_hermitian s)
    have hnn : ∀ x ∈ W.map f, (-(adjacency t).toQuadraticForm') x ≤ 0 := by
      rintro _ ⟨v,hv,rfl⟩
      simpa [hq] using hn v hv
    have hh := QuadraticForm.sigPos_add_finrank_le_of_nonpos hnn
    rw [sigPos_neg, ← (W.equivMapOfInjective f hf).finrank_eq, hw, Module.finrank_pi] at hh
    have := count_add_sigNeg (adjacency_hermitian t)
    unfold eta; omega
  · obtain ⟨W,hw,hn⟩ := exists_finrank_eq_sigNeg_and_negDef (adjacency s).toQuadraticForm'
    have hh : ((-(adjacency t).toQuadraticForm').restrict (W.map f)).PosDef := by
      rintro ⟨_,v,hv,rfl⟩ h0
      have hv0 : (⟨v,hv⟩ : W) ≠ 0 := by
        intro h
        have : v = 0 := congrArg Subtype.val h
        apply h0; apply Subtype.ext; simp [this]
      change 0 < -((adjacency t).toQuadraticForm' (f v))
      rw [hq]; exact hn (⟨v,hv⟩ : W) hv0
    have hb := le_sigNeg_of_negDef (Q := (adjacency t).toQuadraticForm') hh
    rwa [← (W.equivMapOfInjective f hf).finrank_eq,hw] at hb

private theorem primes_bound {s : Finset ℕ} {n : ℕ} (hs : n.primesLE ⊆ s) :
    n.primeCounting ≤ eta s := by
  let P : Set ↥s := {i | i.val ∈ n.primesLE}
  have h := independent_bound (adjacency_hermitian s) P (by
    intro i hi j hj
    have hp := (Nat.mem_primesLE.mp (show i.val ∈ n.primesLE from hi)).2
    have hq := (Nat.mem_primesLE.mp (show j.val ∈ n.primesLE from hj)).2
    by_cases he : i = j
    · simp [adjacency, he]
    · simp [adjacency, (Nat.coprime_primes hp hq).mpr (fun h => he (Subtype.ext h))])
  rwa [show P.ncard = n.primeCounting from (inside_card hs).trans (Nat.primesLE_card_eq_primeCounting n)] at h

def stage : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => if (n+1).Prime ∨ (1 < n+1 ∧ eta (insert (n+1) (stage n)) = (n+1).primeCounting)
    then insert (n+1) (stage n) else stage n

private theorem step_bounds (n : ℕ) : stage n ⊆ stage (n+1) ∧ stage (n+1) ⊆ insert (n+1) (stage n) := by
  rw [stage]; split <;> simp

private theorem stage_bounds (n : ℕ) :
    (∀ k ∈ stage n, 1 < k ∧ k ≤ n) ∧ n.primesLE ⊆ stage n := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    constructor
    · intro k hk
      rw [stage] at hk
      split at hk
      next h =>
        rcases mem_insert.mp hk with rfl | hm
        · exact ⟨h.elim Nat.Prime.one_lt And.left, le_rfl⟩
        · exact ⟨(ih.1 k hm).1, (ih.1 k hm).2.trans (by omega)⟩
      next => exact ⟨(ih.1 k hk).1,(ih.1 k hk).2.trans (by omega)⟩
    · intro k hk
      obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hk
      by_cases he : k = n+1
      · subst k; simp [stage, hp]
      · exact (step_bounds n).1 (ih.2 (Nat.mem_primesLE.mpr ⟨by omega,hp⟩))

theorem stage_count (n : ℕ) : eta (stage n) = n.primeCounting := by
  induction n with
  | zero =>
    have h := count_add_sigNeg (adjacency_hermitian (stage 0))
    have h0 : Fintype.card ↥(stage 0) = 0 := by rw [Fintype.card_coe]; rfl
    rw [h0] at h
    have hp : Nat.primeCounting 0 = 0 := rfl
    unfold eta; omega
  | succ n ih =>
    have hpc := Nat.primesLE_succ n
    have ha : n+1 ∉ stage n := fun h => (by have := (stage_bounds n).1 _ h; omega)
    by_cases hp : (n+1).Prime
    · have hst : stage (n+1) = insert (n+1) (stage n) := by simp [stage, hp]
      have hprime : (n+1).primeCounting = n.primeCounting + 1 := by
        rw [← Nat.primesLE_card_eq_primeCounting, hpc, ite_eq_left hp, card_insert_of_notMem,
          Nat.primesLE_card_eq_primeCounting]
        simp [Nat.mem_primesLE]
      have hu := (indices_mono (step_bounds n).1).2
      have hlo := primes_bound (stage_bounds (n+1)).2
      have h1 := count_add_sigNeg (adjacency_hermitian (stage n))
      have h2 := count_add_sigNeg (adjacency_hermitian (stage (n+1)))
      rw [Fintype.card_coe] at h1 h2
      rw [show (stage (n+1)).card = (stage n).card + 1 by rw [hst,card_insert_of_notMem ha]] at h2
      unfold eta at *; omega
    · have hprime : (n+1).primeCounting = n.primeCounting := by
        rw [← Nat.primesLE_card_eq_primeCounting,hpc,ite_eq_right hp,Nat.primesLE_card_eq_primeCounting]
      rw [stage]
      split
      next h => exact (h.resolve_left hp).2
      next => exact ih.trans hprime.symm

def greedySet : Set ℕ := {k | k ∈ stage k}

private theorem stable {k n : ℕ} (h : k ≤ n) : k ∈ stage k ↔ k ∈ stage n := by
  induction n with
  | zero => have := Nat.eq_zero_of_le_zero h; subst k; rfl
  | succ n ih =>
    by_cases he : k = n+1
    · subst k; rfl
    · constructor
      · intro hk; exact (step_bounds n).1 ((ih (by omega)).1 hk)
      · intro hk
        exact (ih (by omega)).2 ((mem_insert.mp ((step_bounds n).2 hk)).resolve_left he)

theorem greedy_prefix (n : ℕ) : initialSegment greedySet n = stage n := by
  classical
  ext k
  have ht : k ∈ initialSegment greedySet n ↔ (0 < k ∧ k ≤ n) ∧ k ∈ stage k := by
    change k ∈ (Ioc 0 n).filter _ ↔ _
    rw [mem_filter,mem_Ioc]; rfl
  rw [ht]
  constructor
  · rintro ⟨⟨_,hk⟩,hm⟩; exact (stable hk).1 hm
  · intro hk
    have h := (stage_bounds n).1 k hk
    exact ⟨⟨by omega,h.2⟩,(stable h.2).2 hk⟩

theorem greedy_spectral : IsSpectral greedySet := by
  refine ⟨fun k hk => ((stage_bounds k).1 k hk).1,
    fun p hp => (stage_bounds p).2 (Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩), ?_⟩
  intro n
  exact (congrArg eta (greedy_prefix n)).trans (stage_count n)

theorem greedy_maximal {T : Set ℕ} (ht : IsSpectral T) (hs : greedySet ⊆ T) : T = greedySet := by
  apply Set.Subset.antisymm _ hs
  intro k hk
  by_contra hnot
  have hpos := ht.1 k hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hreject : eta (insert (n+1) (stage n)) ≠ (n+1).primeCounting := by
    intro h
    apply hnot
    change n+1 ∈ stage (n+1)
    simp [stage, h, hpos]
  have hlo := primes_bound (n := n+1) (s := insert (n+1) (stage n))
    ((stage_bounds (n+1)).2.trans (step_bounds n).2)
  have hsub : insert (n+1) (stage n) ⊆ initialSegment T (n+1) := by
    intro j hj
    have memT (hj' : j ∈ T) (hl : j ≤ n+1) : j ∈ initialSegment T (n+1) := by
      change j ∈ (Ioc 0 (n+1)).filter _
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by have := ht.1 _ hj'; omega,hl⟩,hj'⟩
    rcases mem_insert.mp hj with rfl | hm
    · exact memT hk le_rfl
    · have hb := ((stage_bounds n).1 _ hm).2
      exact memT (hs ((stable hb).2 hm)) (by omega)
  have hu := (indices_mono hsub).1
  have he : eta (initialSegment T (n+1)) = (n+1).primeCounting := ht.2.2 _
  omega

#print axioms greedy_spectral
#print axioms greedy_maximal
end SpectralGreedy
