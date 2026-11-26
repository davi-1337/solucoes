import Solution

/-! A maximal extension of the explicit half-density spectral set.
    The proof uses agreement on finite prefixes and classical choice. -/
noncomputable section
open SpectralSet
namespace MaximalSpectral

def Agree (S T : Set ℕ) (n : ℕ) := ∀ k < n, k ∈ S ↔ k ∈ T
def Eligible (S : Set ℕ) := IsSpectral S ∧ witness ⊆ S

private def step (S : Set ℕ) (n : ℕ) : Set ℕ := by
  classical
  exact if h : ∃ T, Eligible T ∧ Agree S T n ∧ n ∈ T then h.choose else S

private def stage : ℕ → Set ℕ
  | 0 => witness
  | n+1 => step (stage n) n

private lemma step_spec {S : Set ℕ} (hS : Eligible S) (n : ℕ) :
    Eligible (step S n) ∧ Agree S (step S n) n := by
  classical
  unfold step
  split
  next h => exact ⟨h.choose_spec.1,h.choose_spec.2.1⟩
  next => exact ⟨hS,fun _ _ => Iff.rfl⟩

private lemma eligible_stage : ∀ n, Eligible (stage n)
  | 0 => ⟨witness_spectral, Set.Subset.rfl⟩
  | n+1 => (step_spec (eligible_stage n) n).1

private lemma stable {k m : ℕ} (h : k < m) :
    k ∈ stage (k+1) ↔ k ∈ stage m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he : k = m
    · subst m; rfl
    · exact (ih (by omega)).trans ((step_spec (eligible_stage m) m).2 k (by omega))

def maximalSet : Set ℕ := {k | k ∈ stage (k+1)}

private lemma agree_final (m : ℕ) : Agree maximalSet (stage m) m :=
  fun _ hk => stable hk

theorem maximalSet_spectral : IsSpectral maximalSet := by
  refine ⟨fun k hk => (eligible_stage (k+1)).1.1 k hk,
    fun p hp => (eligible_stage (p+1)).1.2.1 p hp, ?_⟩
  intro n
  have he : initialSegment maximalSet n = initialSegment (stage (n+1)) n := by
    classical
    ext k
    have hm (S : Set ℕ) : k ∈ initialSegment S n ↔ (0 < k ∧ k ≤ n) ∧ k ∈ S := by
      change k ∈ (Finset.Ioc 0 n).filter _ ↔ _
      rw [Finset.mem_filter, Finset.mem_Ioc]
    rw [hm, hm]
    by_cases h : k ≤ n
    · rw [(agree_final (n+1)) k (by omega)]
    · simp [h]
  exact (congrArg (fun s => nonnegCount (adjacency_hermitian s)) he).trans
    ((eligible_stage (n+1)).1.2.2 n)

theorem witness_subset : witness ⊆ maximalSet := fun k hk => (eligible_stage (k+1)).2 hk

theorem maximalSet_maximal {T : Set ℕ} (hT : IsSpectral T) (h : maximalSet ⊆ T) :
    T = maximalSet := by
  apply Set.Subset.antisymm _ h
  by_contra hn
  have ex : ∃ k, k ∈ T ∧ k ∉ maximalSet := Set.not_subset.mp hn
  classical
  let k := Nat.find ex
  have hk : k ∈ T ∧ k ∉ maximalSet := Nat.find_spec ex
  have ha : Agree (stage k) T k := by
    intro j hj
    rw [← agree_final k j hj]
    exact ⟨fun hh => h hh, fun hh => by
      by_contra hh'
      exact (Nat.find_min ex hj) ⟨hh, hh'⟩⟩
  have good : ∃ U, Eligible U ∧ Agree (stage k) U k ∧ k ∈ U :=
    ⟨T, ⟨hT, witness_subset.trans h⟩, ha, hk.1⟩
  apply hk.2
  change k ∈ step (stage k) k
  simp only [step, dite_eq_left good]
  exact good.choose_spec.2.2

#print axioms maximalSet_maximal
end MaximalSpectral
