import SpectralDensities

/-! A spectral set with different limits at alternating factorial cutoffs. -/
noncomputable section
open Finset Filter SpectralSet SpectralDensities
open scoped Topology Classical
namespace OscillatingSpectral

def cutoff (k : ℕ) := (k+2).factorial
private lemma positive (k : ℕ) : 0 < cutoff k := Nat.factorial_pos _
private lemma next (k : ℕ) : cutoff (k+1) = (k+3)*cutoff k := Nat.factorial_succ _
private lemma increasing : StrictMono cutoff := by
  apply strictMono_nat_of_lt_succ
  intro k; rw [next]; nlinarith [positive k]

def oscillating : Set ℕ := {x | x.Prime ∨ (0 < x ∧ 2 ∣ x ∧
  ∃ k, Even k ∧ cutoff k < x ∧ x ≤ cutoff (k+1))}

private lemma sub_witness : oscillating ⊆ witness := by
  rintro x (hp | ⟨hx,hd,_⟩)
  · exact ⟨hp.pos,Or.inr hp⟩
  · exact ⟨hx,Or.inl hd⟩

theorem spectral : IsSpectral oscillating := hereditary witness_spectral sub_witness (fun _ hp => Or.inl hp)

private lemma mem_cut (S : Set ℕ) (k n : ℕ) :
    k ∈ initialSegment S n ↔ (0 < k ∧ k ≤ n) ∧ k ∈ S := by
  change k ∈ (Ioc 0 n).filter _ ↔ _; rw [mem_filter,mem_Ioc]

private lemma full {k : ℕ} (hk : Even k) :
    cutoff (k+1)/2 ≤ (initialSegment oscillating (cutoff (k+1))).card + cutoff k := by
  let n := cutoff (k+1)
  have hs : (Ioc 0 n).filter (2 ∣ ·) ⊆ initialSegment oscillating n ∪ Ioc 0 (cutoff k) := by
    intro x hx
    obtain ⟨hb,hd⟩ := mem_filter.mp hx
    obtain ⟨hpos,hle⟩ := mem_Ioc.mp hb
    by_cases ho : x ≤ cutoff k
    · exact mem_union_right _ (mem_Ioc.mpr ⟨hpos,ho⟩)
    · exact mem_union_left _ ((mem_cut ..).2 ⟨⟨hpos,hle⟩,
        Or.inr ⟨hpos,hd,k,hk,by omega,hle⟩⟩)
  simpa [Nat.Ioc_filter_dvd_card_eq_div] using (card_le_card hs).trans (card_union_le ..)

private lemma empty {k : ℕ} (hk : ¬Even k) :
    (initialSegment oscillating (cutoff (k+1))).card ≤ (cutoff (k+1)).primeCounting + cutoff k := by
  let n := cutoff (k+1)
  have hs : initialSegment oscillating n ⊆ n.primesLE ∪ Ioc 0 (cutoff k) := by
    intro x hx
    obtain ⟨⟨hpos,hle⟩, hp | ⟨_,_,j,hj,hlo,hhi⟩⟩ := (mem_cut ..).1 hx
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨hle,hp⟩)
    · have hjk : j < k := by
        by_contra! hn
        have hne : k ≠ j := fun he => hk (he ▸ hj)
        have hmono := increasing.monotone (show k+1 ≤ j by omega)
        dsimp [n] at hle; omega
      exact mem_union_right _ (mem_Ioc.mpr ⟨hpos,hhi.trans (increasing.monotone (by omega))⟩)
  simpa [Nat.primesLE_card_eq_primeCounting] using (card_le_card hs).trans (card_union_le ..)

def fraction (n : ℕ) := ((initialSegment oscillating n).card : ℝ)/n

private lemma ratio_zero : Tendsto (fun k : ℕ => (cutoff k : ℝ) / cutoff (k+1)) atTop (𝓝 0) := by
  apply ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 3)).congr
  intro k
  change 1 / ((k+3:ℕ):ℝ) = _
  rw [next,Nat.cast_mul]
  have hh : (cutoff k:ℝ) ≠ 0 := by exact_mod_cast (positive k).ne'
  field_simp

private lemma idx0 : StrictMono (fun j : ℕ => 2*j) := fun _ _ h => by dsimp; omega
private lemma idx1 : StrictMono (fun j : ℕ => 2*j+1) := fun _ _ h => by dsimp; omega
private lemma tails (g : ℕ → ℕ) (hg : StrictMono g) : Tendsto (fun j => cutoff (g j+1)) atTop atTop :=
  increasing.tendsto_atTop.comp ((tendsto_add_atTop_nat 1).comp hg.tendsto_atTop)

theorem full_limit : Tendsto (fun j : ℕ => fraction (cutoff (2*j+1))) atTop (𝓝 (1/2)) := by
  have hlow := (tendsto_const_nhds (x:=(1/2:ℝ))).sub (ratio_zero.comp idx0.tendsto_atTop)
  have hup := witness_density.comp (tails _ idx0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlow) hup
  · filter_upwards with j
    let k := 2*j
    have he := full (k:=k) (by exact ⟨j,by dsimp [k]; omega⟩)
    have hd : 2 ∣ cutoff (k+1) := Nat.dvd_factorial (by decide) (by omega)
    have heq : ((cutoff (k+1)/2:ℕ):ℝ) = (cutoff (k+1):ℝ)/2 := Nat.cast_div_charZero hd
    have hc : ((cutoff (k+1)/2:ℕ):ℝ) ≤ ((initialSegment oscillating (cutoff (k+1))).card:ℝ)+(cutoff k:ℝ) := by exact_mod_cast he
    rw [heq] at hc
    have hz : (0:ℝ) < cutoff (k+1) := by exact_mod_cast positive (k+1)
    change (2:ℝ)⁻¹-(cutoff k:ℝ)/cutoff (k+1) ≤ ((initialSegment oscillating (cutoff (k+1))).card:ℝ)/cutoff (k+1)
    rw [← one_div (2:ℝ)]
    field_simp; linarith
  · filter_upwards with j
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (show initialSegment oscillating (cutoff (2*j+1)) ⊆ initialSegment witness _ by
      intro x hx; obtain ⟨ha,hb⟩ := (mem_cut ..).1 hx; exact (mem_cut ..).2 ⟨ha,sub_witness hb⟩)

theorem empty_limit : Tendsto (fun j : ℕ => fraction (cutoff (2*j+1+1))) atTop (𝓝 0) := by
  have hup := (prime_density_zero.comp (tails _ idx1)).add (ratio_zero.comp idx1.tendsto_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) (by simpa using hup)
  · filter_upwards with j; dsimp [fraction]; positivity
  · filter_upwards with j
    let k := 2*j+1
    have he := empty (k:=k) (by rintro ⟨a,ha⟩; dsimp [k] at ha; omega)
    change ((initialSegment oscillating (cutoff (k+1))).card:ℝ)/_ ≤
      ((cutoff (k+1)).primeCounting:ℝ)/cutoff (k+1) + (cutoff k:ℝ)/cutoff (k+1)
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast he

theorem no_density : ¬∃ d, HasNaturalDensity oscillating d := by
  rintro ⟨d,hd⟩
  have h1 := tendsto_nhds_unique full_limit (hd.comp (tails _ idx0))
  have h2 := tendsto_nhds_unique empty_limit (hd.comp (tails _ idx1))
  linarith

#print axioms no_density
end OscillatingSpectral
