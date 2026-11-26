import Mathlib

/-! Reciprocal even-distance weights in the coprime graph, WoW 458. -/
namespace EvenDistance
open Finset
abbrev vertices (n : ℕ) := Icc 2 n
abbrev Vertex (n : ℕ) := ↥(vertices n)

def graph (n : ℕ) : SimpleGraph (Vertex n) where
  Adj x y := x ≠ y ∧ Nat.Coprime x.val y.val
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma universal {n : ℕ} (x : Vertex n) :
    ∃ q : Vertex n, ∀ y : Vertex n, y ≠ q → (graph n).Adj y q := by
  have hx := mem_Icc.mp x.property
  obtain ⟨q, hp, hq, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  let v : Vertex n := ⟨q, mem_Icc.mpr ⟨hp.two_le, by omega⟩⟩
  refine ⟨v, fun y hy => ⟨hy, Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ?_)⟩⟩
  intro hd
  obtain ⟨a, ha⟩ := hd
  have hb := mem_Icc.mp y.property
  have hn : y.val ≠ q := fun h => hy (Subtype.ext h)
  change y.val = q * a at ha
  rcases a with _ | _ | a
  · simp_all
  · simp_all
  · have : 2*q ≤ y.val := by rw [ha]; nlinarith
    omega

theorem even_dist_iff {n : ℕ} (x y : Vertex n) :
    Even ((graph n).dist x y) ↔ ¬Nat.Coprime x.val y.val := by
  by_cases he : x = y
  · subst y
    have hx := mem_Icc.mp x.property
    simp [Nat.Coprime, show x.val ≠ 1 by omega]
  by_cases hc : Nat.Coprime x.val y.val
  · have h := (graph n).edist_eq_one_iff_adj.mpr (show (graph n).Adj x y from ⟨he,hc⟩)
    simp [SimpleGraph.dist, h, hc]
  · obtain ⟨q,hq⟩ := universal x
    have hxq : x ≠ q := by rintro rfl; exact hc (hq y (Ne.symm he)).2.symm
    have hyq : y ≠ q := by rintro rfl; exact hc (hq x he).2
    have h := (graph n).edist_eq_two_iff.mpr
      ⟨he, fun a => hc a.2, q, (graph n).mem_commonNeighbors.mpr ⟨hq x hxq,hq y hyq⟩⟩
    simp [SimpleGraph.dist, h, hc]

def neighborhood (n x : ℕ) := (vertices n).filter (fun y => ¬Nat.Coprime x y)
def fiber (n p : ℕ) := (vertices n).filter (fun x => x.minFac = p)
def weight (n : ℕ) : ℚ := ∑ x ∈ vertices n, 1 / ((neighborhood n x).card : ℚ)

private lemma fiber_sub {n x : ℕ} (hx : x ∈ vertices n) :
    fiber n x.minFac ⊆ neighborhood n x := by
  intro y hy
  obtain ⟨hy, he⟩ := mem_filter.mp hy
  apply mem_filter.mpr ⟨hy, ?_⟩
  intro hc
  have hd := Nat.dvd_gcd (Nat.minFac_dvd x) (he ▸ Nat.minFac_dvd y : x.minFac ∣ y)
  rw [hc.gcd_eq_one] at hd
  have hh := (Nat.minFac_prime (show x ≠ 1 by have := mem_Icc.mp hx; omega)).two_le
  exact (by intro h; have := Nat.le_of_dvd (by decide : 0 < 1) h; omega : ¬x.minFac ∣ 1) hd

theorem weight_le (n : ℕ) : weight n ≤ n.primeCounting := by
  classical
  have maps : ∀ x ∈ vertices n, x.minFac ∈ n.primesLE := by
    intro x hx
    have hh := mem_Icc.mp hx
    exact Nat.mem_primesLE.mpr ⟨(Nat.minFac_le (by omega)).trans hh.2,
      Nat.minFac_prime (by omega)⟩
  unfold weight
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ p ∈ n.primesLE, (1 : ℚ) := by
      apply Finset.sum_le_sum
      intro p hp
      change (∑ x ∈ fiber n p, _) ≤ 1
      have hp' := Nat.mem_primesLE.mp hp
      have hmem : p ∈ fiber n p := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.2.two_le,hp'.1⟩,
        hp'.2.minFac_eq⟩
      have hpos : (0 : ℚ) < (fiber n p).card := by exact_mod_cast Finset.card_pos.mpr ⟨p,hmem⟩
      calc
        _ ≤ ∑ _x ∈ fiber n p, 1 / ((fiber n p).card : ℚ) := by
          apply Finset.sum_le_sum
          intro x hx
          obtain ⟨hy, he⟩ := mem_filter.mp hx
          apply one_div_le_one_div_of_le hpos
          exact_mod_cast Finset.card_le_card (he ▸ fiber_sub hy : fiber n p ⊆ neighborhood n x)
        _ = 1 := by simp [nsmul_eq_mul, hpos.ne']
    _ = _ := by simp [Nat.primesLE_card_eq_primeCounting]

open scoped Classical in
noncomputable def evenNeighbors {n : ℕ} (x : Vertex n) :=
  Finset.univ.filter (fun y : Vertex n => Even ((graph n).dist x y))

theorem evenNeighbors_card {n : ℕ} (x : Vertex n) :
    (evenNeighbors x).card = (neighborhood n x.val).card := by
  classical
  apply Finset.card_bij (fun y _ => y.val)
  · intro y hy
    exact mem_filter.mpr ⟨y.property, (even_dist_iff x y).mp (mem_filter.mp hy).2⟩
  · intro a _ b _ he; exact Subtype.ext he
  · intro b hb
    obtain ⟨hm, hc⟩ := mem_filter.mp hb
    exact ⟨⟨b, hm⟩, mem_filter.mpr ⟨mem_univ _, (even_dist_iff x ⟨b,hm⟩).mpr hc⟩, rfl⟩

noncomputable def graphWeight (n : ℕ) : ℚ := ∑ x : Vertex n, 1 / ((evenNeighbors x).card : ℚ)

theorem graphWeight_eq (n : ℕ) : graphWeight n = weight n := by
  classical
  unfold graphWeight weight
  simp_rw [evenNeighbors_card]
  exact Finset.sum_attach (vertices n) (fun x => (1 : ℚ) / (neighborhood n x).card)

private def classWeight (n : ℕ) : ℚ :=
  ∑ x ∈ vertices n, 1 / ((fiber n x.minFac).card : ℚ)

private theorem classWeight_eq (n : ℕ) : classWeight n = n.primeCounting := by
  have maps : ∀ x ∈ vertices n, x.minFac ∈ n.primesLE := by
    intro x hx
    have hh := mem_Icc.mp hx
    exact Nat.mem_primesLE.mpr ⟨(Nat.minFac_le (by omega)).trans hh.2,
      Nat.minFac_prime (by omega)⟩
  unfold classWeight
  rw [← Finset.sum_fiberwise_of_maps_to maps, ← Nat.primesLE_card_eq_primeCounting]
  calc
    _ = ∑ _p ∈ n.primesLE, (1 : ℚ) := by
      apply Finset.sum_congr rfl
      intro p hp
      change (∑ x ∈ fiber n p, _) = 1
      have hp' := Nat.mem_primesLE.mp hp
      have hmem : p ∈ fiber n p := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.2.two_le,hp'.1⟩,
        hp'.2.minFac_eq⟩
      have hpos : (0 : ℚ) < (fiber n p).card := by exact_mod_cast Finset.card_pos.mpr ⟨p,hmem⟩
      calc
        _ = ∑ _x ∈ fiber n p, 1 / ((fiber n p).card : ℚ) := by
          apply Finset.sum_congr rfl
          intro x hx; rw [(mem_filter.mp hx).2]
        _ = 1 := by simp [nsmul_eq_mul, hpos.ne']
    _ = _ := by simp

theorem graphWeight_le (n : ℕ) : graphWeight n ≤ n.primeCounting :=
  (graphWeight_eq n).trans_le (weight_le n)

theorem graphWeight_lt {n : ℕ} (hn : 6 ≤ n) : graphWeight n < n.primeCounting := by
  rw [graphWeight_eq, ← classWeight_eq]
  apply Finset.sum_lt_sum
  · intro x hx
    have hm : x ∈ fiber n x.minFac := mem_filter.mpr ⟨hx,rfl⟩
    apply one_div_le_one_div_of_le
    · exact_mod_cast Finset.card_pos.mpr ⟨x,hm⟩
    · exact_mod_cast Finset.card_le_card (fiber_sub hx)
  · have h3 : 3 ∈ vertices n := mem_Icc.mpr ⟨by decide,by omega⟩
    have h6 : 6 ∈ vertices n := mem_Icc.mpr ⟨by decide,hn⟩
    refine ⟨3, h3, one_div_lt_one_div_of_lt ?_ ?_⟩
    · have hm : 3 ∈ fiber n (Nat.minFac 3) := mem_filter.mpr ⟨h3,rfl⟩
      exact_mod_cast Finset.card_pos.mpr ⟨3,hm⟩
    · have ht : fiber n (Nat.minFac 3) ⊂ neighborhood n 3 := by
        apply Finset.ssubset_iff_subset_ne.mpr ⟨fiber_sub h3, ?_⟩
        intro he
        have hmem : 6 ∈ neighborhood n 3 := mem_filter.mpr ⟨h6,by decide⟩
        rw [← he] at hmem
        exact (by decide +kernel : Nat.minFac 6 ≠ Nat.minFac 3) (mem_filter.mp hmem).2
      exact_mod_cast Finset.card_lt_card ht

theorem equality_iff {n : ℕ} (hn : 2 ≤ n) : graphWeight n = n.primeCounting ↔ n ≤ 5 := by
  constructor
  · intro he; by_contra! h; exact (graphWeight_lt (by omega : 6 ≤ n)).ne he
  · intro h; rw [graphWeight_eq]; interval_cases n <;> decide +kernel

#print axioms equality_iff

end EvenDistance
