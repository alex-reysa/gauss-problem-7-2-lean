import OMAStatements.S_gauss_group_values_below_seven_halves
import GaussKim
import TruthMines.Results.GaussGroupFunction.Statement
import TruthMines.Results.GaussGroupFunction.Defs
import TruthMines.Results.GaussGroupFunction.ModularGroup
import TruthMines.Results.GaussGroupFunction.PGroupClassification
import TruthMines.Results.GaussGroupFunction.ZGroupFormula

/-!
# Complete Formal Resolution of Problem 7.2 (`arXiv:2611.36760`)

Combines:
1. Alejandro Rey Sanchez, *Accumulation points and small values of the group-theoretical Gauss
   function* (`arXiv:2611.36760v1`), Problem 7.2 (conjecturing the four isomorphism families
   characterizing `f(G) < 3`);
2. Doyeon Kim (`@DoyeonKim3604`, `lefttosolve2/open-math-agents` PR `#374405`, Apache-2.0):
   structural reduction showing that for every finite group `G` with `f(G) < 7/2` and `f(G) ≠ 3`,
   either every Sylow subgroup of `G` is cyclic (`IsZGroup G`) or `G` decomposes as a direct
   product `P × J` of its Sylow `2`-subgroup `P` with an odd-order cyclic group `J` (hence `G`
   is nilpotent);
3. Tanaka (`tomato414941/truth-mines`, MIT): complete classifications of `f(G) < 3` on finite
   nilpotent groups (`nilpotent_gaussFun_lt_three_iff`) and finite all-Sylow-cyclic (`Z`-) groups
   (`allSylowCyclic_gaussFun_lt_three_iff`).

Together these unconditionally resolve Problem 7.2 for **all** finite groups `G` (removing the
supersolvability and abelian odd-Sylow hypotheses of Theorem 1.8 in `2612.08587v1`).
-/

set_option autoImplicit false

namespace GaussProblem72

universe u

open Subgroup
open OMA.S_gauss_group_values_below_seven_halves
open TruthMines.Results.GaussGroupFunction
open scoped Classical

/-- Exact definitional coincidence of the subgroup-automorphism sum `S` and `gaussSum`. -/
theorem S_eq_gaussSum (G : Type*) [Group G] [Fintype G] :
    S G = gaussSum G := rfl

/-- Exact equality of the real-valued `f G` (`open-math-agents`) and the rational-valued
`gaussFun G` (`truth-mines`) after casting `ℚ → ℝ`. -/
theorem gaussFun_cast_eq_f (G : Type*) [Group G] [Fintype G] :
    ((gaussFun G : ℚ) : ℝ) = f G := by
  simp only [gaussFun, f, S_eq_gaussSum, Nat.card_eq_fintype_card, Rat.cast_div, Rat.cast_natCast]

/-- Equivalence of `< 3` between the `ℚ`-valued `gaussFun` and `ℝ`-valued `f`. -/
theorem gaussFun_lt_three_iff_f_lt_three (G : Type*) [Group G] [Fintype G] :
    gaussFun G < 3 ↔ f G < 3 := by
  rw [← gaussFun_cast_eq_f G]
  exact_mod_cast Iff.rfl

/-- Inside Kim's `QuietOdd` reduction (`Gauss.quiet_value`), the constructed isomorphism
`P × J ≃* G` exhibits `G` as a direct product of a finite `2`-group and a cyclic group,
so `G` is nilpotent. -/
theorem quiet_isNilpotent {G : Type u} [Group G] [Fintype G]
    (hq : Gauss.QuietOdd G) (h : f G < 7 / 2)
    (ha : ∀ U : Subgroup G, IsPGroup 2 U → IsPGroup 2 U.normalizerMonoidHom.range)
    (P : Sylow 2 G) : Group.IsNilpotent G := by
  have : P.Normal := Gauss.normal_two hq h P
  have : IsCyclic (G ⧸ P.toSubgroup) := Gauss.cyclic_odd_quotient hq h P
  let B : Subgroup G := P
  have hp : IsPGroup 2 B := P.isPGroup'
  have hi : ¬ 2 ∣ B.index := P.not_dvd_index
  have hcop {U : Type u} [Group U] [Finite U] (ht : IsPGroup 2 U) :
      Nat.Coprime (Nat.card U) B.index := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp ht
    rw [hk]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hi).pow_left _
  obtain ⟨J, hJ⟩ := exists_right_complement'_of_coprime (N := B) (hcop hp)
  have hJcyc : IsCyclic J := isCyclic_of_surjective _ hJ.symm.QuotientMulEquiv.surjective
  let i : J →* normalizer (B : Set G) :=
    inclusion (show J ≤ normalizer (B : Set G) by rw [normalizer_eq_top]; exact le_top)
  have ht := hcop (ha B hp)
  rw [hJ.symm.index_eq_card] at ht
  have comm (x : B) (y : J) : (y : G) * x = x * (y : G) := by
    have he := Gauss.Coprime.trivial ht.symm (B.normalizerMonoidHom.rangeRestrict.comp i) y
    have hy : B.normalizerMonoidHom (i y) = 1 := congrArg Subtype.val he
    have hm : i y ∈ B.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr hy
    rw [normalizerMonoidHom_ker] at hm
    exact (mem_centralizer_iff.mp (show (y : G) ∈ centralizer (B : Set G) from hm)
      x x.property).symm
  let e : B × J ≃* G :=
    { hJ.equiv.symm with
      map_mul' := by
        rintro ⟨a, b⟩ ⟨c, d⟩
        change ((a : G) * c) * ((b : G) * d) = ((a : G) * b) * ((c : G) * d)
        rw [mul_assoc, mul_assoc, ← mul_assoc (b : G), comm, mul_assoc] }
  have : Group.IsNilpotent B := hp.isNilpotent
  let : CommGroup J := IsCyclic.commGroup
  have : Group.IsNilpotent J := CommGroup.isNilpotent
  exact Group.nilpotent_of_mulEquiv e

/-- **Structural Dichotomy Below `3`:** Every finite group `G` with `gaussFun G < 3` is either
an all-Sylow-cyclic (`Z`-) group or a finite nilpotent group. -/
theorem lt_three_zgroup_or_nilpotent {G : Type*} [Group G] [Fintype G]
    (hlt : gaussFun G < 3) :
    (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) ∨ Group.IsNilpotent G := by
  have h3 : f G < 3 := (gaussFun_lt_three_iff_f_lt_three G).mp hlt
  have h72 : f G < 7 / 2 := by linarith
  have hne : f G ≠ 3 := ne_of_lt h3
  by_cases hc : ∀ P : Sylow 2 G, IsCyclic P
  · left
    have hZ : IsZGroup G := Gauss.z_of_cyclic_two h72 hc
    intro p hp P
    exact hZ.isZGroup p Fact.out P
  · right
    push Not at hc
    obtain ⟨P, hn⟩ := hc
    have ha := Gauss.images h72 hne
    have hq : Gauss.QuietOdd G := by
      by_contra hnq
      obtain ⟨E, hN, he', hr, hu⟩ := Gauss.loud_unique h72 hnq P hn (Gauss.fusion_orbit ha P)
      have hc' := Gauss.clean_of_sylow P (Gauss.clean_of_unique P.isPGroup' he' hr hu)
      exact Gauss.not_clean h72 hnq (Gauss.exp_map he')
        ((card_map_of_injective P.toSubgroup.subtype_injective).trans hr) hc'
    exact quiet_isNilpotent hq h72 ha P

/-- **Complete Resolution of Problem 7.2 (`arXiv:2611.36760`):**
For EVERY finite group `G` (with no solvability, supersolvability, or odd-Sylow assumptions),
`gaussFun G < 3` if and only if `G` belongs to one of Rey Sanchez's four families:
1. cyclic groups `C_m`,
2. `(ℤ_{2^k} × ℤ_2) × ℤ_m` (`k ≥ 1`, `m` odd),
3. `M_{2^n} × ℤ_m` (`n ≥ 4`, `m` odd),
4. `(ℤ_3 ⋊_{-1} ℤ_{2^k}) × ℤ_m` (`k ≥ 1`, `gcd(m, 6) = 1`). -/
theorem problem_7_2_classification (G : Type*) [Group G] [Fintype G] :
    gaussFun G < 3 ↔ IsBelowThreeGroup G := by
  constructor
  · intro hlt
    rcases lt_three_zgroup_or_nilpotent hlt with hZ | hNil
    · rcases (allSylowCyclic_gaussFun_lt_three_iff hZ).mp hlt with hcyc | hmeta
      · exact Or.inl hcyc
      · exact Or.inr (Or.inr (Or.inr hmeta))
    · have : Group.IsNilpotent G := hNil
      rcases nilpotent_gaussFun_lt_three_iff.mp hlt with hcyc | hab | hmod
      · exact Or.inl hcyc
      · exact Or.inr (Or.inl hab)
      · exact Or.inr (Or.inr (Or.inl hmod))
  · rintro (hcyc | ⟨k, hk, m, hm, hodd, ⟨e⟩⟩ | ⟨n, hn, m, hm, hodd, ⟨e⟩⟩ | ⟨k, hk, m, hm, hcop6, ⟨e⟩⟩)
    · rw [(gaussFun_eq_one_iff_isCyclic G).mpr hcyc]
      norm_num
    · have : NeZero m := ⟨by omega⟩
      have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
      have : Group.IsNilpotent G := Group.nilpotent_of_mulEquiv e.symm
      exact nilpotent_gaussFun_lt_three_iff.mpr (Or.inr (Or.inl ⟨k, hk, m, hm, hodd, ⟨e⟩⟩))
    · have : NeZero m := ⟨by omega⟩
      have h2p : IsPGroup 2 (ModularPGroup 2 n) := isPGroup_modularPGroup Nat.prime_two (by omega)
      have : Group.IsNilpotent (ModularPGroup 2 n) := h2p.isNilpotent
      have : Group.IsNilpotent G := Group.nilpotent_of_mulEquiv e.symm
      exact nilpotent_gaussFun_lt_three_iff.mpr (Or.inr (Or.inr ⟨n, hn, m, hm, hodd, ⟨e⟩⟩))
    · have : NeZero m := ⟨by omega⟩
      have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
      have hcop_card : Nat.Coprime (Fintype.card (CoprimeMetacyclic 3 (2 ^ k) (-1)))
          (Fintype.card (Multiplicative (ZMod m))) := by
        rw [card_coprimeMetacyclic, Fintype.card_multiplicative, ZMod.card]
        have h3 : Nat.Coprime 3 m := (hcop6.coprime_dvd_right (by decide : 3 ∣ 6)).symm
        have h2 : Nat.Coprime 2 m := (hcop6.coprime_dvd_right (by decide : 2 ∣ 6)).symm
        exact h3.mul_left (h2.pow_left k)
      have h2eq : gaussFun G = 2 := by
        rw [gaussFun_congr e, gaussFun_prod_of_coprime hcop_card,
          gaussFun_three_semidirect_two_pow hk,
          (gaussFun_eq_one_iff_isCyclic (Multiplicative (ZMod m))).mpr
            ⟨⟨Multiplicative.ofAdd 1, fun x => ⟨(Multiplicative.toAdd x).val, by
              apply Multiplicative.toAdd.injective
              simp [zsmul_eq_mul]⟩⟩⟩,
          mul_one]
      rw [h2eq]
      norm_num

/-- Real-valued formulation of Problem 7.2 directly in terms of `f G : ℝ`. -/
theorem problem_7_2_classification_real (G : Type*) [Group G] [Fintype G] :
    f G < 3 ↔ IsBelowThreeGroup G :=
  (gaussFun_lt_three_iff_f_lt_three G).symm.trans (problem_7_2_classification G)

/-- Value set below `3` for all finite groups as an immediate corollary. -/
theorem problem_7_2_values_below_three (G : Type*) [Group G] [Fintype G]
    (h : gaussFun G < 3) :
    gaussFun G = 1 ∨ gaussFun G = 2 ∨ ∃ k ≥ 1, gaussFun G = 3 - 1 / (2 : ℚ) ^ k := by
  rcases lt_three_zgroup_or_nilpotent h with hZ | hNil
  · rcases allSylowCyclic_gaussFun_no_gap_below_four hZ with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · linarith
    · linarith
  · have : Group.IsNilpotent G := hNil
    rcases nilpotent_gaussFun_values_lt_three h with h1 | hk'
    · exact Or.inl h1
    · exact Or.inr (Or.inr hk')

end GaussProblem72
