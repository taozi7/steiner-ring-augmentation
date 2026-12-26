import StarRatio

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Star
variables {A Q : Type} [fintype A] [fintype Q]

def alone (W : Q → finset A) (a : A) (q : Q) : Prop :=
  a ∈ W q ∧ ∀ z, a ∈ W z → z=q

def amount (p : ℝ) (star : Q → Prop) (q : Q) := if star q then (1:ℝ) else p

def transfer (p : ℝ) (star : Q → Prop) (W : Q → finset A) (a : A) (q : Q) : ℝ :=
  if a ∈ W q then
    if star q then 3/4 else if alone W a q then p else p/2
  else 0

variables (W : Q → finset A) (star : Q → Prop) (p : ℝ)

lemma column (pos : 0 ≤ p) (cap : capped W)
    (once : ∀ a b q, alone W a q → alone W b q → a=b) (q : Q) :
    ∑ a, transfer p star W a q ≤ harm (W q).card * amount p star q :=
begin
  let f := λ a, if star q then (3:ℝ)/4 else if alone W a q then p else p/2,
  have eq : ∑ a, transfer p star W a q = ∑ a in W q, f a,
  { unfold transfer, rw [sum_ite_mem,univ_inter] },
  rw eq, have b := cap q,
  generalize n : (W q).card = k, rw n at b, interval_cases k,
  { rw [card_eq_zero.mp n,sum_empty], simp [harm] },
  { obtain ⟨a,h⟩ := card_eq_one.mp n, rw [h,sum_singleton], dsimp [f],
    norm_num [harm,amount], split_ifs; linarith },
  { obtain ⟨a,b,ne,h⟩ := card_eq_two.mp n, rw [h,sum_insert (not_mem_singleton.mpr ne),sum_singleton],
    have no : ¬ (alone W a q ∧ alone W b q) := λ z, ne (once a b q z.1 z.2),
    dsimp [f], norm_num [harm,amount], split_ifs; try {linarith},
    exact (no ⟨by assumption,by assumption⟩).elim }
end

lemma row (pos : 0 ≤ p) (lt : p < 3/2)
    (nonempty : ∀ a, ∃ q, a ∈ W q)
    (notstar : ∀ a q, alone W a q → ¬star q) (a : A) :
    p ≤ ∑ q, transfer p star W a q ∧
    ((∃ q, a ∈ W q ∧ star q) → p < ∑ q, transfer p star W a q) :=
begin
  have nn : ∀ q, 0 ≤ transfer p star W a q :=
    by { intro q, unfold transfer, split_ifs; linarith },
  have two : ∀ q, a ∈ W q → ¬alone W a q → p ≤ ∑ e, transfer p star W a e ∧
      (star q → p < ∑ e, transfer p star W a e),
  { intros q hq hn,
    have other : ∃ u, a ∈ W u ∧ u ≠ q,
    { by_contra miss, exact hn ⟨hq,λ u hu,classical.by_contradiction (λ ne,miss ⟨u,hu,ne⟩)⟩ },
    obtain ⟨u,hu,ne⟩ := other,
    have b := sum_le_sum_of_subset_of_nonneg (subset_univ ({u,q} : finset Q)) (λ z _ _, nn z),
    rw [sum_insert (not_mem_singleton.mpr ne),sum_singleton] at b,
    have f : p/2 ≤ transfer p star W a u :=
      by { unfold transfer, rw if_pos hu, split_ifs; linarith },
    by_cases st : star q,
    { have eq : transfer p star W a q = 3/4 := by simp [transfer,hq,st],
      exact ⟨by linarith,λ _,by linarith⟩ },
    { have eq : transfer p star W a q = p/2 := by simp [transfer,hq,st,hn],
      exact ⟨by linarith,λ z,(st z).elim⟩ } },
  split,
  { obtain ⟨q,hq⟩ := nonempty a, by_cases s : alone W a q,
    { have eq : transfer p star W a q = p := by simp [transfer,hq,notstar a q s,s],
      exact eq.ge.trans (single_le_sum (λ z _, nn z) (mem_univ q)) },
    exact (two q hq s).1 },
  { rintro ⟨q,hq,st⟩, exact (two q hq (λ h,notstar a q h st)).2 st }
end

theorem barrier (pos : 0 ≤ p) (lt : p < 3/2) (cap : capped W)
    (nonempty : ∀ a, ∃ q, a ∈ W q)
    (notstar : ∀ a q, alone W a q → ¬star q)
    (once : ∀ a b q, alone W a q → alone W b q → a=b) :
    (fintype.card A : ℝ)*p ≤ phi (amount p star) W ∧
    ((∃ a q, a ∈ W q ∧ star q) → (fintype.card A : ℝ)*p < phi (amount p star) W) :=
begin
  have upper : (∑ a, ∑ q, transfer p star W a q) ≤ phi (amount p star) W,
  { rw sum_comm, exact sum_le_sum (λ q _, column W star p pos cap once q) },
  have eq : (fintype.card A : ℝ)*p = ∑ _a : A, p := by rw [sum_const,card_univ,nsmul_eq_mul],
  rw eq, have each := row W star p pos lt nonempty notstar,
  split,
  { exact (sum_le_sum (λ a _, (each a).1)).trans upper },
  { rintro ⟨a,q,hq,sq⟩,
    exact lt_of_lt_of_le (sum_lt_sum (λ z _, (each z).1)
      ⟨a,mem_univ _,(each a).2 ⟨q,hq,sq⟩⟩) upper }
end
end Star

end RingAug
