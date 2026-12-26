import Prices

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Star
variables {t : ℕ} {A Q : Type} [fintype A] [fintype Q]
  {W : Q → finset A} {star : Q → Prop} {tag : Q → ℕ}

def chosen (W : Q → finset A) (test : Q → Prop) (tag : Q → ℕ) :=
   ((active W).filter test).image tag

lemma used (W : Q → finset A) (test : Q → Prop) (tag : Q → ℕ) (i : ℕ) :
    i ∈ chosen W test tag ↔ ∃ q, (∃ a, a ∈ W q) ∧ test q ∧ tag q = i :=
begin
  split,
  { intro h, obtain ⟨q,hq,e⟩ := mem_image.mp h,
    obtain ⟨aq,hq⟩ := mem_filter.mp hq,
    have non := nat.pos_of_ne_zero (mem_filter.mp aq).2,
    exact ⟨q,card_pos.mp non,hq,e⟩ },
  { rintro ⟨q,⟨a,ha⟩,b,e⟩, refine mem_image.mpr ⟨q,_,e⟩,
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne_of_gt (card_pos.mpr ⟨a,ha⟩)⟩,b⟩ }
end

theorem locked {r : ℕ} (ht : 5 ≤ t) (T : supported t r W star tag)
    (index : ∀ q, ¬star q → 1 ≤ tag q)
    (stop : phi (amount (rate t) star) W ≤ (fintype.card A:ℝ)*rate t) :
    chosen W (λ q, ¬star q) tag = targets t ∧ chosen W star tag = ∅ ∧
    cost (rate t) (chosen W (λ q, ¬star q) tag) (chosen W star tag) / t = ratio t :=
begin
  obtain ⟨no,allp⟩ := T.all_path ht stop,
  have path : chosen W (λ q, ¬star q) tag = targets t,
  { ext i, rw used, split,
    { rintro ⟨q,_,n,rfl⟩, exact mem_Ico.mpr ⟨index q n,T.valid q⟩ },
    { intro h, obtain ⟨a,q,hq,n,e⟩ := allp i h,
      exact ⟨q,⟨a,hq⟩,n,e⟩ } },
  have none' : chosen W star tag = ∅,
  { ext i, rw used, split,
    { rintro ⟨q,⟨a,hq⟩,b,e⟩, exact (no a q hq b).elim },
    { intro h, exact (not_mem_empty i h).elim } },
  exact ⟨path,none',by { rw [path,none'], exact path_cost ht }⟩
end

lemma private_phi (c : Q → ℝ) (h : ∀ q, (W q).card ≤ 1) : phi c W = paid c W :=
begin
  have z : ∀ n : ℕ, n ≤ 1 → harm n = live n :=
    by { intros n hn, interval_cases n; norm_num [harm,live] },
  exact sum_congr rfl (λ q _,congr_arg (λ u : ℝ,u*c q) (z _ (h q)))
end

/-- Uniform tightness for a minimum-price private-copy initialization.
    The statement quantifies over all later supported states with the
    same slots and over all exchanges respecting the paid-copy rules. -/
theorem tight (ht : 5 ≤ t) (r : fin t) (pos : fin t → ℕ) (inj : function.injective pos)
    (slots : fintype.card A = t-1) (init : supported t r.val W star tag)
    (index : ∀ q, ¬star q → 1 ≤ tag q)
    (priv : ∀ q, (W q).card ≤ 1)
    (cheap : ∀ (p : fin t → fin t) (c : fin t → ℝ), Tree.special pos p r →
      (∀ a, a ≠ r → quote pos (p a) a (c a)) →
      paid (amount (rate t) star) W ≤ bill r c) :
    let C := amount (rate t) star in
    phi C W = (fintype.card A:ℝ)*rate t ∧
    (∀ W' : Q → finset A, supported t r.val W' star tag → phi C W' ≤ phi C W →
      cost (rate t) (chosen W' (λ q, ¬star q) tag) (chosen W' star tag) / t = ratio t) ∧
    (∀ (W' : Q → finset A) (D : finset A) (d : ℝ),
      supported t r.val W' star tag → inherited W W' D → fresh C W W' ≤ d →
      (∑ a in D, weight C W a) - 3/2*d ≤ 0) :=
begin
  dsimp only,
  obtain ⟨p,c,sp,ok,b⟩ := (best_price ht r pos inj).1,
  have eq : phi (amount (rate t) star) W = (fintype.card A:ℝ)*rate t,
  { apply le_antisymm _ (init.trap ht).1,
    rw [private_phi _ priv,slots,nat.cast_sub (by omega : 1 ≤ t),nat.cast_one,←b],
    exact cheap p c sp ok },
  refine ⟨eq,_,_⟩,
  { intros V T h, exact (locked ht T index (h.trans_eq eq)).2.2 },
  { intros V D d T h f,
    have nn : ∀ q, 0 ≤ amount (rate t) star q :=
      by { intro q, unfold amount, split_ifs, norm_num, exact zero_le_one.trans (param ht).1 },
    have a := exchange_bound _ _ _ nn init.cap D d h f,
    linarith only [eq,a,(T.trap ht).1] }
end

/-- Subdividing every ring edge once and placing no links at odd
    positions preserves each cut test by projection to the even positions. -/
lemma subdivision (P S : finset ℕ) (i j : ℕ) (z : Prop) :
    hit_lift P S i j z ↔
    (∃ k ∈ P, ¬(within (2*i) (2*j) (2*(k-1)) ↔ within (2*i) (2*j) (2*k))) ∨
    (∃ k ∈ S, ¬(within (2*i) (2*j) (2*k) ↔ z)) :=
begin
  have eq : ∀ k, within (2*i) (2*j) (2*k) ↔ within i j k :=
    by { intro k, unfold within, omega },
  simp only [hit_lift,eq]
end
end Star

end RingAug
