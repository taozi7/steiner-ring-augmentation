import StarPrice

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Star

def rate (t : ℕ) : ℝ := 3/2 - 1/(t:ℝ)
def ratio (t : ℕ) : ℝ := rate t * (1-1/(t:ℝ))

variables {t : ℕ}

lemma param (ht : 5 ≤ t) : 1 ≤ rate t ∧ rate t < 3/2 :=
begin
  have h : (5:ℝ) ≤ t := by exact_mod_cast ht,
  have pos : (0:ℝ) < t := by linarith,
  have a : 1/(t:ℝ) ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) h,
  unfold rate, split; linarith [one_div_pos.mpr pos]
end

lemma count (ht : 5 ≤ t) : ((targets t).card:ℝ) = t-1 :=
begin
  unfold targets, rw [nat.card_Ico, nat.cast_sub (by omega : 1 ≤ t),nat.cast_one]
end

lemma strictly_cheaper (ht : 5 ≤ t) : (t:ℝ) < rate t * (t-1) :=
begin
  have h : (5:ℝ) ≤ t := by exact_mod_cast ht,
  have pos : (0:ℝ) < t := by linarith,
  have id : rate t * (t-1) = 3/2*((t:ℝ)-1)-1+1/(t:ℝ) :=
    by { unfold rate, field_simp [pos.ne'], ring },
  rw id, linarith [one_div_pos.mpr pos]
end

lemma optimum (ht : 5 ≤ t) :
  allowed t ∅ (range t) ∧ covers t (targets t) ∅ (range t) ∧
  cost (rate t) ∅ (range t) = t ∧
  ∀ P S, allowed t P S → covers t (targets t) P S → (t:ℝ) ≤ cost (rate t) P S :=
begin
  refine ⟨⟨empty_subset _,subset.rfl⟩,_,by simp [cost],_⟩,
  { intros i hi j a b, obtain ⟨il,it⟩ := mem_Ico.mp hi,
    apply (two_sides _ _ il a).mpr, right,
    exact ⟨⟨i,mem_range.mpr it,le_rfl,a⟩,
      ⟨0,mem_range.mpr (by omega),λ v,not_le_of_gt nat.zero_lt_one (il.trans v.1)⟩⟩ },
  { intros P S ok h, have lb := lower (param ht).1 subset.rfl ok h,
    unfold value at lb, rw [count ht,sub_add_cancel,min_eq_right (strictly_cheaper ht).le] at lb,
    exact lb }
end

/-- Every family realizing the assigned intervals for B has nonpositive
    gain, regardless of family size or tree size. D may count duplicates. -/
lemma no_gain (ht : 5 ≤ t) (B P S : finset ℕ) (D : ℝ)
    (hB : B ⊆ targets t) (ok : allowed t P S) (h : covers t B P S)
    (hD : cost (rate t) P S ≤ D) :
    rate t * B.card - 3/2*D ≤ - (B.card : ℝ) / t :=
begin
  have lb := (lower (param ht).1 hB ok h).trans hD,
  have nn : (0:ℝ) ≤ B.card := nat.cast_nonneg _,
  have b : (B.card:ℝ) ≤ D := le_trans (le_min
    (le_mul_of_one_le_left nn (param ht).1) (by linarith)) lb,
  have e : rate t * B.card = 3/2*(B.card:ℝ)-(B.card:ℝ)/t :=
    by { unfold rate, simp only [div_eq_mul_inv], ring },
  rw [e,neg_div], linarith
end

lemma path_feasible (t : ℕ) : allowed t (targets t) ∅ ∧ covers t (targets t) (targets t) ∅ :=
begin
  refine ⟨⟨subset.rfl,empty_subset _⟩,_⟩, intros i hi j a b,
  apply (two_sides _ _ (mem_Ico.mp hi).1 a).mpr, exact or.inl (or.inl hi)
end

lemma path_cost (ht : 5 ≤ t) : cost (rate t) (targets t) ∅ / t = ratio t :=
begin
  have pos : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t),
  unfold cost ratio, rw [count ht,card_empty,nat.cast_zero,add_zero],
  field_simp [pos.ne']
end

lemma approaches (ht : 5 ≤ t) :
    3/2 - 5/(2*(t:ℝ)) ≤ ratio t ∧ ratio t < 3/2 :=
begin
  have pos : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t),
  have id : ratio t = 3/2-5/(2*(t:ℝ))+(1/(t:ℝ))^2 :=
    by { unfold ratio rate, field_simp [pos.ne'], ring },
  split,
  { rw id, exact le_add_of_nonneg_right (sq_nonneg _) },
  { have p : 0 < rate t := lt_of_lt_of_le (by norm_num) (param ht).1,
    have gap := mul_pos p (one_div_pos.mpr pos), unfold ratio,
    linarith [(param ht).2] }
end

/-- Epsilon--N convergence, with a strict bound from below for every t. -/
theorem asymptotic : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ t : ℕ, n ≤ t →
    5 ≤ t ∧ 3/2 - δ < ratio t ∧ ratio t < 3/2 :=
begin
  intros δ h, obtain ⟨k,hk⟩ := exists_nat_gt (5/(2*δ)),
  refine ⟨max 5 k,_⟩, intros t ht, obtain ⟨ht',kt⟩ := max_le_iff.mp ht,
  have pos : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t),
  have g : 5/(2*δ) < t := hk.trans_le (nat.cast_le.mpr kt),
  have small : 5/(2*(t:ℝ)) < δ,
  { apply (div_lt_iff (by linarith : 0 < 2*(t:ℝ))).mpr,
    linarith only [(div_lt_iff (by linarith : 0 < 2*δ)).mp g] },
  exact ⟨ht',by linarith [(approaches ht').1],(approaches ht').2⟩
end

end Star

end RingAug
