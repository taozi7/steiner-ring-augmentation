import Base
import algebra.big_operators.ring

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

/- A is the type of nonroot terminal slots. A copy with no witnesses is
   dormant. The universe Q may include all copies used by a finite trace. -/
variables {A Q B : Type} [fintype A] [fintype Q]

def live (k : ℕ) : ℝ := if k = 0 then 0 else 1
def share (k : ℕ) : ℝ := if k = 1 then 1 else 1/2
def paid (c : Q → ℝ) (W : Q → finset A) := ∑ q, live (W q).card * c q
def phi (c : Q → ℝ) (W : Q → finset A) := ∑ q, harm (W q).card * c q
def weight (c : Q → ℝ) (W : Q → finset A) (a : A) :=
  ∑ q, if a ∈ W q then share (W q).card * c q else 0
def fresh (c : Q → ℝ) (W W' : Q → finset A) :=
  ∑ q, if (W q).card = 0 then live (W' q).card * c q else 0
def capped (W : Q → finset A) : Prop := ∀ q, (W q).card ≤ 2

variables (c : Q → ℝ) (W W' : Q → finset A)

lemma weight_nonneg (hc : ∀ q, 0 ≤ c q) (a : A) : 0 ≤ weight c W a :=
begin
  apply sum_nonneg, intros q hq, split_ifs,
  { apply mul_nonneg _ (hc q), unfold share, split_ifs; norm_num },
  { exact le_refl _ }
end

lemma weight_sum (D : finset A) :
  ∑ a in D, weight c W a =
  ∑ q, ((D ∩ W q).card : ℝ) * share (W q).card * c q :=
begin
  unfold weight, rw sum_comm,
  refine sum_congr rfl (λ q hq, _),
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_assoc]
end

lemma charge_identity {k : ℕ} (hk : k ≤ 2) :
  (k : ℝ) * share k = live k :=
by { interval_cases k; norm_num [share,live] }

lemma account (cap : capped W) : ∑ a, weight c W a = paid c W :=
begin
  rw weight_sum, unfold paid, refine sum_congr rfl (λ q hq, _),
  rw [univ_inter, charge_identity (cap q)]
end

lemma potential_bounds (hc : ∀ q, 0 ≤ c q) :
  paid c W ≤ phi c W ∧ phi c W ≤ (3/2) * paid c W :=
begin
  unfold phi paid, rw mul_sum, split,
  { apply sum_le_sum, intros q h, apply mul_le_mul_of_nonneg_right _ (hc q),
    unfold live harm, split_ifs; norm_num },
  { apply sum_le_sum, intros q h, rw ← mul_assoc,
    apply mul_le_mul_of_nonneg_right _ (hc q), unfold live harm, split_ifs; norm_num }
end

lemma loss_scalar {k j r : ℕ} (h : k ≤ 2) (h' : j + r ≤ k) :
  harm j + (r : ℝ) * share k ≤ harm k :=
begin
  have hj : j ≤ 2 := by omega,
  have hr : r ≤ 2 := by omega,
  interval_cases k; interval_cases j; interval_cases r;
    norm_num [harm,share] at h' ⊢
end

lemma one_copy {k j r : ℕ} {p : ℝ} (hp : 0 ≤ p) (hk : k ≤ 2)
    (hr : r ≤ k) (old : k ≠ 0 → j + r ≤ k) :
    harm j * p + (r : ℝ) * share k * p ≤
    harm k * p + 3/2 * (if k = 0 then live j * p else 0) :=
begin
  by_cases h : k = 0,
  { subst k, have : r = 0 := nat.eq_zero_of_le_zero hr, subst r,
    by_cases hj : j = 0,
    { subst j, norm_num [harm, live] },
    { have b := mul_le_mul_of_nonneg_right (harm_le j) hp,
      simpa [harm,live,hj] using b } },
  { rw [if_neg h, mul_zero, add_zero, ← add_mul],
    exact mul_le_mul_of_nonneg_right (loss_scalar hk (old h)) hp }
end

/-- An old witness that survives can be assigned to at most one output
    arc. The relation may be many-to-one. -/
def inherited (D : finset A) : Prop :=
  ∀ q, (W q).card ≠ 0 → ∃ f : A → A, W' q ⊆ ((W q) \ D).image f

lemma remaining (D : finset A) (p : inherited W W' D) (q : Q) (hq : (W q).card ≠ 0) :
  (W' q).card + (D ∩ W q).card ≤ (W q).card :=
begin
  obtain ⟨f,hf⟩ := p q hq,
  have h := le_trans (card_le_of_subset hf) card_image_le,
  have eq : (W q \ D) ∪ (D ∩ W q) = W q := by { ext a, simp, tauto },
  have dj : disjoint (W q \ D) (D ∩ W q) :=
    finset.disjoint_left.mpr (λ a ha hb, (mem_sdiff.mp ha).2 (mem_inter.mp hb).1),
  exact (nat.add_le_add_right h _).trans_eq ((card_union_eq dj).symm.trans (congr_arg card eq))
end

/-- Lemma 5.1, with the two-witness bound and predecessor assignment as input. -/
theorem exchange_bound (hc : ∀ q, 0 ≤ c q) (cap : capped W)
    (D : finset A) (d : ℝ) (p : inherited W W' D) (fees : fresh c W W' ≤ d) :
  phi c W' + ((∑ a in D, weight c W a) - 3/2 * d) ≤ phi c W :=
begin
  have h : phi c W' + ∑ a in D, weight c W a ≤ phi c W + 3/2 * fresh c W W',
  { rw weight_sum, unfold phi fresh,
    rw [mul_sum, ←sum_add_distrib, ←sum_add_distrib],
    refine sum_le_sum (λ q _, one_copy (hc q) (cap q) _ (remaining W W' D p q)),
    exact card_le_of_subset (inter_subset_right _ _) },
  linarith
end

/- Pulling a nonsplitting relation back to an assignment. -/
lemma image_of_provenance [inhabited A] (S T : finset A) (prev : A → A → Prop)
    (unique : ∀ a b e, prev a e → prev b e → a=b)
    (back : ∀ a ∈ T, ∃ e ∈ S, prev a e) :
    ∃ f : A → A, T ⊆ S.image f :=
begin
  let f : A → A := λ e, if h : ∃ a, prev a e then classical.some h else default,
  refine ⟨f, _⟩, intros a ha, obtain ⟨e,he,hp⟩ := back a ha,
  have hit : ∃ b, prev b e := ⟨a,hp⟩,
  refine mem_image.mpr ⟨e,he,_⟩, dsimp [f], rw dif_pos hit,
  exact unique _ a e (classical.some_spec hit) hp
end

end RingAug
