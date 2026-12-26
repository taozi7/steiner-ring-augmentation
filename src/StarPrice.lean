import Cuts
import data.nat.interval

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Star

/- Ring terminals are 0,...,t-1. P indexes edges (i-1,i), S indexes
   spokes. The center lies on the chosen shore exactly when z holds. -/
def targets (t : ℕ) := Ico 1 t
def allowed (t : ℕ) (P S : finset ℕ) := P ⊆ targets t ∧ S ⊆ range t
def within (i j x : ℕ) := i ≤ x ∧ x ≤ j
def hit_lift (P S : finset ℕ) (i j : ℕ) (z : Prop) :=
  (∃ k ∈ P, ¬(within i j (k-1) ↔ within i j k)) ∨
  (∃ k ∈ S, ¬(within i j k ↔ z))
def covers (t : ℕ) (B P S : finset ℕ) :=
  ∀ i ∈ B, ∀ j, i ≤ j → j < t → ∀ z : Prop, hit_lift P S i j z
def cost (p : ℝ) (P S : finset ℕ) := p * (P.card : ℝ) + S.card
def value (p : ℝ) (B : finset ℕ) := min (p * (B.card : ℝ)) ((B.card : ℝ) + 1)

variables {t : ℕ} {B P S : finset ℕ} {p : ℝ}

lemma path_cut (P : finset ℕ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    (∃ k ∈ P, ¬(within i j (k-1) ↔ within i j k)) ↔ i ∈ P ∨ j+1 ∈ P :=
begin
  split,
  { rintro ⟨k,hk,h⟩, have eq : k=i ∨ k=j+1 := by { unfold within at h, omega },
    cases eq with h₁ h₂, { left, rwa ← h₁ }, { right, rwa ← h₂ } },
  { rintro (h|h),
    { refine ⟨i,h,_⟩, unfold within, omega },
    { refine ⟨j+1,h,_⟩, unfold within, omega } }
end

lemma two_sides (P S : finset ℕ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    (∀ z : Prop, hit_lift P S i j z) ↔
    (i ∈ P ∨ j+1 ∈ P) ∨
       ((∃ k ∈ S, within i j k) ∧ (∃ k ∈ S, ¬within i j k)) :=
begin
  unfold hit_lift, simp only [path_cut P hi hij], split,
  { intro h, by_cases d : i ∈ P ∨ j+1 ∈ P, exact or.inl d,
    right, split,
    { obtain ⟨k,hk,q⟩ := (h false).resolve_left d,
      exact ⟨k,hk,classical.by_contradiction (λ a, q (iff_false_intro a))⟩ },
    { obtain ⟨k,hk,q⟩ := (h true).resolve_left d,
      exact ⟨k,hk,λ a, q (iff_true_intro a)⟩ } },
  { rintro (d|⟨⟨u,hu,iu⟩,⟨v,hv,ov⟩⟩) z,
    { exact or.inl d },
    { right, by_cases hz : z,
      { exact ⟨v,hv,λ a, ov (a.mpr hz)⟩ },
      { exact ⟨u,hu,λ a, hz (a.mp iu)⟩ } } }
end

lemma valid_target (hB : B ⊆ targets t) {i} (hi : i ∈ B) : 1 ≤ i ∧ i < t :=
mem_Ico.mp (hB hi)

lemma terminal_suffix (hB : B ⊆ targets t) (ok : allowed t P S)
    (h : covers t B P S) {i} (hi : i ∈ B \ P) :
    (∃ k ∈ S, i ≤ k) ∧ (∃ k ∈ S, k < i) :=
begin
  obtain ⟨ib,ip⟩ := mem_sdiff.mp hi, obtain ⟨il,it⟩ := valid_target hB ib,
  have a : i ≤ t-1 := by omega,
  have b : t-1 < t := by omega,
  have miss : ¬(i ∈ P ∨ t-1+1 ∈ P),
  { rintro (x|x), exact ip x,
    have hx := (valid_target ok.1 x).2, exact (not_le_of_gt hx) (by omega) },
  obtain ⟨⟨u,hu,iu⟩,⟨v,hv,ov⟩⟩ := ((two_sides P S il a).mp
    (h i ib (t-1) a b)).resolve_left miss,
  have hv' := mem_range.mp (ok.2 hv), unfold within at ov,
  exact ⟨⟨u,hu,iu.1⟩,⟨v,hv,by omega⟩⟩
end

/-- Distinct missing path edges require distinct spokes. Each target i
    is sent to its first spoke on the right. One more spoke lies below
    the first target missing its path edge. -/
theorem missing_edges (hB : B ⊆ targets t) (ok : allowed t P S)
    (h : covers t B P S) (hne : (B \ P).nonempty) :
    (B \ P).card + 1 ≤ S.card :=
begin
  let M := B \ P,
  let K := λ i : ℕ, S.filter (λ u, i ≤ u),
  have avail : ∀ i ∈ M, (K i).nonempty,
  { intros i hi, obtain ⟨u,hu,iu⟩ := (terminal_suffix hB ok h hi).1,
    exact ⟨u,mem_filter.mpr ⟨hu,iu⟩⟩ },
  let f := λ i, if a : i ∈ M then (K i).min' (avail i a) else 0,
  have spec : ∀ i ∈ M, f i ∈ S ∧ i ≤ f i ∧ ∀ u ∈ S, i ≤ u → f i ≤ u,
  { intros i hi, dsimp [f], rw dif_pos hi,
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (min'_mem (K i) (avail i hi)),
    exact ⟨h₁,h₂,λ u hu iu, min'_le _ _ (mem_filter.mpr ⟨hu,iu⟩)⟩ },
  have strict : ∀ i ∈ M, ∀ j ∈ M, i < j → f i < f j,
  { intros i hi j hj lt,
    obtain ⟨ib,ip⟩ := mem_sdiff.mp hi, obtain ⟨jb,jp⟩ := mem_sdiff.mp hj,
    have il := (valid_target hB ib).1, have jt := (valid_target hB jb).2,
    have a : i ≤ j-1 := by omega, have b : j-1 < t := by omega,
    have miss : ¬(i ∈ P ∨ j-1+1 ∈ P),
    { rintro (e|e), exact ip e, rw nat.sub_add_cancel (by omega : 1 ≤ j) at e, exact jp e },
    obtain ⟨u,hu,iu⟩ := (((two_sides P S il a).mp
      (h i ib (j-1) a b)).resolve_left miss).1,
    have low := (spec i hi).2.2 u hu iu.1, have top := (spec j hj).2.1,
    have mid := iu.2, omega },
  have inj : set.inj_on f (↑M : set ℕ),
  { intros i hi j hj eq,
    rcases lt_trichotomy i j with l|e|g,
    { exact (ne_of_lt (strict i hi j hj l) eq).elim },
    { exact e },
    { exact (ne_of_lt (strict j hj i hi g) eq.symm).elim } },
  let a := M.min' hne,
  have ha : a ∈ M := min'_mem M hne,
  obtain ⟨k,hk,ka⟩ := (terminal_suffix hB ok h ha).2,
  have out : k ∉ M.image f,
  { intro hk', obtain ⟨i,hi,eq⟩ := mem_image.mp hk',
    have low : a ≤ f i := (min'_le M i hi).trans (spec i hi).2.1,
    exact not_le_of_gt ka (eq ▸ low) },
  have sub : insert k (M.image f) ⊆ S,
  { intros x hx, rcases mem_insert.mp hx with eq|mem,
    { exact eq.symm ▸ hk },
    { obtain ⟨i,hi,rfl⟩ := mem_image.mp mem, exact (spec i hi).1 } },
  have ans := card_le_of_subset sub, rw [card_insert_of_not_mem out,card_image_of_inj_on inj] at ans,
  exact ans
end

lemma lower (hp : 1 ≤ p) (hB : B ⊆ targets t) (ok : allowed t P S)
    (h : covers t B P S) : value p B ≤ cost p P S :=
begin
  unfold value cost, by_cases sub : B ⊆ P,
  { refine min_le_of_left_le _,
    have k := mul_le_mul_of_nonneg_left (nat.cast_le.mpr (card_le_of_subset sub) :
      (B.card : ℝ) ≤ P.card) (by linarith : 0 ≤ p),
    exact k.trans (le_add_of_nonneg_right (nat.cast_nonneg _)) },
  { refine min_le_of_right_le _,
    have ne : (B \ P).nonempty,
    { by_contra z, apply sub, intros i hi, by_contra no,
      exact z ⟨i,mem_sdiff.mpr ⟨hi,no⟩⟩ },
    have c := missing_edges hB ok h ne,
    have n : B.card ≤ (B \ P).card + P.card :=
      by { rw card_sdiff_add_card, exact card_le_of_subset (subset_union_left _ _) },
    have add : (B.card : ℝ) + 1 ≤ P.card + (S.card : ℝ) :=
      by { exact_mod_cast (by omega : B.card + 1 ≤ P.card + S.card) },
    exact add.trans (add_le_add_right (le_mul_of_one_le_left (nat.cast_nonneg _) hp) _ ) }
end

/-- Equation (22), with explicit attaining sets and a lower bound
    against all sets of path and star edges, for arbitrary t and B. -/
theorem exact_price (ht : 0 < t) (hp : 1 ≤ p) (hB : B ⊆ targets t) :
    (∃ P S, allowed t P S ∧ covers t B P S ∧ cost p P S = value p B) ∧
    (∀ P S, allowed t P S → covers t B P S → value p B ≤ cost p P S) :=
begin
  refine ⟨_,λ P S ok h, lower hp hB ok h⟩,
  have nz : 0 ∉ B := λ h, (not_le_of_gt (nat.zero_lt_one)) (valid_target hB h).1,
  unfold value, cases le_total (p*(B.card:ℝ)) ((B.card:ℝ)+1) with h h,
  { rw min_eq_left h, refine ⟨B,∅,⟨hB,empty_subset _⟩,_,by simp [cost]⟩,
    intros i hi j a b, apply (two_sides _ _ (valid_target hB hi).1 a).mpr,
    exact or.inl (or.inl hi) },
  { rw min_eq_right h, refine ⟨∅,insert 0 B,⟨empty_subset _,_⟩,_,_⟩,
    { intros k hk, rcases mem_insert.mp hk with eq|mem,
      { subst k, exact mem_range.mpr ht }, exact mem_range.mpr (valid_target hB mem).2 },
    { intros i hi j a b, have il := (valid_target hB hi).1,
      apply (two_sides _ _ il a).mpr, right,
      exact ⟨⟨i,mem_insert_of_mem hi,le_rfl,a⟩,⟨0,mem_insert_self _ _,λ v, not_le_of_gt nat.zero_lt_one (il.trans v.1)⟩⟩ },
    { simp [cost,card_insert_of_not_mem nz] } }
end
end Star

end RingAug
