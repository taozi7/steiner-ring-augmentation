import Barrier

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Star

variables {A Q : Type} [fintype A] [fintype Q] {t r : ℕ}

/- A ranges over tree arcs. A path copy i has endpoints i-1,i.
   A spoke copy i joins i to the center. Coordinates are the original
   cyclic labels, independent of the cut used by the algorithm. -/
def crosses_at (star : Q → Prop) (tag : Q → ℕ) (q : Q) (i j : ℕ) (z : Prop) :=
  if star q then ¬(within i j (tag q) ↔ z)
  else ¬(within i j (tag q-1) ↔ within i j (tag q))

structure supported (t r : ℕ) (W : Q → finset A) (star : Q → Prop) (tag : Q → ℕ) :=
(head : A → ℕ)
(tail : A → ℕ)
(head_inj : function.injective head)
(hr : ∀ a, head a ≠ r)
(head_lt : ∀ a, head a < t)
(tail_lt : ∀ a, tail a < t)
(depth : ℕ → ℕ)
(down : ∀ a, depth (tail a) < depth (head a))
(rootward : ∀ i < t, SRAP.walk (λ x y, ∃ a, head a = x ∧ tail a = y) i r)
(valid : ∀ q, tag q < t)
(cap : capped W)
(cert : ∀ a i j, i ≤ j → j < t → ¬within i j r →
   within i j (head a) → ¬within i j (tail a) →
   ∀ z : Prop, ∃ q, a ∈ W q ∧ crosses_at star tag q i j z)

variables {W : Q → finset A} {star : Q → Prop} {tag : Q → ℕ}
namespace supported
variables (T : supported t r W star tag)

lemma diff (a : A) : T.tail a ≠ T.head a :=
  λ h, (ne_of_lt (T.down a)) (congr_arg T.depth h)

lemma singleton_cut (a : A) (z : Prop) :
    ∃ q, a ∈ W q ∧ crosses_at star tag q (T.head a) (T.head a) z :=
begin
  refine T.cert a _ _ le_rfl (T.head_lt a) _ ⟨le_rfl,le_rfl⟩ _ z,
  { intro v, exact T.hr a (le_antisymm v.1 v.2) },
  { intro v, exact T.diff a (le_antisymm v.2 v.1) }
end

lemma only_path {a : A} {q : Q} (s : alone W a q) :
    ¬star q ∧ (T.head a = tag q - 1 ∨ T.head a = tag q) :=
begin
  obtain ⟨u,hu,c⟩ := T.singleton_cut a (within (T.head a) (T.head a) (tag q)),
  have eq := s.2 u hu, subst u,
  unfold crosses_at at c, split_ifs at c with st,
  { exact (c iff.rfl).elim },
  refine ⟨st,_⟩, unfold within at c, omega
end

lemma pair_end {a b k : ℕ} (x : a=k-1 ∨ a=k) (y : b=k-1 ∨ b=k) (ne : a ≠ b) :
    (a=k-1 ∧ b=k) ∨ (a=k ∧ b=k-1) :=
begin
  rcases x with x|x; rcases y with y|y,
  { exact (ne (x.trans y.symm)).elim }, { exact or.inl ⟨x,y⟩ },
  { exact or.inr ⟨x,y⟩ }, { exact (ne (x.trans y.symm)).elim }
end

lemma interval_pair {a b k : ℕ} (h : (a=k-1 ∧ b=k) ∨ (a=k ∧ b=k-1)) :
    ∀ z, within (k-1) k z ↔ z=a ∨ z=b :=
begin
  intro z, have g : within (k-1) k z ↔ z=k-1 ∨ z=k := by { clear h, unfold within, omega },
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩, exact g, rw [g,or_comm]
end

lemma both_ends {a b : A} {q : Q} (d : a ≠ b)
    (ha : alone W a q) (hb : alone W b q) :
    T.tail a = T.head b :=
begin
  obtain ⟨no,x⟩ := T.only_path ha, have y := (T.only_path hb).2,
  have ne : T.head a ≠ T.head b := λ h, d (T.head_inj h),
  have ra := T.hr a, have rb := T.hr b,
  have ta := T.head_lt a, have tb := T.head_lt b,
  have self := T.diff a,
  have pr := pair_end x y ne,
  have iv := (interval_pair pr (T.head a)).mpr (or.inl rfl),
  have out : ¬within (tag q - 1) (tag q) r :=
    λ z, ((interval_pair pr r).mp z).elim (λ g, ra g.symm) (λ g, rb g.symm),
  have top : tag q < t := T.valid q,
  by_contra h,
  have tailout : ¬within (tag q - 1) (tag q) (T.tail a) := λ z, ((interval_pair pr _).mp z).elim self h,
  obtain ⟨u,hu,c⟩ := T.cert a _ _ (nat.sub_le _ _) top out iv tailout false,
  have eq := ha.2 u hu, subst u, unfold crosses_at at c, rw if_neg no at c,
  exact c (iff_of_true ⟨le_rfl,nat.sub_le _ _⟩ ⟨nat.sub_le _ _,le_rfl⟩)
end

include T
lemma unique (a b : A) (q : Q) (ha : alone W a q) (hb : alone W b q) : a = b :=
begin
  by_contra d, have u := T.down a, have v := T.down b,
  rw T.both_ends d ha hb at u, rw T.both_ends (ne.symm d) hb ha at v, exact lt_asymm u v
end

/-- Lemma 6.2: the charge allocation is derived from actual crossing
    tests for singleton and consecutive two-point intervals. -/
theorem trap (ht : 5 ≤ t) :
    (fintype.card A : ℝ)*rate t ≤ phi (amount (rate t) star) W ∧
    ((∃ a q, a ∈ W q ∧ star q) → (fintype.card A : ℝ)*rate t < phi (amount (rate t) star) W) :=
begin
  apply barrier W star (rate t) (le_trans zero_le_one (param ht).1) (param ht).2 T.cap,
  { intro a, obtain ⟨q,hq,_⟩ := T.singleton_cut a false, exact ⟨q,hq⟩ },
  { intros a q h, exact (T.only_path h).1 },
  exact T.unique
end

lemma interval_hit {i j : ℕ} (ij : i ≤ j) (jt : j < t) (nr : ¬within i j r) :
    ∃ a q, a ∈ W q ∧ crosses_at star tag q i j false :=
begin
  have hi : within i j i := ⟨le_rfl,ij⟩,
  obtain ⟨x,y,⟨a,hx,hy⟩,xx,yy⟩ := SRAP.first_entry (λ z, ¬within i j z)
    (T.rootward i (ij.trans_lt jt)) (λ h, h hi) nr,
  subst x, subst y, exact ⟨a,T.cert a _ _ ij jt nr (classical.by_contradiction xx) yy false⟩
end

/-- The entire path is forced even if the root is inside the suffix. -/
theorem all_path (ht : 5 ≤ t) (stop : phi (amount (rate t) star) W ≤
    (fintype.card A : ℝ)*rate t) :
    (∀ a q, a ∈ W q → ¬star q) ∧
    (∀ i ∈ targets t, ∃ a q, a ∈ W q ∧ ¬star q ∧ tag q = i) :=
begin
  have no : ∀ a q, a ∈ W q → ¬star q :=
    λ a q h s, not_lt_of_ge stop ((T.trap ht).2 ⟨a,q,h,s⟩),
  refine ⟨no,_⟩, intros i hi, obtain ⟨il,it⟩ := mem_Ico.mp hi,
  by_cases ri : r < i,
  { have out : ¬within i (t-1) r := λ h,not_le_of_gt ri h.1,
    obtain ⟨a,q,hq,c⟩ := T.interval_hit (by omega : i ≤ t-1) (by omega : t-1 < t) out,
    unfold crosses_at at c, rw if_neg (no a q hq) at c,
    refine ⟨a,q,hq,no a q hq,_⟩,
    have hh : tag q = i ∨ tag q = t := by { unfold within at c, omega },
    cases hh with g g, exact g,
    -- excluded by the physical range of path labels
    have range : tag q < t := T.valid q,
    exact (ne_of_lt range g).elim },
  { have out : ¬within 0 (i-1) r := by { unfold within, omega },
    obtain ⟨a,q,hq,c⟩ := T.interval_hit (nat.zero_le (i-1)) (by omega : i-1 < t) out,
    unfold crosses_at at c, rw if_neg (no a q hq) at c,
    refine ⟨a,q,hq,no a q hq,_⟩, unfold within at c, omega }
end
end supported
end Star

end RingAug
