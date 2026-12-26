import Shorten
import Opening

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Tree
variables {V : Type} {r : V} {p : V → V} {pos : V → ℕ} {x y z : V}

def below (p : V → V) (x y : V) := SRAP.walk (SRAP.follow p) x y

lemma tail_below {x y : V} (h : below p x y) (ne : x ≠ y) : below p (p x) y :=
begin
  unfold below at *, induction h with a b path step ih,
  { exact (ne rfl).elim },
  by_cases eq : x=a,
  { subst a, have e : p x=b := step, rw e, exact SRAP.walk.nil },
  exact SRAP.walk.snoc (ih eq) step
end

lemma lower_depth (tree : rooted p r) (d : V → ℕ)
    (rank : ∀ v, v ≠ r → d (p v)+1=d v) (h : below p x y) :
    x=y ∨ d y < d x :=
begin
  refine SRAP.up_depth p d _ h, intro a, by_cases e : a=r,
  { subst a, exact or.inl tree.1 }, exact or.inr (nat.lt_of_succ_le (rank _ e).le)
end

lemma nest {a b c d : ℕ} (start : interior a b c)
    (out : ¬interior a d c) (ne : d≠a) (ne' : d≠c) :
    interior d a b ∨ interior d c b :=
by { unfold interior at *, omega }

/-- No rootward path starting strictly inside an arc can leave its
    interval without meeting an endpoint. -/
lemma under_arc (s : special pos p r) (left : ∀ v, pos r ≤ pos v)
    (inj : function.injective pos) (inside : nearer pos p y x) :
    below p x (p y) :=
begin
  by_contra out,
  have ny : y ≠ r,
  { intro e, subst y, unfold nearer at inside, rw s.1.1 at inside,
    exact inside.elim (λ a,lt_asymm a.1 a.2) (λ a,lt_asymm a.1 a.2) },
  have aux : ∀ u, below p x u → nearer pos p y u,
  { intros u h, unfold below at h, induction h with a b path step ih,
    { exact inside },
    have e : p a=b := step, subst b,
    have by' : p a ≠ y :=
      λ e, out (SRAP.walk.snoc (SRAP.walk.snoc path e) rfl),
    have bp : p a ≠ p y := λ e,out (SRAP.walk.snoc path e),
    have ar : a ≠ r,
    { intro h, subst a, have l := left y, have l' := left (p y),
      exact ih.elim (λ a,not_lt_of_ge l' a.1) (λ a,not_lt_of_ge l a.1) },
    have ya : y ≠ a,
    { intro h, subst a, exact ih.elim (λ a,lt_irrefl _ a.2) (λ a,lt_irrefl _ a.1) },
    by_contra h,
    have cut := nest ih h (λ he,bp (inj he)) (λ he,by' (inj he)),
    have other : ∃ z, endpoint p y z ∧ nearer pos p a z :=
      cut.elim (λ k,⟨p y,or.inl rfl,k⟩) (λ k,⟨y,or.inr rfl,k⟩),
    exact (s.2 y a ny ar ya).1 ⟨⟨a,or.inr rfl,ih⟩,other⟩ },
  have h := aux r (s.1.2 x),
  have l := left y, have l' := left (p y),
  exact h.elim (λ a,not_lt_of_ge l' a.1) (λ a,not_lt_of_ge l a.1)
end

lemma last_interval {a b u v : ℕ} (bnd : SRAP.between a b v) (early : ¬SRAP.between a b u)
    (ne : b ≠ v) : interior v b u :=
by { unfold SRAP.between at bnd early, unfold interior, omega }

lemma between_path (s : special pos p r) (left : ∀ v, pos r ≤ pos v)
    (inj : function.injective pos) (h : below p x z)
    (b : SRAP.between (pos x) (pos y) (pos z)) : below p y z :=
begin
  unfold below at h, induction h with u v path e ih,
  { have eq : y=x := inj (by { unfold SRAP.between at b, omega }),
    subst y, exact SRAP.walk.nil },
  have uv : p u=v := e, subst v,
  by_cases earlier : SRAP.between (pos x) (pos y) (pos u),
  { exact SRAP.walk.snoc (ih earlier) rfl },
  by_cases eq : pos y = pos (p u),
  { rw inj eq, exact SRAP.walk.nil },
  have cut : nearer pos p u y,
  { exact last_interval b earlier eq },
  exact under_arc s left inj cut
end

theorem descendants_convex (s : special pos p r) (left : ∀ v, pos r ≤ pos v)
    (inj : function.injective pos) (a b z x : V)
    (ha : below p a z) (hb : below p b z)
    (bounds : pos a ≤ pos x ∧ pos x ≤ pos b) : below p x z :=
begin
  cases le_total (pos x) (pos z) with l g,
  { exact between_path s left inj ha (or.inl ⟨bounds.1,l⟩) },
  exact between_path s left inj hb (or.inr ⟨g,bounds.2⟩)
end

lemma child (d : below p x z) (ne : x ≠ z) :
    ∃ a, below p x a ∧ p a=z :=
begin
  rcases Tours.last d with e|⟨a,h,u⟩,
  { exact (ne e.symm).elim }, exact ⟨a,h,u⟩
end

lemma sides {a b c : ℕ} (no : ¬SRAP.between a c b) :
    (a < c ∧ b < c) ∨ (c < a ∧ c < b) :=
by { unfold SRAP.between at no, omega }

lemma side (s : special pos p r) (left : ∀ v, pos r ≤ pos v)
    (inj : function.injective pos) (h : below p x y) (ny : y ≠ r) :
    (pos x < pos (p y) ∧ pos y < pos (p y)) ∨
    (pos (p y) < pos x ∧ pos (p y) < pos y) :=
begin
  obtain ⟨d,k⟩ := depth_exists s.1,
  have rank := k y ny,
  have no : ¬SRAP.between (pos x) (pos (p y)) (pos y),
  { intro b, have path := between_path s left inj h b,
    cases lower_depth s.1 d k path with e e,
    { rw e at rank, exact (nat.succ_ne_self _ rank).elim },
    { exact (not_le_of_gt e) (le_of_lt (nat.lt_of_succ_le rank.le)) } },
  exact sides no
end
end Tree

end RingAug
