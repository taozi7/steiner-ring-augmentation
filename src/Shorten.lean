import Base
import logic.function.iterate

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Tree
variables {V : Type} {p q : V → V} {r : V}

def rooted (p : V → V) (r : V) : Prop :=
  p r = r ∧ ∀ v, SRAP.walk (SRAP.follow p) v r

lemma length_exists (p : V → V) (u v : V) (h : SRAP.walk (SRAP.follow p) u v) :
  ∃ n : ℕ, (p^[n]) u = v :=
begin
  induction h with a b path step ih,
  { exact ⟨0,rfl⟩ },
  { obtain ⟨n,hn⟩ := ih, refine ⟨n+1,_⟩, rw [function.iterate_succ_apply',hn], exact step }
end

lemma depth_exists (h : rooted p r) :
    ∃ d : V → ℕ, ∀ v, v ≠ r → d (p v) + 1 = d v :=
begin
  let H := λ v, length_exists p v r (h.2 v),
  let d := λ v, nat.find (H v),
  have found : ∀ v, (p^[d v]) v = r := λ v, nat.find_spec (H v),
  refine ⟨d,_⟩, intros v ne,
  have a : d v ≤ d (p v)+1 := nat.find_min' (H v) (found (p v)),
  have b := found v, cases e : d v with n,
  { rw e at b, exact (ne b).elim },
  { rw e at a b,
    exact le_antisymm (nat.succ_le_succ (nat.find_min' (H (p v)) b)) a }
end

def interior (x y z : ℕ) := (x < y ∧ y < z) ∨ (z < y ∧ y < x)
def span_len (x y : ℕ) := (x-y)+(y-x)
def nearer (pos : V → ℕ) (p : V → V) (v x : V) :=
  interior (pos (p v)) (pos x) (pos v)
def endpoint (p : V → V) (v x : V) := x = p v ∨ x = v
def crossing (pos : V → ℕ) (p : V → V) (v w : V) :=
  (∃ x, endpoint p w x ∧ nearer pos p v x) ∧
  (∃ y, endpoint p v y ∧ nearer pos p w y)
def same_side (pos : V → ℕ) (p : V → V) (v w : V) :=
  p v = p w ∧ ((pos v < pos (p v) ∧ pos w < pos (p v)) ∨
                 (pos (p v) < pos v ∧ pos (p v) < pos w))

def special (pos : V → ℕ) (p : V → V) (r : V) :=
  rooted p r ∧ ∀ v w, v ≠ r → w ≠ r → v ≠ w →
    ¬crossing pos p v w ∧ ¬same_side pos p v w

def safe (pos : V → ℕ) (p : V → V) (r v x : V) :=
  v ≠ r ∧ nearer pos p v x ∧ rooted (function.update p v x) r

lemma safe_move (pos : V → ℕ) (h : rooted p r) (d : V → ℕ)
    (rank : ∀ v, v ≠ r → d (p v) + 1 = d v)
    {v x : V} (nv : v ≠ r) (nx : nearer pos p v x) (dh : d x ≤ d v) :
    safe pos p r v x :=
begin
  have diff : x ≠ v,
  { intro e, subst x, unfold nearer interior at nx,
    exact nx.elim (λ a, lt_irrefl _ a.2) (λ a, lt_irrefl _ a.1) },
  have dec : ∀ a, p a = a ∨ d (p a) < d a,
  { intro a, by_cases a' : a=r,
    { subst a, exact or.inl h.1 }, exact or.inr (nat.lt_of_succ_le (rank a a').le) },
  refine ⟨nv,nx,_,_⟩,
  { rw [function.update_noteq nv.symm,h.1] },
  { exact SRAP.reattach p _ d r v x h.2 dec diff dh (function.update_same _ _ _)
      (λ a ha, function.update_noteq ha _ _) }
end

/-- The two obstructions yield a legal reattachment in the current tree. -/
lemma special_or_move (pos : V → ℕ) (inj : function.injective pos) (h : rooted p r) :
    special pos p r ∨ ∃ v x, safe pos p r v x :=
begin
  obtain ⟨d,rank⟩ := depth_exists h,
  by_cases yes : ∃ v x, safe pos p r v x, exact or.inr yes,
  left, refine ⟨h,_⟩, intros v w nv nw ne, split,
  { rintro ⟨⟨x,hx,nx⟩,⟨y,hy,ny⟩⟩,
    have a := nat.lt_of_succ_le (rank v nv).le,
    have b := nat.lt_of_succ_le (rank w nw).le,
    cases SRAP.choose_crossing d (p v) v (p w) w x y a b hx hy with c c,
    { exact yes ⟨v,x,safe_move pos h d rank nv nx c⟩ },
    { exact yes ⟨w,y,safe_move pos h d rank nw ny c⟩ } },
  { rintro ⟨eq,side⟩,
    have eqd : d v = d w := by rw [←rank v nv, ←rank w nw, eq],
    have pv : pos v ≠ pos w := λ he, ne (inj he),
    have order : nearer pos p v w ∨ nearer pos p w v,
    { unfold nearer interior, rw ←eq, omega },
    cases order with c c,
    { exact yes ⟨v,w,safe_move pos h d rank nv c eqd.ge⟩ },
    { exact yes ⟨w,v,safe_move pos h d rank nw c eqd.le⟩ } }
end

inductive moves (pos : V → ℕ) (r : V) : (V → V) → (V → V) → ℕ → Prop
| nil (p) : moves p p 0
| cons {p q v x n} : safe pos p r v x → moves (function.update p v x) q n → moves p q (n+1)

variables [fintype V]

def measure (pos : V → ℕ) (r : V) (p : V → V) :=
  ∑ v in (univ.erase r), span_len (pos (p v)) (pos v)

lemma decrease (pos : V → ℕ) {v x : V} (s : safe pos p r v x) :
    measure pos r (function.update p v x) < measure pos r p :=
begin
  have a : span_len (pos x) (pos v) < span_len (pos (p v)) (pos v),
  { have f := s.2.1, unfold nearer interior at f, unfold span_len, omega },
  apply sum_lt_sum,
  { intros y hy, by_cases eq : y=v,
    { subst y, rw function.update_same, exact a.le },
    { rw function.update_noteq eq } },
  { refine ⟨v,mem_erase.mpr ⟨s.1,mem_univ _⟩,_⟩, rw function.update_same, exact a }
end

lemma finish (pos : V → ℕ) (inj : function.injective pos) (h : rooted p r) :
    ∃ q n, moves pos r p q n ∧ special pos q r ∧ n ≤ measure pos r p :=
begin
  suffices aux : ∀ k : ℕ, ∀ f, rooted f r → measure pos r f = k →
      ∃ q n, moves pos r f q n ∧ special pos q r ∧ n ≤ k,
  { exact aux _ p h rfl },
  intro k, induction k using nat.strong_induction_on with k ih,
  intros f hf hk, cases special_or_move pos inj hf with done next,
  { exact ⟨f,0,moves.nil _,done,nat.zero_le _⟩ },
  obtain ⟨v,x,s⟩ := next,
  have dec : measure pos r (function.update f v x) < k := (decrease pos s).trans_eq hk,
  obtain ⟨q,n,seq,sp,b⟩ := ih _ dec _ s.2.2 rfl,
  exact ⟨q,n+1,moves.cons s seq,sp,nat.succ_le_of_lt (lt_of_le_of_lt b dec)⟩
end

/-- Lemma 3.7, for arbitrary finite vertex types. -/
theorem shorten_to_special (pos : V → ℕ) (inj : function.injective pos)
    (h : rooted p r) (limit : ∀ v, pos v ≤ fintype.card V - 1) :
    ∃ q n, moves pos r p q n ∧ special pos q r ∧ n ≤ (fintype.card V-1)^2 :=
begin
  obtain ⟨q,n,m,sp,b⟩ := finish pos inj h,
  refine ⟨q,n,m,sp,b.trans _⟩,
  let N := fintype.card V - 1,
  have each : ∀ v, span_len (pos (p v)) (pos v) ≤ N,
  { intro v, have a := limit v, have b := limit (p v), dsimp [N], unfold span_len, omega },
  unfold measure,
  refine (sum_le_sum (λ v _, each v)).trans _,
  rw [sum_const,card_erase_of_mem (mem_univ r),card_univ,smul_eq_mul,pow_two]
end
end Tree

end RingAug
