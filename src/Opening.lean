import Merge
import Shorten

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Tours
variables {U : Type} {X : set U} {p : U → U} {pos : U → ℕ} {w : ℕ} {K : U → Prop}

lemma inject_on [fintype U] (c : circuit p X) :
    ∀ a ∈ X, ∀ b ∈ X, p a = p b → a = b :=
begin
  let F : X → X := λ i, ⟨p i.val,c.closed i.val i.property⟩,
  have onto : function.surjective F,
  { rintro ⟨x,hx⟩, obtain ⟨u,hu,e⟩ := incoming c hx,
    exact ⟨⟨u,hu⟩,subtype.eq e⟩ },
  intros a ha b hb e, have inj := finite.injective_iff_surjective.mpr onto,
  exact congr_arg subtype.val (inj (show F ⟨a,ha⟩ = F ⟨b,hb⟩, from subtype.eq e))
end

/-- An arc that reaches or passes over the local root can be reset there. -/
def cut_at (pos : U → ℕ) (p : U → U) (w : ℕ) (a : U) :=
  SRAP.between (pos (p a)) w (pos a)

def spanned (pos : U → ℕ) (X : set U) (w : ℕ) :=
  ∃ l ∈ X, ∃ h ∈ X, pos l ≤ w ∧ w ≤ pos h

lemma break_exists (c : circuit p X) (sp : spanned pos X w) :
    ∃ a ∈ X, cut_at pos p w a :=
begin
  obtain ⟨l,hl,h,hh,lo,hi⟩ := sp,
  rcases eq_or_lt_of_le lo with e|lt,
  { exact ⟨l,hl,by { unfold cut_at SRAP.between, omega }⟩ },
  { obtain ⟨a,ha,out,inn⟩ := first_in c hl hh (λ i, w ≤ pos i) (not_le_of_gt lt) hi,
    exact ⟨a,ha,or.inr ⟨le_of_not_ge out,inn⟩⟩ }
end

lemma break_rank (c : circuit p X) (sp : spanned pos X w) :
    ∃ d : U → ℕ, ∀ a ∈ X, ¬cut_at pos p w a → d (p a) < d a :=
begin
  obtain ⟨z,hz,hcut⟩ := break_exists c sp,
  have H : ∀ a ∈ X, ∃ k : ℕ, (p^[k]) a = z :=
    λ a ha, Tree.length_exists p a z (c.all a ha z hz),
  let d := λ a, if ha : a ∈ X then nat.find (H a ha) else 0,
  refine ⟨d,_⟩, intros a ha away,
  have eq := nat.find_spec (H a ha),
  dsimp [d], rw [dif_pos ha,dif_pos (c.closed a ha)],
  cases e : nat.find (H a ha) with n,
  { rw e at eq, change a=z at eq, exact (away (eq.symm ▸ hcut)).elim },
  { rw e at eq, exact nat.lt_succ_of_le (nat.find_min' (H _ (c.closed a ha)) eq) }
end

/-- Each selected occurrence starts a segment. The next selected
    occurrence ends it and contributes to its own segment only. -/
def leg (X : set U) (p : U → U) (pos : U → ℕ) (w : ℕ) (K : U → Prop) (a b : U) :=
  a ∈ X ∧ p a = b ∧ ¬ K b ∧ ¬cut_at pos p w a

lemma last {E : U → U → Prop} {a b : U} (h : SRAP.walk E a b) :
    b = a ∨ ∃ y, SRAP.walk E a y ∧ E y b :=
begin
  cases h with y z path e, exact or.inl rfl, exact or.inr ⟨y,path,e⟩
end

lemma unique_start [fintype U] (c : circuit p X) {a b z : U}
    (ha : K a) (hb : K b)
    (u : SRAP.walk (leg X p pos w K) a z) (v : SRAP.walk (leg X p pos w K) b z) :
    a=b :=
begin
  induction u with i j path e ih,
  { rcases last v with eq|⟨y,_,t⟩,
    { exact eq }, exact (t.2.2.1 ha).elim },
  { rcases last v with eq|⟨y,q,t⟩,
    { exact (e.2.2.1 (eq.symm ▸ hb)).elim },
    have iy := inject_on c i e.1 y t.1 (e.2.1.trans t.2.1.symm),
    exact ih (iy.symm ▸ q) }
end

def supplied (X : set U) (p : U → U) (pos : U → ℕ) (w : ℕ) (K : U → Prop)
    (x : U) (u : ℕ) :=
  ∀ l h, SRAP.enters l h u (pos x) →
    ∃ z, z ∈ X ∧ SRAP.walk (leg X p pos w K) x z ∧
      SRAP.enters l h (pos (p z)) (pos z)

def target (X : set U) (pos : U → ℕ) (w : ℕ) (K : U → Prop) (d : U → ℕ)
    (x : U) (u : ℕ) :=
  u=w ∨ ∃ y ∈ X, K y ∧ pos y=u ∧ d y < d x

lemma segment (c : circuit p X) (K : U → Prop) (d : U → ℕ)
    (rank : ∀ a ∈ X, ¬cut_at pos p w a → d (p a) < d a) :
    ∀ x ∈ X, ∃ u, target X pos w K d x u ∧ supplied X p pos w K x u :=
begin
  suffices aux : ∀ k : ℕ, ∀ x ∈ X, d x = k →
      ∃ u, target X pos w K d x u ∧ supplied X p pos w K x u,
  { exact λ x hx,aux _ x hx rfl },
  intro k, induction k using nat.strong_induction_on with k ih,
  intros x hx eq, by_cases br : cut_at pos p w x,
  { exact ⟨w,or.inl rfl,λ l h e,⟨x,hx,SRAP.walk.nil,SRAP.shorten br e⟩⟩ },
  have dec := rank x hx br, have next := c.closed x hx,
  by_cases mark : K (p x),
  { exact ⟨pos (p x),or.inr ⟨p x,next,mark,rfl,dec⟩,
      λ l h e,⟨x,hx,SRAP.walk.nil,e⟩⟩ },
  obtain ⟨u,t,s⟩ := ih _ (dec.trans_eq eq) (p x) next rfl,
  refine ⟨u,_,_⟩,
  { rcases t with done|⟨y,hy,my,ey,dy⟩,
    { exact or.inl done }, exact or.inr ⟨y,hy,my,ey,lt_trans dy dec⟩ },
  { intros l h e, cases SRAP.splice (pos (p x)) e with from_prev from_x,
    { obtain ⟨z,hz,path,hit⟩ := s l h from_prev,
      have first : leg X p pos w K x (p x) := ⟨hx,rfl,mark,br⟩,
      exact ⟨z,hz,SRAP.append (SRAP.walk.snoc SRAP.walk.nil first) path,hit⟩ },
    { exact ⟨x,hx,SRAP.walk.nil,from_x⟩ } }
end

/-- Arc assignment for an entire opened cycle. Choose one occurrence
    per required nonroot terminal as K. Every resulting incoming arc
    descends in rank and the sets of source arcs are disjoint. -/
theorem open_and_compress [fintype U] (c : circuit p X) (sp : spanned pos X w)
    (K : U → Prop) :
    ∃ (d : U → ℕ) (tail : U → ℕ) (prev : U → U → Prop),
      (∀ x ∈ X, K x → target X pos w K d x (tail x)) ∧
      (∀ x y z, K x → K y → prev x z → prev y z → x=y) ∧
      (∀ x ∈ X, K x → ∀ l h, SRAP.enters l h (tail x) (pos x) →
        ∃ z, z ∈ X ∧ prev x z ∧ SRAP.enters l h (pos (p z)) (pos z)) :=
begin
  obtain ⟨d,rank⟩ := break_rank c sp,
  have seg := segment c K d rank,
  let tail := λ x, if hx : x ∈ X then classical.some (seg x hx) else w,
  have ok : ∀ x ∈ X, target X pos w K d x (tail x) ∧ supplied X p pos w K x (tail x),
  { intros x hx, dsimp [tail], rw dif_pos hx, exact classical.some_spec (seg x hx) },
  exact ⟨d,tail,SRAP.walk (leg X p pos w K),λ x hx _,(ok x hx).1,
    λ x y z k j u v, unique_start c k j u v, λ x hx _,(ok x hx).2⟩
end
end Tours

end RingAug
