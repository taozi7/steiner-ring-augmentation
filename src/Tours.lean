import Base

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Tours

/- Reverse traversal. An occurrence x names the arc with head pos x
   and tail pos (p x). Distinct occurrences can have the same position. -/
variables {U : Type} {X Y : set U} {p f : U → U} {a b x y : U}

structure circuit (p : U → U) (X : set U) : Prop :=
(closed : ∀ x ∈ X, p x ∈ X)
(all : ∀ x ∈ X, ∀ y ∈ X, SRAP.walk (SRAP.follow p) x y)

def change (p : U → U) (a b z : U) := if z=a then p b else if z=b then p a else p z

lemma link (f : U → U) (x : U) : SRAP.walk (SRAP.follow f) x (f x) :=
  SRAP.walk.snoc SRAP.walk.nil rfl

lemma inside (c : circuit p X) (hx : x ∈ X) (w : SRAP.walk (SRAP.follow p) x y) : y ∈ X :=
begin
  induction w with u v path e ih,
  { exact hx }, { have q : p u=v := e, exact q ▸ c.closed u ih }
end

lemma incoming (c : circuit p X) (hx : x ∈ X) : ∃ u ∈ X, p u = x :=
begin
  have aux : ∀ y, SRAP.walk (SRAP.follow p) (p x) y → ∃ u ∈ X, p u = y,
  { intros y w, induction w with u v path e ih,
    { exact ⟨x,hx,rfl⟩ }, exact ⟨u,inside c (c.closed x hx) path,e⟩ },
  exact aux x (c.all _ (c.closed x hx) _ hx)
end

lemma route (c : circuit p X) (hx : x ∈ X) (ha : a ∈ X)
    (same : ∀ u ∈ X, u ≠ a → f u = p u) : SRAP.walk (SRAP.follow f) x a :=
begin
  have aux : ∀ y, SRAP.walk (SRAP.follow p) x y →
      SRAP.walk (SRAP.follow f) x a ∨ SRAP.walk (SRAP.follow f) x y,
  { intros y w, induction w with u v path e ih,
    { exact or.inr SRAP.walk.nil },
    cases ih with ok cur, exact or.inl ok,
    by_cases t : u=a,
    { subst u, exact or.inl cur },
    { exact or.inr (SRAP.walk.snoc cur ((same u (inside c hx path) t).trans e)) } },
  exact (aux a (c.all x hx a ha)).elim id id
end

lemma reroute (c : circuit p X) (hx : x ∈ X) (hy : y ∈ X)
    (sim : ∀ u ∈ X, SRAP.walk (SRAP.follow f) u (p u)) :
    SRAP.walk (SRAP.follow f) x y :=
begin
  have w := c.all x hx y hy, clear hy,
  induction w with u v path e ih, exact SRAP.walk.nil,
  have eq : p u = v := e, rw ←eq, exact SRAP.append ih (sim u (inside c hx path))
end

lemma join (c : circuit p X) (d : circuit p Y) (ha : a ∈ X) (hb : b ∈ Y)
    (sa : f a = p b) (sb : f b = p a)
    (sx : ∀ u ∈ X, u ≠ a → f u = p u) (sy : ∀ u ∈ Y, u ≠ b → f u = p u) :
    circuit f (X ∪ Y) :=
begin
  have ab : SRAP.walk (SRAP.follow f) a b :=
    SRAP.append (SRAP.walk.snoc SRAP.walk.nil sa) (route d (d.closed b hb) hb sy),
  have ba : SRAP.walk (SRAP.follow f) b a :=
    SRAP.append (SRAP.walk.snoc SRAP.walk.nil sb) (route c (c.closed a ha) ha sx),
  have ax : ∀ u ∈ X, SRAP.walk (SRAP.follow f) u (p u),
  { intros u hu, by_cases e : u=a,
    { subst u, exact SRAP.walk.snoc ab sb },
    { exact SRAP.walk.snoc SRAP.walk.nil (sx u hu e) } },
  have by' : ∀ u ∈ Y, SRAP.walk (SRAP.follow f) u (p u),
  { intros u hu, by_cases e : u=b,
    { subst u, exact SRAP.walk.snoc ba sa },
    { exact SRAP.walk.snoc SRAP.walk.nil (sy u hu e) } },
  split,
  { rintro u (hu|hu),
    { by_cases e : u=a,
      { rw [e,sa], exact or.inr (d.closed b hb) },
      { rw sx u hu e, exact or.inl (c.closed u hu) } },
    { by_cases e : u=b,
      { rw [e,sb], exact or.inl (c.closed a ha) },
      { rw sy u hu e, exact or.inr (d.closed u hu) } } },
  { rintro u (hu|hu) v (hv|hv),
    { exact reroute c hu hv ax },
    { exact SRAP.append (reroute c hu ha ax) (SRAP.append ab (reroute d hb hv by')) },
    { exact SRAP.append (reroute d hu hb by') (SRAP.append ba (reroute c ha hv ax)) },
    { exact reroute d hu hv by' } }
end

/-- The tail exchange merges the cycles without duplicating any arc. -/
theorem switched (c : circuit p X) (d : circuit p Y) (ha : a ∈ X) (hb : b ∈ Y)
    (dj : ∀ i ∈ X, i ∉ Y) : circuit (change p a b) (X ∪ Y) :=
begin
  have ne : b ≠ a := λ e, dj b (e.symm ▸ ha) hb,
  apply join c d ha hb,
  { simp [change] }, { simp [change,ne] },
  { intros u hu e, have g : u ≠ b := λ eq, dj u hu (eq.symm ▸ hb), simp [change,e,g] },
  { intros u hu e, have g : u ≠ a := λ eq, dj u (eq.symm ▸ ha) hu, simp [change,e,g] }
end

def legal (pos : U → ℕ) (p f : U → U) :=
  ∀ z, SRAP.between (pos (p z)) (pos (f z)) (pos z)

lemma valid_switch (pos : U → ℕ)
    (h : SRAP.between (pos (p a)) (pos (p b)) (pos a))
    (k : SRAP.between (pos (p b)) (pos (p a)) (pos b)) :
    legal pos p (change p a b) :=
begin
  intro z, unfold change, split_ifs with u v,
  { subst z, exact h }, { subst z, exact k },
  { unfold SRAP.between, omega }
end

lemma first_in (c : circuit p X) (hx : x ∈ X) (hy : y ∈ X)
    (m : U → Prop) (outside : ¬m x) (inside_y : m y) :
    ∃ u ∈ X, ¬m u ∧ m (p u) :=
begin
  have h := SRAP.first_entry (λ u, u ∈ X ∧ m u) (c.all x hx y hy)
    (λ k, outside k.2) ⟨hy,inside_y⟩,
  -- A path starting in X never leaves X. Keep membership at the tail.
  have w := c.all x hx y hy, clear h hy,
  induction w with u v path e ih,
  { exact (outside inside_y).elim },
  by_cases a : m u, exact ih a,
  have eq : p u = v := e, exact ⟨u,inside c hx path,a,eq.symm ▸ inside_y⟩
end
end Tours

end RingAug
