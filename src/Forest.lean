import Merge

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Tours
variables {U B : Type} {p q f : U → U} {pos : U → ℕ} {X Y : set U}

inductive ordered_group (p : U → U) (pos : U → ℕ) : set U → Prop
| single {X} : circuit p X → ordered_group X
| add {X Y} : ordered_group X → circuit p Y → (∀ i ∈ X, i ∉ Y) →
    spans pos X Y → spans pos Y X → ordered_group (X ∪ Y)

lemma restrict (c : circuit p X) (eq : ∀ x ∈ X, f x=p x) : circuit f X :=
begin
  split,
  { intros x hx, rw eq x hx, exact c.closed x hx },
  { intros x hx y hy, exact reroute c hx hy (λ i hi, SRAP.walk.snoc SRAP.walk.nil (eq i hi)) }
end

lemma nested {a b c z : ℕ} (h : SRAP.between a b z) (k : SRAP.between b c z) :
    SRAP.between a c z :=
by { unfold SRAP.between at *, omega }

lemma many [fintype U] (g : ordered_group p pos X) :
    ∃ f, circuit f X ∧ legal pos p f ∧ ∀ u ∉ X, f u=p u :=
begin
  induction g with s c s t g d dj a b ih,
  { refine ⟨p,c,_,λ _ _,rfl⟩, intro x, unfold SRAP.between, omega },
  { obtain ⟨q,hq,m,same⟩ := ih,
    have ht : circuit q t := restrict d (λ u hu, same u (λ x,dj u x hu)),
    obtain ⟨f,c,h,r⟩ := merge hq ht dj a b,
    exact ⟨f,c,λ z,nested (m z) (h z),
        λ u hu,(r u hu).trans (same u (λ m,hu (or.inl m)))⟩ }
end

/-- Perform the cycle mergers in every component simultaneously. -/
theorem batch [fintype U] (group : U → B)
    (input : ∀ b, ordered_group p pos {x | group x=b}) :
    ∃ f, legal pos p f ∧ ∀ b, circuit f {x | group x=b} :=
begin
  let F := λ b, classical.some (many (input b)),
  have cc : ∀ b, circuit (F b) {x | group x=b} ∧ legal pos p (F b) :=
    λ b, ⟨(classical.some_spec (many (input b))).1,(classical.some_spec (many (input b))).2.1⟩,
  refine ⟨λ i,F (group i) i,λ i,(cc (group i)).2 i,_⟩,
  intro b, apply restrict (cc b).1, intros x hx,
  change group x=b at hx, rw hx
end
end Tours

end RingAug
