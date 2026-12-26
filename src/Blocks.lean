import Intervals
import Local

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Tree
variables {V H : Type} [fintype V] {r : V} {p : V → V} {pos : V → ℕ}
  {d : V → ℕ} {F : H → ℕ → Prop} {v w : V}

def cut (pos : V → ℕ) (i j : ℕ) := λ a, SRAP.inside i j (pos a)

lemma numeric_convex {a b x i j : ℕ} (ha : SRAP.inside i j a) (hb : SRAP.inside i j b)
    (bt : SRAP.between a x b) : SRAP.inside i j x :=
by { unfold SRAP.inside at *, unfold SRAP.between at bt, omega }

lemma owned (o : ordered p r pos d) (v : V) (i j : ℕ) :
    first p (cut pos i j) v ↔
    SRAP.inside i j (pos v) ∧ (∀ x, SRAP.inside i j x → contains p pos v x) :=
begin
  rw responsible_iff o.tree o.left o.inj (show convex pos (cut pos i j),
    from λ a b z ha hb bet, numeric_convex ha hb bet),
  split,
  { rintro ⟨hv,h⟩, exact ⟨hv,λ x hx a bet,h a (numeric_convex hv hx bet)⟩ },
  { rintro ⟨hv,h⟩,
    refine ⟨hv,_⟩, intros x hx, apply h (pos x) hx x,
    cases le_total (pos v) (pos x) with a a,
    { exact or.inl ⟨a,le_rfl⟩ }, { exact or.inr ⟨le_rfl,a⟩ } }
end

def deleted (p : V → V) (pos : V → ℕ) (F : H → ℕ → Prop) (v : V) :=
  ∀ i j, first p (cut pos i j) v → SRAP.covers F i j

lemma root_out (o : ordered p r pos d) (v : V) (ne : v ≠ r) (i j : ℕ)
    (c : first p (cut pos i j) v) : ¬cut pos i j r :=
λ h, ne (c.2 r h (o.tree.1.2 v)).symm

lemma not_touched (o : ordered p r pos d) (v : V) (miss : ∀ a, ¬F a (pos v)) :
    ¬deleted p pos F v :=
begin
  intro h, apply SRAP.untouched F (pos v) (pos v) (pos v) ⟨le_rfl,le_rfl⟩ miss,
  intros i j hv lo hi, apply h i j, rw owned o v i j, refine ⟨hv,_⟩,
  intros x hx a bet,
  have ha := numeric_convex hv hx bet,
  have eq : a=v := o.inj (le_antisymm (ha.2.trans hi) (lo.trans ha.1)),
  subst a, exact SRAP.walk.nil
end

def points (F : H → ℕ → Prop) (a : H) : set ℕ := {x | Interval.component F a x}

lemma component_bounds (m : ℕ) (finite : ∀ a x, F a x → x < m) (a : H)
    (ne : (points F a).nonempty) :
    ∃ l ∈ points F a, ∃ h ∈ points F a,
       ∀ x ∈ points F a, SRAP.inside l h x :=
begin
  let S := (finset.range m).filter (λ x,x ∈ points F a),
  have spec : ∀ x, x ∈ S ↔ x ∈ points F a,
  { intro x, refine ⟨λ h,(mem_filter.mp h).2,_⟩,
    intro h, refine mem_filter.mpr ⟨mem_range.mpr _,h⟩,
    obtain ⟨u,_,hu⟩ := h, exact finite u x hu },
  obtain ⟨x,hx⟩ := ne, have hn : S.nonempty := ⟨x,(spec _).mpr hx⟩,
  refine ⟨S.min' hn,(spec _).mp (min'_mem _ hn),S.max' hn,(spec _).mp (max'_mem _ hn),_⟩,
  exact λ z hz,⟨min'_le _ _ ((spec _).mpr hz),le_max' _ _ ((spec _).mpr hz)⟩
end

/-- Equations (4)--(5) for a vertex of a component. The deepest
    container exists by local_unique, including for terminal-free sets. -/
lemma delete_iff (o : ordered p r pos d) (m : ℕ) (finite : ∀ a x, F a x → x < m)
    {a : H} (hit : pos v ∈ points F a) (best : deepest p pos d (points F a) w) :
    deleted p pos F v ↔ w ≠ v :=
begin
  obtain ⟨l,lo,h,hi,bound⟩ := component_bounds m finite a ⟨pos v,hit⟩,
  split,
  { intros del eq, subst w,
    have all : Interval.assigned F l h (pos v),
    { intros i j hv li jh, apply del i j, rw owned o v i j, refine ⟨hv,_⟩,
      intros x hx u bt,
      exact (subspan bt (li.trans hx.1) (hx.2.trans jh)).elim
          (best.1 l lo u) (best.1 h hi u) },
    obtain ⟨z,hz,miss⟩ := (Interval.drop_at F m finite (pos v) l h a hit).mp all,
    exact miss (bound z hz) },
  { intros neq i j first_v,
    obtain ⟨hv,inside⟩ := (owned o v i j).mp first_v,
    by_contra miss, apply neq,
    have whole : candidate p pos (points F a) v,
    { intros x hx, apply inside,
      obtain ⟨b,hb,hx⟩ := hx, obtain ⟨c,hc,vc⟩ := hit,
      have sym : ∀ i j, SRAP.adjacent F i j → SRAP.adjacent F j i := λ i j h,⟨h.2,h.1⟩,
      have path := SRAP.append (SRAP.reverse_path sym hc) hb,
      exact SRAP.blocked_path (SRAP.linked_carry F) miss path ⟨pos v,vc,hv⟩ x hx },
    exact (flag o whole best.2 best.1 hit).symm }
end

theorem blocks (o : ordered p r pos d) (m : ℕ) (finite : ∀ a x, F a x → x < m)
    (v : V) :
    deleted p pos F v ↔ ∃ a w, pos v ∈ points F a ∧ deepest p pos d (points F a) w ∧ w ≠ v :=
begin
  split,
  { intro del, have h : ∃ a, F a (pos v),
    { by_contra n, exact not_touched o v (λ a u,n ⟨a,u⟩) del },
    obtain ⟨a,ha⟩ := h, have hit : pos v ∈ points F a := ⟨a,SRAP.walk.nil,ha⟩,
    obtain ⟨w,b,_⟩ := local_unique o (show (points F a).nonempty,from ⟨pos v,hit⟩),
    exact ⟨a,w,hit,b,(delete_iff o m finite hit b).mp del⟩ },
  { rintro ⟨a,w,hit,b,ne⟩, exact (delete_iff o m finite hit b).mpr ne }
end
end Tree

end RingAug
