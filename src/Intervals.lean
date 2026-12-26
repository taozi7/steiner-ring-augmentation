import Merge

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Interval
open SRAP
variables {H : Type} (F : H → ℕ → Prop)
def component (o : H) := in_block (adjacent F) F o

lemma reroot {o p : H} (w : walk (adjacent F) o p) (x : ℕ) :
  component F p x ↔ component F o x :=
begin
  split,
  { rintro ⟨a,h,u⟩, exact ⟨a,SRAP.append w h,u⟩ },
  { rintro ⟨a,h,u⟩, exact ⟨a,SRAP.append (reverse_path (λ i j v,⟨v.2,v.1⟩) w) h,u⟩ }
end

def assigned (lo hi v : ℕ) :=
  ∀ i j, inside i j v → lo ≤ i → j ≤ hi → SRAP.covers F i j

/-- Remove the external extremal-point witnesses of PaperCore.exact_drop.
    Only an upper bound on the finite ring labels is needed. -/
lemma drop_at (m : ℕ) (finite : ∀ a x, F a x → x < m)
    (v lo hi : ℕ) (o : H) (member : component F o v) :
    assigned F lo hi v ↔ (∃ x, component F o x ∧ ¬inside lo hi x) :=
begin
  let S := (range m).filter (component F o),
  have spec : ∀ x, x ∈ S ↔ component F o x,
  { intro x, refine ⟨λ hx, (mem_filter.mp hx).2,_⟩, intro hx,
    refine mem_filter.mpr ⟨mem_range.mpr _,hx⟩,
    obtain ⟨a,_,ha⟩ := hx, exact finite a x ha },
  have ne : S.nonempty := ⟨v,(spec v).mpr member⟩,
  let l := S.min' ne, let h := S.max' ne,
  have low := (spec l).mp (min'_mem S ne), have high := (spec h).mp (max'_mem S ne),
  obtain ⟨p,path,anchor⟩ := low,
  have eq := reroot F path,
  have bound : ∀ x, component F p x → inside l h x,
  { intros x hx, have hx' := (spec x).mpr ((eq x).mp hx),
    exact ⟨min'_le _ _ hx',le_max' _ _ hx'⟩ },
  have answer := exact_drop F p v lo hi l h anchor ((eq _).mpr high) bound ((eq v).mpr member),
  change assigned F lo hi v ↔ ∃ x, component F p x ∧ ¬inside lo hi x at answer,
  simpa only [eq] using answer
end

/-- The unanchored deletion formula handles untouched terminals too. -/
theorem deletion (m : ℕ) (finite : ∀ a x, F a x → x < m)
    (v lo hi : ℕ) (hv : inside lo hi v) :
    assigned F lo hi v ↔
    ∃ o, component F o v ∧ ∃ x, component F o x ∧ ¬inside lo hi x :=
begin
  split,
  { intro del, obtain ⟨a,x,y,hx,hy,hv',_⟩ := del v v ⟨le_rfl,le_rfl⟩ hv.1 hv.2,
    have e := le_antisymm hv'.2 hv'.1, subst x,
    have ho : component F a v := ⟨a,SRAP.walk.nil,hx⟩,
    exact ⟨a,ho,(drop_at F m finite v lo hi a ho).mp del⟩ },
  { rintro ⟨o,h,p⟩, exact (drop_at F m finite v lo hi o h).mpr p }
end

/-- A component containing a terminal v is contained in its descendant
    interval precisely when v is the deepest possible container. -/
theorem local_drop (m : ℕ) (finite : ∀ a x, F a x → x < m)
    (v lo hi : ℕ) (o : H) (member : component F o v)
    (ρ : ℕ) (depth : ℕ → ℕ)
    (deepest : (∀ x, component F o x → inside lo hi x) → depth v ≤ depth ρ)
    (above : ρ ≠ v → depth ρ < depth v)
    (contains : ρ = v → ∀ x, component F o x → inside lo hi x) :
    assigned F lo hi v ↔ ρ ≠ v :=
begin
  rw drop_at F m finite v lo hi o member, split,
  { rintro ⟨x,h,miss⟩ eq, exact miss (contains eq x h) },
  { intro ne, by_contra n, apply not_le_of_gt (above ne),
    apply deepest, intros x hx, by_contra z, exact n ⟨x,hx,z⟩ }
end

/-- The two-way span test used by both exact_drop and arc merging. -/
theorem spans_iff {U : Type} (label : U → ℕ) (X : H → set U) (i j : H) :
    SRAP.adjacent (λ b v,∃ a ∈ X b, label a=v) i j ↔
    Tours.spans label (X i) (X j) ∧ Tours.spans label (X j) (X i) :=
begin
  have bridge : ∀ i j, SRAP.bridges (λ b v,∃ a ∈ X b, label a=v) i j ↔
                         Tours.spans label (X i) (X j),
  { intros a b, split,
    { rintro ⟨u,v,w,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,⟨z,hz,rfl⟩,l,h⟩, exact ⟨x,hx,y,hy,z,hz,l,h⟩ },
    { rintro ⟨x,hx,y,hy,z,hz,l,h⟩,
      exact ⟨_,_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,⟨z,hz,rfl⟩,l,h⟩ } },
  exact and_congr (bridge i j) (bridge j i)
end
end Interval

end RingAug
