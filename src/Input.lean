import Exchange
import Blocks

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

variables {A Q L X Hyper B U : Type} [fintype A] [fintype Q] [fintype U]
  {I : instance_data L X} {link : Q → L} {pos : option A → ℕ} {bounds : X → ℕ × ℕ}

def restriction (inc : Hyper → ℕ → Prop) (Z : finset Hyper) :=
  λ h : {e // e ∈ Z}, inc h.val

def deletions (inc : Hyper → ℕ → Prop) (s : valid I link pos bounds) (Z : finset Hyper) :=
  univ.filter (λ a, Tree.deleted s.val.parent pos (restriction inc Z) (some a))

/-- The input to normalization. U labels directed segments, B labels
    the retained groups. For a group the anchor is a chosen hyperlink
    in the full intersection component. -/
structure tour_input (B U : Type) [fintype U] (s : valid I link pos bounds)
    (F : Hyper → ℕ → Prop) (budget : ℝ) :=
(m : ℕ)
(finite : ∀ h x, F h x → x < m)
(left : ∀ v, pos none ≤ pos v)
(inj : function.injective pos)
(depth : option A → ℕ)
(rank : ∀ v, v ≠ none → depth (s.val.parent v)+1=depth v)
(anchor : B → Hyper)
(base : B → option A)
(deep : ∀ b, Tree.deepest s.val.parent pos depth (Tree.points F (anchor b)) (base b))
(touched : ∀ b, ∃ v, pos v ∈ Tree.points F (anchor b))
(block : U → B)
(label : U → ℕ)
(onto : ∀ b x, x ∈ Tree.points F (anchor b) → ∃ z, block z=b ∧ label z=x)
(rep : option A → U)
(assigned : ∀ v, Tree.deleted s.val.parent pos F v →
    pos v ∈ Tree.points F (anchor (block (rep v))) ∧ label (rep v)=pos v)
(before : U → U)
(groups : ∀ b, Tours.ordered_group before label {x | block x=b})
(E : Q → finset U)
(fresh : ∀ q, (s.val.W q).card ≠ 0 → E q = ∅)
(passes : ∀ q, ∃ u v, ∀ z ∈ E q, z=u ∨ z=v)
(buy : paid (fee I link) E ≤ budget)
(tour : ∀ x z, SRAP.enters (bounds x).1 (bounds x).2 (label (before z)) (label z) →
           ∃ q, z ∈ E q ∧ I.hit (link q) x)

namespace tour_input
variables {s : valid I link pos bounds} {F : Hyper → ℕ → Prop} {budget : ℝ}
    (J : tour_input B U s F budget)

lemma order : Tree.ordered s.val.parent none pos J.depth :=
  ⟨s.property,J.left,J.inj,J.rank⟩

include J
lemma root_kept : ¬ Tree.deleted s.val.parent pos F none :=
begin
  intro h,
  obtain ⟨a,w,mem,hb,ne⟩ := (Tree.blocks J.order J.m J.finite none).mp h,
  have path := Tree.member_descends hb.1 none mem,
  cases Tree.lower_depth s.property.1 J.depth J.rank path with eq lt,
  { exact ne eq.symm },
  cases Tree.lower_depth s.property.1 J.depth J.rank (s.property.1.2 w) with eq ge,
  { exact ne eq }, exact lt_asymm lt ge
end

lemma higher (v : option A) (hv : Tree.deleted s.val.parent pos F v) :
    J.depth (J.base (J.block (J.rep v))) < J.depth v :=
begin
  have mem := (J.assigned v hv).1, have h := J.deep (J.block (J.rep v)),
  have ne := (Tree.delete_iff J.order J.m J.finite mem h).mp hv,
  exact (Tree.lower_depth s.property.1 J.depth J.rank (Tree.member_descends h.1 v mem)).resolve_left
    (ne.symm)
end

lemma span (b : B) : Tours.spanned J.label {u | J.block u=b} (pos (J.base b)) :=
begin
  obtain ⟨a,mem⟩ := J.touched b,
  obtain ⟨l,hl,h,hh,lo,hi⟩ := Tree.local_span J.order (J.deep b) a mem,
  obtain ⟨u,hu,eu⟩ := J.onto b l hl, obtain ⟨v,hv,ev⟩ := J.onto b h hh,
  exact ⟨u,hu,v,hv,eu.trans_le lo,hi.trans_eq ev.symm⟩
end

def plan : merged (option A) B U pos s.val.parent none :=
{ old := s.property.1, inj := J.inj, depth := J.depth,
  old_rank := λ v h,nat.lt_of_succ_le (J.rank v h).le,
  lost := Tree.deleted s.val.parent pos F, keep := J.root_kept,
  base := J.base, block := J.block, rep := J.rep, label := J.label,
  rep_pos := λ v h,(J.assigned v h).2, above := J.higher,
  before := J.before, groups := J.groups, span := J.span }

lemma incidence : capped J.E :=
begin
  intro q, obtain ⟨u,v,h⟩ := J.passes q,
  have sub : J.E q ⊆ ({u,v} : finset U),
  { intros z hz, rw [mem_insert,mem_singleton], exact h z hz },
  refine (card_le_of_subset sub).trans _,
  exact (card_insert_le _ _).trans (by rw card_singleton)
end
omit J

def make {inc : Hyper → ℕ → Prop} {Z : finset Hyper}
    (J : tour_input B U s (restriction inc Z) budget) :
    assembly B U s (deletions inc s Z) budget :=
{ M := J.plan, drop := λ a, by { unfold deletions, rw [mem_filter,and_iff_right (mem_univ a)], exact iff.rfl },
  E := J.E, disjoint := J.fresh, twice := J.incidence, buy := J.buy, tour := J.tour }
end tour_input

end RingAug
