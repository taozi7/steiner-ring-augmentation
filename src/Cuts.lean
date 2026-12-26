import Decomposition

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

variables {V L X Q A : Type}

/-- The endpoints of each undirected link. Distinct labels may be parallel. -/
def crosses (ends : L → V × V) (e : L) (Y : set V) : Prop :=
  ¬ ((ends e).1 ∈ Y ↔ (ends e).2 ∈ Y)

def adj (ends : L → V × V) (S : finset L) (u v : V) : Prop :=
  ∃ e ∈ S, ends e = (u,v) ∨ ends e = (v,u)

def lift_of (U C Y : set V) : Prop := ∀ v ∈ U, v ∈ Y ↔ v ∈ C

def straddles (ends : L → V × V) (S : finset L) (U C : set V) : Prop :=
  ∃ u v, u ∈ U ∧ v ∈ U ∧ u ∈ C ∧ v ∉ C ∧ SRAP.walk (adj ends S) u v

/-- Lemma 2.1 for EACH shore on the ring. No assumptions about the
    number of off-ring vertices or the shape of the shore are needed. -/
theorem component_lift_iff (ends : L → V × V) (S : finset L) (U C : set V) :
    (∀ Y, lift_of U C Y → ∃ e ∈ S, crosses ends e Y) ↔ straddles ends S U C :=
begin
  split,
  { intro hit, by_contra miss,
    let Y : set V := {v | ∃ u, u ∈ U ∧ u ∈ C ∧ SRAP.walk (adj ends S) u v},
    have hl : lift_of U C Y,
    { intros v hv, split,
      { rintro ⟨u,hu,hc,p⟩, by_contra h,
        exact miss ⟨u,v,hu,hv,hc,h,p⟩ },
      { intro hc, exact ⟨v,hv,hc,SRAP.walk.nil⟩ } },
    obtain ⟨e,he,h⟩ := hit Y hl,
    apply h, split,
    { rintro ⟨u,hu,hc,p⟩,
      exact ⟨u,hu,hc,SRAP.walk.snoc p ⟨e,he,or.inl prod.mk.eta.symm⟩⟩ },
    { rintro ⟨u,hu,hc,p⟩,
      exact ⟨u,hu,hc,SRAP.walk.snoc p ⟨e,he,or.inr prod.mk.eta.symm⟩⟩ } },
  { rintro ⟨u,v,hu,hv,hc,hn,p⟩ Y hl,
    obtain ⟨a,b,⟨e,he,h⟩,ha,hb⟩ := SRAP.first_entry (λ x, x ∉ Y) p
      (λ hh, hh ((hl u hu).mpr hc)) (λ hh, hn ((hl v hv).mp hh)),
    refine ⟨e,he,_⟩, unfold crosses, intro eqv, cases h with h h;
      rw h at eqv; dsimp at eqv,
    { exact ha (λ hin, hb (eqv.mp hin)) },
    { exact ha (λ hin, hb (eqv.mpr hin)) } }
end

/-- All full lifts of a specified family of shores. -/
def lifts (U : set V) (C : X → set V) := {p : X × set V // lift_of U (C p.1) p.2}

structure instance_data (L X : Type) :=
(cost : L → ℝ)
(nonneg : ∀ e, 0 ≤ cost e)
(hit : L → X → Prop)

def covers_all (I : instance_data L X) (S : finset L) :=
  ∀ x, ∃ e ∈ S, I.hit e x

def price (I : instance_data L X) (S : finset L) := ∑ e in S, I.cost e

def ring_data (ends : L → V × V) (U : set V) (C : X → set V) (c : L → ℝ)
    (hc : ∀ e, 0 ≤ c e) : instance_data L (lifts U C) :=
⟨c,hc,λ e x, crosses ends e x.val.2⟩

lemma ring_coverage (ends : L → V × V) (U : set V) (C : X → set V)
    (c : L → ℝ) (hc : ∀ e, 0 ≤ c e) (S : finset L) :
    covers_all (ring_data ends U C c hc) S ↔ ∀ x, straddles ends S U (C x) :=
begin
  split,
  { intros h x, apply (component_lift_iff _ _ _ _).mp,
    intros Y hY, exact h ⟨(x,Y),hY⟩ },
  { intros h x, exact (component_lift_iff ends S U (C x.val.1)).mpr
      (h x.val.1) x.val.2 x.property }
end

variables [fintype Q] (I : instance_data L X) (link : Q → L) (W : Q → finset A)

def active : finset Q := univ.filter (λ q, (W q).card ≠ 0)
def output : finset L := (active W).image link
def fee (q : Q) := I.cost (link q)

def covers_by_copies : Prop :=
  ∀ x, ∃ q, (W q).card ≠ 0 ∧ I.hit (link q) x

lemma recover (h : covers_by_copies I link W) : covers_all I (output link W) :=
begin
  intro x, obtain ⟨q,hq,hit⟩ := h x,
  exact ⟨link q,mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ q,hq⟩,rfl⟩,hit⟩
end

lemma output_bound [fintype A] : price I (output link W) ≤ paid (fee I link) W :=
begin
  have h : ∀ e ∈ output link W, ∃ q ∈ active W, e ∈ ({link q} : finset L),
  { intros e he, obtain ⟨q,hq,rfl⟩ := mem_image.mp he,
    exact ⟨q,hq,mem_singleton_self _⟩ },
  have b := cover_sum I.cost I.nonneg (output link W) (active W)
    (λ q, ({link q} : finset L)) h,
  unfold price, refine b.trans_eq _, simp only [sum_singleton,active,sum_filter,paid,fee,live],
  refine sum_congr rfl (λ q _, _), by_cases hq : (W q).card = 0; simp [hq]
end

/-- Certificate instantiated at the full lifts. Parent walks supply entries. -/
theorem certificate_recovers (s : SRAP.state A Q X)
    (uses : ∀ a q, s.uses a q ↔ a ∈ W q)
    (cert : SRAP.certified s (λ q, I.hit (link q))) (feas : SRAP.feasible s) :
    covers_by_copies I link W :=
begin
  intro x, obtain ⟨q,⟨a,ha⟩,hq⟩ := SRAP.actual cert feas x,
  exact ⟨q,ne_of_gt (card_pos.mpr ⟨a,(uses a q).mp ha⟩),hq⟩
end

lemma optimum_exists [fintype L] (feas : ∃ S, covers_all I S) :
    ∃ O, covers_all I O ∧ ∀ S, covers_all I S → price I O ≤ price I S :=
begin
  let good := univ.filter (covers_all I),
  obtain ⟨S,hS⟩ := feas,
  have ne : good.nonempty := ⟨S,mem_filter.mpr ⟨mem_univ _,hS⟩⟩,
  obtain ⟨O,hO,h⟩ := exists_min_image good (price I) ne,
  exact ⟨O,(mem_filter.mp hO).2,λ T ht, h T (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩
end

end RingAug
