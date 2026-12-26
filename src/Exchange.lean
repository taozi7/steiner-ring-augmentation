import Algorithm
import Normalize
import data.fintype.option

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

/- The slot type is A. In the parent map, none is the root. -/
variables {A Q L X H B U : Type} [fintype A] [fintype Q] [fintype U]
  {I : instance_data L X} {link : Q → L} {pos : option A → ℕ} {bounds : X → ℕ × ℕ}

def shore (pos : option A → ℕ) (bounds : X → ℕ × ℕ) (x : X) (v : option A) :=
  SRAP.inside (bounds x).1 (bounds x).2 (pos v)

def valid (I : instance_data L X) (link : Q → L) (pos : option A → ℕ) (bounds : X → ℕ × ℕ) :=
  {s : tree_state I link (shore pos bounds) // Tree.special pos s.parent none}

/-- Data before the local trees are opened. No candidate post-state,
    no assignment of old arcs to new arcs and no potential inequalities
    are fields of this structure. -/
structure assembly (B U : Type) [fintype U] (s : valid I link pos bounds)
    (D : finset A) (budget : ℝ) :=
(M : merged (option A) B U pos s.val.parent none)
(drop : ∀ a, M.lost (some a) ↔ a ∈ D)
(E : Q → finset U)
(disjoint : ∀ q, (s.val.W q).card ≠ 0 → E q = ∅)
(twice : capped E)
(buy : paid (fee I link) E ≤ budget)
(tour : ∀ x z, SRAP.enters (bounds x).1 (bounds x).2
    (M.label (M.before z)) (M.label z) → ∃ q, z ∈ E q ∧ I.hit (link q) x)

namespace assembly
variables {s : valid I link pos bounds} {D : finset A} {budget : ℝ}
  (J : assembly B U s D budget) (R : J.M.result)

def newW (q : Q) : finset A := univ.filter (λ a,
  (a ∈ s.val.W q ∧ a ∉ D) ∨
  (a ∈ D ∧ ∃ u ∈ J.E q, R.prev (some a) u))

lemma membership (q : Q) (a : A) : a ∈ J.newW R q ↔
    (a ∈ s.val.W q ∧ a ∉ D) ∨
    (a ∈ D ∧ ∃ u ∈ J.E q, R.prev (some a) u) :=
by simp [newW]

lemma oldonly (q : Q) (h : (s.val.W q).card ≠ 0) :
    J.newW R q = s.val.W q \ D :=
by { ext a, rw [J.membership,mem_sdiff], simp [J.disjoint q h] }

lemma emptyold (q : Q) (h : (s.val.W q).card = 0) (a : A) (ha : a ∈ J.newW R q) :
    ∃ u ∈ J.E q, R.prev (some a) u :=
begin
  rcases (J.membership R q a).mp ha with v|v,
  { have none' := v.1, rw card_eq_zero.mp h at none', exact (not_mem_empty _ none').elim },
  exact v.2
end

lemma bound : capped (J.newW R) :=
begin
  intro q, by_cases h : (s.val.W q).card = 0,
  { apply le_of_not_gt, intro many,
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp many,
    obtain ⟨x,hx,px⟩ := J.emptyold R q h a ha,
    obtain ⟨y,hy,py⟩ := J.emptyold R q h b hb,
    obtain ⟨z,hz,pz⟩ := J.emptyold R q h c hc,
    have dj : ∀ i j u v, R.prev (some i) u → R.prev (some j) v → i ≠ j → u ≠ v,
    { intros i j u v pi pj ne e, subst v, exact ne (option.some.inj (R.uniq _ _ _ pi pj)) },
    exact not_lt_of_ge (J.twice q) (two_lt_card_iff.mpr
      ⟨x,y,z,hx,hy,hz,dj _ _ _ _ px py ab,dj _ _ _ _ px pz ac,dj _ _ _ _ py pz bc⟩) },
  rw J.oldonly R q h,
  exact le_trans (card_le_of_subset (sdiff_subset _ _)) (s.val.cap q)
end

def after : valid I link pos bounds :=
⟨{ parent := R.parent,
   root := R.special.1.1,
   reach := R.special.1.2,
   W := J.newW R,
   cap := J.bound R,
   cert := begin
     intros x a hx hp,
     have h : SRAP.enters (bounds x).1 (bounds x).2 (pos (R.parent (some a))) (pos (some a)) :=
       ⟨hp,hx⟩,
     by_cases d : a ∈ D,
     { obtain ⟨z,pz,hz⟩ := R.new_hit _ ((J.drop a).mpr d) _ _ h,
       obtain ⟨q,hq,c⟩ := J.tour x z hz,
       exact ⟨q,(J.membership R q a).mpr (or.inr ⟨d,z,hq,pz⟩),c⟩ },
     { have e := R.old_hit (some a) (mt (J.drop a).mp d) _ _ h,
       obtain ⟨q,hq,c⟩ := s.val.cert x a hx e.1,
       exact ⟨q,(J.membership R q a).mpr (or.inl ⟨hq,d⟩),c⟩ }
   end },R.special⟩

lemma bill : fresh (fee I link) s.val.W (J.newW R) ≤ budget :=
begin
  apply le_trans _ J.buy, apply sum_le_sum, intros q hq,
  have nn : 0 ≤ fee I link q := I.nonneg _,
  by_cases h : (s.val.W q).card = 0,
  { rw if_pos h,
    by_cases a : (J.newW R q).card = 0,
    { unfold live, rw [if_pos a,zero_mul], split_ifs; simp [nn] },
    obtain ⟨v,hv⟩ := card_pos.mp (nat.pos_of_ne_zero a),
    obtain ⟨u,hu,_⟩ := J.emptyold R q h v hv,
    have b := ne_of_gt (card_pos.mpr (show (J.E q).nonempty,from ⟨u,hu⟩)),
    simp [live,a,b] },
  { rw if_neg h, simp [J.disjoint q h,live] }
end

include J
/-- Construct exactly the successor required by the search theorem. -/
theorem execute : ∃ t : valid I link pos bounds,
    inherited s.val.W t.val.W D ∧ fresh (fee I link) s.val.W t.val.W ≤ budget :=
begin
  obtain ⟨r⟩ := J.M.normalize,
  refine ⟨J.after r,_,J.bill r⟩, intros q h,
  refine ⟨id,_⟩, change J.newW r q ⊆ _,
  rw J.oldonly r q h, simp
end
end assembly

end RingAug
