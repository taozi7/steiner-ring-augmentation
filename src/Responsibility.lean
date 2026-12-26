import Order

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Tree
variables {V : Type} {r : V} {p : V → V} {pos : V → ℕ} {x y z : V}

lemma branch (tree : rooted p r) (h : below p x z) (ne : x ≠ z) :
    ∃ a, below p x a ∧ p a=z ∧ a ≠ r :=
begin
  unfold below at h, induction h with u v path e ih,
  { exact (ne rfl).elim },
  have eq : p u=v := e,
  by_cases rt : u=r,
  { subst u, rw tree.1 at eq, subst v, exact ih ne },
  exact ⟨u,path,eq,rt⟩
end

lemma outside_side {a b c u v : ℕ} (bad : ¬SRAP.between a c b)
    (h : a < c ∧ u < c ∨ c < a ∧ c < u)
    (k : b < c ∧ v < c ∨ c < b ∧ c < v) :
    (u < c ∧ v < c) ∨ (c < u ∧ c < v) :=
begin
  rcases sides bad with ⟨l,r⟩|⟨l,r⟩,
  { exact or.inl ⟨(h.resolve_right (λ t,lt_asymm l t.1)).2,
      (k.resolve_right (λ t,lt_asymm r t.1)).2⟩ },
  { exact or.inr ⟨(h.resolve_left (λ t,lt_asymm l t.1)).2,
      (k.resolve_left (λ t,lt_asymm r t.1)).2⟩ }
end

lemma lca_between (s : special pos p r) (left : ∀ v, pos r ≤ pos v)
    (inj : function.injective pos) (d : V → ℕ) (rank : ∀ v,v ≠ r → d (p v)+1=d v)
    (a : below p x z) (b : below p y z)
    (deep : ∀ v, below p x v → below p y v → d v ≤ d z) :
    SRAP.between (pos x) (pos z) (pos y) :=
begin
  by_contra bad, have sd := sides bad,
  have nx : x ≠ z := λ e, sd.elim (λ h,(ne_of_lt h.1) (congr_arg pos e))
    (λ h,(ne_of_gt h.1) (congr_arg pos e)),
  have ny : y ≠ z := λ e, sd.elim (λ h,(ne_of_lt h.2) (congr_arg pos e))
    (λ h,(ne_of_gt h.2) (congr_arg pos e)),
  obtain ⟨u,xu,uz,ur⟩ := branch s.1 a nx,
  obtain ⟨v,yv,vz,vr⟩ := branch s.1 b ny,
  have eq : u=v,
  { by_contra ne, apply (s.2 u v ur vr ne).2,
    have l := side s left inj xu ur, have g := side s left inj yv vr,
    rw uz at l, rw vz at g,
    refine ⟨uz.trans vz.symm,_⟩, rw uz, exact outside_side bad l g },
  subst v, have h := rank u ur, rw uz at h,
  exact not_le_of_gt (nat.lt_of_succ_le h.le) (deep u xu yv)
end

variables [fintype V]

def convex (pos : V → ℕ) (C : V → Prop) :=
  ∀ a b v, C a → C b → SRAP.between (pos a) (pos v) (pos b) → C v

/-- v is the first vertex in C along the root-to-v path. -/
def first (p : V → V) (C : V → Prop) (v : V) :=
  C v ∧ ∀ a, C a → below p v a → a=v

lemma meet_inside (s : special pos p r) (left : ∀ v, pos r ≤ pos v)
    (inj : function.injective pos) {C : V → Prop} (cv : convex pos C)
    (cx : C x) (cy : C y) : ∃ z, C z ∧ below p x z ∧ below p y z :=
begin
  obtain ⟨d,k⟩ := depth_exists s.1,
  let D := univ.filter (λ z,below p x z ∧ below p y z),
  have mem : ∀ z, z ∈ D ↔ below p x z ∧ below p y z := by { intro z,simp [D] },
  have ne : D.nonempty := ⟨r,(mem r).mpr ⟨s.1.2 _,s.1.2 _⟩⟩,
  obtain ⟨z,hz,m⟩ := exists_max_image D d ne,
  obtain ⟨u,v⟩ := (mem z).mp hz,
  exact ⟨z,cv x y z cx cy (lca_between s left inj d k u v
      (λ a h₁ h₂,m a ((mem a).mpr ⟨h₁,h₂⟩))),u,v⟩
end

theorem unique_first (s : special pos p r) (left : ∀ v, pos r ≤ pos v)
    (inj : function.injective pos) {C : V → Prop} (cv : convex pos C)
    (ne : ∃ v, C v) : ∃! v, first p C v :=
begin
  obtain ⟨d,k⟩ := depth_exists s.1,
  obtain ⟨x,hx⟩ := ne,
  have has : (univ.filter C).nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩,
  obtain ⟨v,hv,least⟩ := exists_min_image _ d has,
  have one : first p C v,
  { refine ⟨(mem_filter.mp hv).2,_⟩, intros a ha path,
    cases lower_depth s.1 d k path with eq lt,
    { exact eq.symm }, exact (not_le_of_gt lt (least a (mem_filter.mpr ⟨mem_univ _,ha⟩))).elim },
  refine ⟨v,one,_⟩, intros u two,
  obtain ⟨a,ca,va,ua⟩ := meet_inside s left inj cv one.1 two.1,
  exact (two.2 a ca ua).symm.trans (one.2 a ca va)
end

theorem responsible_iff (s : special pos p r) (left : ∀ v, pos r ≤ pos v)
    (inj : function.injective pos) {C : V → Prop} (cv : convex pos C) (v : V) :
    first p C v ↔ C v ∧ ∀ x, C x → below p x v :=
begin
  split,
  { intro h, refine ⟨h.1,_⟩, intros x cx,
    obtain ⟨a,ca,va,xa⟩ := meet_inside s left inj cv h.1 cx,
    rw ←h.2 a ca va, exact xa },
  { rintro ⟨cv,h⟩, refine ⟨cv,_⟩, intros a ca va,
    obtain ⟨d,k⟩ := depth_exists s.1,
    cases lower_depth s.1 d k (h a ca) with e l, exact e,
    cases lower_depth s.1 d k va with g t, exact g.symm, exact (lt_asymm l t).elim }
end
end Tree

end RingAug
