import Responsibility

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Tree
variables {V : Type} [fintype V] {r : V} {p : V → V} {pos : V → ℕ}
  {d : V → ℕ} {X : set ℕ} {v w : V}

structure ordered (p : V → V) (r : V) (pos d : V → ℕ) : Prop :=
(tree : special pos p r)
(left : ∀ v, pos r ≤ pos v)
(inj : function.injective pos)
(rank : ∀ v, v ≠ r → d (p v)+1 = d v)

def contains (p : V → V) (pos : V → ℕ) (v : V) (x : ℕ) :=
  ∀ a, SRAP.between (pos v) (pos a) x → below p a v
def candidate (p : V → V) (pos : V → ℕ) (X : set ℕ) (v : V) :=
  ∀ x ∈ X, contains p pos v x
def deepest (p : V → V) (pos d : V → ℕ) (X : set ℕ) (v : V) :=
  candidate p pos X v ∧ ∀ u, candidate p pos X u → d u ≤ d v

lemma sandwich {a b c x : ℕ} (h : SRAP.between a c b) :
    SRAP.between a c x ∨ SRAP.between b c x :=
by { unfold SRAP.between at *, omega }

lemma subspan {a b x l h : ℕ} (g : SRAP.between a b x) (low : l ≤ x) (high : x ≤ h) :
    SRAP.between a b l ∨ SRAP.between a b h :=
by { unfold SRAP.between at *, omega }

lemma extremes (l h : ℕ) (lo : l ∈ X) (hi : h ∈ X)
    (bounds : ∀ x ∈ X, l ≤ x ∧ x ≤ h) :
    candidate p pos X v ↔ candidate p pos {l,h} v :=
begin
  split,
  { intros c x hx, rcases set.mem_insert_iff.mp hx with eq|eq,
    { rw eq, exact c l lo }, change x=h at eq, rw eq, exact c h hi },
  { intros c x hx a ha,
    exact (subspan ha (bounds x hx).1 (bounds x hx).2).elim
      (c l (by simp) a) (c h (by simp) a) }
end

lemma member_descends (h : candidate p pos X v) (a : V) (ha : pos a ∈ X) :
    below p a v :=
begin
  apply h (pos a) ha a,
  exact (le_total (pos v) (pos a)).elim (λ k,or.inl ⟨k,le_rfl⟩) (λ k,or.inr ⟨le_rfl,k⟩)
end

lemma flag (o : ordered p r pos d) (a : candidate p pos X v)
    (top : ∀ u, candidate p pos X u → d u ≤ d w)
    (b : candidate p pos X w) (h : pos v ∈ X) : v=w :=
begin
  cases lower_depth o.tree.1 d o.rank (member_descends b v h) with eq lt,
  { exact eq }, exact (not_le_of_gt lt (top v a)).elim
end

lemma contains_chain (o : ordered p r pos d) (x : ℕ) (a : contains p pos v x)
    (b : contains p pos w x) : below p v w ∨ below p w v :=
begin
  let D := univ.filter (λ z,below p v z ∧ below p w z),
  have mem : ∀ z, z ∈ D ↔ below p v z ∧ below p w z := by { intro z, simp [D] },
  have ne : D.nonempty := ⟨r,(mem r).mpr ⟨o.tree.1.2 v,o.tree.1.2 w⟩⟩,
  obtain ⟨z,hz,m⟩ := exists_max_image D d ne,
  obtain ⟨u,t⟩ := (mem z).mp hz,
  have between := lca_between o.tree o.left o.inj d o.rank u t
    (λ y h k,m y ((mem y).mpr ⟨h,k⟩)),
  rcases (show SRAP.between (pos v) (pos z) x ∨ SRAP.between (pos w) (pos z) x, from sandwich between) with h|h,
  { exact or.inr (SRAP.append t (a z h)) }, exact or.inl (SRAP.append u (b z h))
end

/-- Local roots exist even for sets containing no terminal. -/
theorem local_unique (o : ordered p r pos d) (ne : X.nonempty) :
    ∃! v, deepest p pos d X v :=
begin
  let D := univ.filter (candidate p pos X),
  have mem : ∀ z, z ∈ D ↔ candidate p pos X z := by { intro z,simp [D] },
  have nn : D.nonempty := ⟨r,(mem r).mpr (λ x hx a _,o.tree.1.2 a)⟩,
  obtain ⟨v,hv,m⟩ := exists_max_image D d nn,
  have a : deepest p pos d X v := ⟨(mem v).mp hv,λ z hz,m z ((mem z).mpr hz)⟩,
  refine ⟨v,a,_⟩, intros w b, obtain ⟨x,hx⟩ := ne,
  cases contains_chain o x (a.1 _ hx) (b.1 _ hx) with h h,
  { exact (lower_depth o.tree.1 d o.rank h).elim eq.symm
      (λ l,(not_le_of_gt l (b.2 v a.1)).elim) },
  { exact (lower_depth o.tree.1 d o.rank h).elim id
      (λ l,(not_le_of_gt l (a.2 w b.1)).elim) }
end

lemma same_half {a b c x y : ℕ}
    (h : a < c ∧ x < c ∨ c < a ∧ c < x)
    (k : a < c ∧ y < c ∨ c < a ∧ c < y)
    (q : SRAP.between x b y) :
    ((b < c ∧ x < c) ∨ (c < b ∧ c < x)) ∧
    (b=x ∨ SRAP.between c b y ∨ interior c b x) :=
by { unfold SRAP.between interior at *, omega }

lemma child_same {b c x y : ℕ}
    (h : b < c ∧ x < c ∨ c < b ∧ c < x)
    (k : b < c ∧ y < c ∨ c < b ∧ c < y) :
    x < c ∧ y < c ∨ c < x ∧ c < y :=
by omega

/-- A nonempty terminal intersection places the deepest root inside
    the numerical span of the selected positions. -/
theorem local_span (o : ordered p r pos d) (best : deepest p pos d X v)
    (a : V) (mem : pos a ∈ X) : ∃ i ∈ X, ∃ j ∈ X, i ≤ pos v ∧ pos v ≤ j :=
begin
  by_contra out,
  have ne : a ≠ v := λ e,out ⟨pos a,mem,pos a,mem,
    (congr_arg pos e).le,(congr_arg pos e).ge⟩,
  obtain ⟨u,au,uv,ur⟩ := branch o.tree.1 (member_descends best.1 a mem) ne,
  have side₁ := side o.tree o.left o.inj au ur, rw uv at side₁,
  have all : ∀ y ∈ X, (pos a < pos v ∧ y < pos v) ∨ (pos v < pos a ∧ pos v < y),
  { intros y hy, rcases lt_or_gt_of_ne (o.inj.ne ne) with l|g,
    { exact or.inl ⟨l,lt_of_not_ge (λ z,out ⟨_,mem,y,hy,l.le,z⟩)⟩ },
    { exact or.inr ⟨g,lt_of_not_ge (λ z,out ⟨y,hy,_,mem,z,le_of_lt g⟩)⟩ } },
  have cu : candidate p pos X u,
  { intros y hy b h, obtain ⟨s,q⟩ := same_half side₁ (all y hy) h,
    have bv : below p b v,
    { rcases q with eq|bet|mid,
      { rw o.inj eq, exact SRAP.walk.snoc SRAP.walk.nil uv },
      { exact best.1 y hy b bet },
      { rw ←uv at mid ⊢, exact under_arc o.tree o.left o.inj mid } },
    have diff : b ≠ v := λ eq, s.elim
      (λ h,(ne_of_lt h.1) (congr_arg pos eq)) (λ h,(ne_of_gt h.1) (congr_arg pos eq)),
    obtain ⟨w,bw,wv,wr⟩ := branch o.tree.1 bv diff,
    have other := side o.tree o.left o.inj bw wr, rw wv at other,
    have eq : u=w,
    { by_contra neq, apply (o.tree.2 u w ur wr neq).2,
      refine ⟨uv.trans wv.symm,_⟩, rw uv, exact child_same s other },
    rw eq, exact bw },
  have k := o.rank u ur, rw uv at k,
  exact not_le_of_gt (nat.lt_of_succ_le k.le) (best.2 u cu)
end
end Tree

end RingAug
