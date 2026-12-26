/-
SRAP: structural proof kernel. Lean 3.51.1, standard prelude only.
C is a REAL cut (an interval and a placement of all off-ring vertices).
A is a universe of arc identities. Inactive identities have empty predicates.
Q is the set of paid copies. No finiteness assumption on these three types.
-/
namespace SRAP
universes u v w
variables {A : Type u} {Q : Type v} {C : Type w}

structure state (A : Type u) (Q : Type v) (C : Type w) :=
(enters : A → C → Prop)
(uses : A → Q → Prop)

def certified (s : state A Q C) (cross : Q → C → Prop) : Prop :=
∀ a X, s.enters a X → ∃ q, s.uses a q ∧ cross q X

def feasible (s : state A Q C) : Prop := ∀ X, ∃ a, s.enters a X

def real_cover (s : state A Q C) (cross : Q → C → Prop) : Prop :=
∀ X, ∃ q, (∃ a, s.uses a q) ∧ cross q X

theorem actual {s : state A Q C} {cross : Q → C → Prop}
    (hc : certified s cross) (hf : feasible s) : real_cover s cross :=
begin
  intro X,
  cases hf X with a h,
  cases hc a X h with q hq,
  exact ⟨q, ⟨a,hq.1⟩, hq.2⟩
end

-- No-split predecessor relation, oriented from child to parent.
structure step (s t : state A Q C) :=
(prev : A → A → Prop)
(unique : ∀ a b e, prev a e → prev b e → a = b)
(support : ∀ a q, t.uses a q ↔ ∃ e, prev a e ∧ s.uses e q)
(back : ∀ a X, t.enters a X → ∃ e, prev a e ∧ s.enters e X)

variables {s t z : state A Q C} {cross : Q → C → Prop}

def skip (s : state A Q C) : step s s :=
{ prev := eq,
  unique := λ a b e ha hb, ha.trans hb.symm,
  support := λ a q, ⟨λ h, ⟨a,rfl,h⟩,
                     λ h, exists.elim h (λ e he, he.1.symm ▸ he.2)⟩,
  back := λ a X h, ⟨a,rfl,h⟩ }

def compose (p : step s t) (r : step t z) : step s z :=
{ prev := λ a e, ∃ b, r.prev a b ∧ p.prev b e,
  unique := begin
    intros a b e ha hb,
    cases ha with x hx, cases hb with y hy,
    have hxy := p.unique x y e hx.2 hy.2,
    subst y, exact r.unique a b x hx.1 hy.1
  end,
  support := begin
    intros a q, split,
    { intro h,
      cases (r.support a q).mp h with b hb,
      cases (p.support b q).mp hb.2 with e he,
      exact ⟨e,⟨b,hb.1,he.1⟩,he.2⟩ },
    { intro h, cases h with e he, cases he.1 with b hb,
      exact (r.support a q).mpr ⟨b,hb.1,(p.support b q).mpr ⟨e,hb.2,he.2⟩⟩ }
  end,
  back := begin
    intros a X h,
    cases r.back a X h with b hb,
    cases p.back b X hb.2 with e he,
    exact ⟨e,⟨b,hb.1,he.1⟩,he.2⟩
  end }

theorem forward (p : step s t) (hc : certified s cross) : certified t cross :=
begin
  intros a X ha,
  cases p.back a X ha with e he,
  cases hc e X he.2 with q hq,
  exact ⟨q,(p.support a q).mpr ⟨e,he.1,hq.1⟩,hq.2⟩
end

theorem backward (p : step s t) (hf : feasible t) : feasible s :=
begin
  intro X, cases hf X with a ha,
  cases p.back a X ha with e he, exact ⟨e,he.2⟩
end

-- At an arbitrary intermediate point, a prefix and suffix suffice.
theorem intermediate (p : step s t) (r : step t z)
    (hc : certified s cross) (hf : feasible z) :
    certified t cross ∧ feasible t ∧ real_cover t cross :=
⟨forward p hc, backward r hf, actual (forward p hc) (backward r hf)⟩

-- Any chain of adjacent steps has a disjoint transitive provenance relation.
def chain (f : ℕ → state A Q C) (p : ∀ i, step (f i) (f (i+1))) :
  Π n : ℕ, step (f 0) (f n)
| 0 := skip (f 0)
| (n+1) := compose (chain n) (p n)

theorem iterate (f : ℕ → state A Q C) (p : ∀ i, step (f i) (f (i+1)))
    (i j : ℕ) (hc : certified (f 0) cross) (hf : feasible (f (i+j))) :
    certified (f i) cross ∧ feasible (f i) ∧ real_cover (f i) cross :=
intermediate (chain f p i) (chain (λ k, f (i+k))
  (λ k, p (i+k)) j) hc hf

def cap0 (s : state A Q C) (q : Q) : Prop := ∀ a, ¬s.uses a q
def cap1 (s : state A Q C) (q : Q) : Prop :=
∀ a b, s.uses a q → s.uses b q → a=b
def cap2 (s : state A Q C) (q : Q) : Prop :=
∀ a b c, s.uses a q → s.uses b q → s.uses c q → a=b ∨ a=c ∨ b=c

theorem caps (p : step s t) (q : Q) :
    (cap0 s q → cap0 t q) ∧ (cap1 s q → cap1 t q) ∧ (cap2 s q → cap2 t q) :=
begin
  refine ⟨_,_,_⟩,
  { intros h a ha, cases (p.support a q).mp ha with e he, exact h e he.2 },
  { intros h a b ha hb,
    cases (p.support a q).mp ha with e he,
    cases (p.support b q).mp hb with d hd,
    have ed := h e d he.2 hd.2, subst d,
    exact p.unique a b e he.1 hd.1 },
  { intros h a b c ha hb hc,
    cases (p.support a q).mp ha with e he,
    cases (p.support b q).mp hb with d hd,
    cases (p.support c q).mp hc with g hg,
    cases h e d g he.2 hd.2 hg.2 with ed rest,
    { subst d, exact or.inl (p.unique a b e he.1 hd.1) },
    cases rest with eg dg,
    { subst g, exact or.inr (or.inl (p.unique a c e he.1 hg.1)) },
    { subst g, exact or.inr (or.inr (p.unique b c d hd.1 hg.1)) } }
end

-- Geometry of elementary operations. No particular ring size is fixed.
def inside (l h x : ℕ) := l ≤ x ∧ x ≤ h
def enters (l h u v : ℕ) := ¬inside l h u ∧ inside l h v
def between (u x v : ℕ) := (u ≤ x ∧ x ≤ v) ∨ (v ≤ x ∧ x ≤ u)

theorem shorten {l h u x v : ℕ} (b : between u x v)
    (e : enters l h x v) : enters l h u v :=
begin
  refine ⟨_, e.2⟩, intro hu, apply e.1,
  cases b with b b,
  { exact ⟨le_trans hu.1 b.1, le_trans b.2 e.2.2⟩ },
  { exact ⟨le_trans e.2.1 b.1, le_trans b.2 hu.2⟩ }
end

theorem splice {l h u v : ℕ} (x : ℕ) (e : enters l h u v) :
    enters l h u x ∨ enters l h x v :=
or.elim (classical.em (inside l h x))
  (λ hx, or.inl ⟨e.1,hx⟩) (λ hx, or.inr ⟨hx,e.2⟩)

-- Generic finite walk over a relation, following parent pointers or witness arcs.
inductive walk {V : Type u} (edge : V → V → Prop) (x : V) : V → Prop
| nil : walk x
| snoc : ∀ {u v}, walk u → edge u v → walk v

variables {V : Type u} {E : V → V → Prop} {x y w : V}
theorem append (hxy : walk E x y) (hyw : walk E y w) : walk E x w :=
begin
  induction hyw with u v path e ih,
  { exact hxy },
  { exact walk.snoc ih e }
end

theorem first_entry (mem : V → Prop) (h : walk E x y)
    (hx : ¬mem x) (hy : mem y) : ∃ u v, E u v ∧ ¬mem u ∧ mem v :=
begin
  induction h with u v path e ih,
  { exact false.elim (hx hy) },
  { cases classical.em (mem u) with hu hu,
    { exact ih hu },
    { exact ⟨u,v,e,hu,hy⟩ } }
end

-- A directed cycle is traversed backwards by oldParent. A reset has new parent w.
-- If every start can reach a reset along the old cycle, all new chains reach w.
def follow (f : V → V) (a b : V) := f a = b

theorem open_path (oldParent newParent : V → V) (r : V)
    (rule : ∀ u, newParent u = r ∨ newParent u = oldParent u)
    (h : walk (follow oldParent) x y) :
    walk (follow newParent) x r ∨ walk (follow newParent) x y :=
begin
  induction h with u v path e ih,
  { exact or.inr walk.nil },
  { cases ih with done prev,
    { exact or.inl done },
    cases rule u with reset same,
    { exact or.inl (walk.snoc prev reset) },
    { exact or.inr (walk.snoc prev (same.trans e)) } }
end

theorem open_cycle (oldParent newParent : V → V) (r : V)
    (rule : ∀ u, newParent u = r ∨ newParent u = oldParent u)
    (reset : ∃ b, newParent b = r ∧ ∀ v, walk (follow oldParent) v b) :
    ∀ v, walk (follow newParent) v r :=
begin
  intro v, cases reset with b hb,
  cases open_path oldParent newParent r rule (hb.2 v) with h h,
  { exact h },
  { exact walk.snoc h hb.1 }
end

-- Pointer descent. A segment may have arbitrary length; depth drops at its end.
theorem glue (p : V → V) (r : V) (depth : V → ℕ)
    (blocks : ∀ v, v ≠ r → ∃ a, walk (follow p) v a ∧ depth a < depth v) :
    ∀ v, walk (follow p) v r :=
begin
  have main : ∀ n : ℕ, ∀ v, depth v = n → walk (follow p) v r,
  { intro n, induction n using nat.strong_induction_on with n ih,
    intros v hv, cases classical.em (v = r) with he he,
    { subst v, exact walk.nil },
    { cases blocks v he with a ha,
      have dec : depth a < n := hv ▸ ha.2,
      exact append ha.1 (ih (depth a) dec a rfl) } },
  exact λ v, main (depth v) v rfl
end

theorem reach_cut (p : V → V) (r : V) (depth : V → ℕ)
    (blocks : ∀ v, v ≠ r → ∃ a, walk (follow p) v a ∧ depth a < depth v)
    (mem : V → Prop) (hr : ¬mem r) (has : ∃ a, mem a) :
    ∃ v, mem v ∧ ¬mem (p v) :=
begin
  cases has with a ha,
  have witness := first_entry (λ u, ¬mem u) (glue p r depth blocks a)
                    (λ h, h ha) hr,
  cases witness with v hv, cases hv with u hu,
  have hp : p v = u := hu.1,
  have hm : mem v := classical.by_contradiction hu.2.1,
  exact ⟨v,hm,hp.symm ▸ hu.2.2⟩
end

-- Assemble the end tree, certificate flow, and arbitrary intermediate states.
-- The combinatorial construction supplies blocks and the step witnesses.
theorem joint (p : V → V) (r : V) (depth : V → ℕ)
    (blocks : ∀ v, v ≠ r → ∃ a, walk (follow p) v a ∧ depth a < depth v)
    (mem : C → V → Prop) (proper : ∀ X, ¬mem X r ∧ ∃ a, mem X a)
    (arc : ∀ X v, mem X v → ¬mem X (p v) → ∃ e, z.enters e X)
    (before : step s t) (after_step : step t z)
    (hc : certified s cross) (bound : ∀ q, cap2 s q) :
    feasible z ∧ real_cover z cross ∧ feasible t ∧ real_cover t cross ∧
    (∀ q, cap2 t q ∧ cap2 z q) :=
begin
  have end_ok : feasible z,
  { intro X,
    cases reach_cut p r depth blocks (mem X) (proper X).1 (proper X).2 with v hv,
    exact arc X v hv.1 hv.2 },
  have mid := intermediate before after_step hc end_ok,
  have safe := actual (forward (compose before after_step) hc) end_ok,
  refine ⟨end_ok,safe,mid.2.1,mid.2.2,_⟩,
  intro q, have b := (caps before q).2.2 (bound q),
  exact ⟨b,(caps after_step q).2.2 b⟩
end

-- Hyperlink DP: if v is the deepest root of the union and lies in a
-- child set then the deepest root of the child equals v. The 'above'
-- relation on terminals is the ancestor relation including equality.
theorem flag_merge {T : Type u} (above : T → T → Prop)
    (anti : ∀ x y, above x y → above y x → x=y)
    (v u w : T) (S U : T → Prop)
    (sv : above v u) (uv : above v w)
    (hs : ∀ x, S x → above u x) (hu : ∀ x, U x → above w x) :
    (S v ∨ U v) ↔ ((u=v ∧ S u) ∨ (w=v ∧ U w)) :=
begin
  split,
  { intro h, cases h with a b,
    { have he := anti u v (hs v a) sv, exact or.inl ⟨he,he.symm ▸ a⟩ },
    { have he := anti w v (hu v b) uv, exact or.inr ⟨he,he.symm ▸ b⟩ } },
  { intro h, cases h with a b,
    { exact or.inl (a.1 ▸ a.2) },
    { exact or.inr (b.1 ▸ b.2) } }
end

-- Unbounded iteration of additive integer bounds after clearing denominators.
def total {W : Type u} (f : W → ℕ) : list W → ℕ
| [] := 0
| (a::as) := f a + total as

theorem sum_bound {W : Type u} (f g : W → ℕ) (h : ∀ i, f i ≤ g i) (xs : list W) :
  total f xs ≤ total g xs :=
begin
  induction xs with a rest ih,
  { exact le_refl 0 },
  { exact nat.add_le_add (h a) ih }
end

theorem budget {W : Type u} (f g : W → ℕ) (h : ∀ i, f i ≤ g i)
    (xs : list W) (i : W) (mem : i ∈ xs) (strict : f i < g i) :
    total f xs < total g xs :=
begin
  induction xs with a rest ih,
  { cases mem },
  { cases mem with eqhead hrest,
    { subst a,
      exact lt_of_lt_of_le (nat.add_lt_add_right strict (total f rest))
        (nat.add_le_add_left (sum_bound f g h rest) (g i)) },
    { exact lt_of_le_of_lt (nat.add_le_add_right (h a) (total f rest))
        (nat.add_lt_add_left (ih hrest) (g a)) } }
end

theorem telescope (p : ℕ → ℕ) (loss n : ℕ)
    (step_decrease : ∀ i, i < n → p (i+1) + loss ≤ p i) :
    p n + n * loss ≤ p 0 :=
begin
  induction n with n ih,
  { rw [nat.zero_mul,nat.add_zero] },
  { rw [nat.succ_mul, ←nat.add_assoc, nat.add_right_comm],
    exact le_trans (nat.add_le_add_right (step_decrease n (nat.lt_succ_self n)) (n*loss))
      (ih (λ i hi,step_decrease i (nat.lt_trans hi (nat.lt_succ_self n)))) }
end

-- Deletion criterion. A is the type of selected hyperlinks, H the incidence
-- relation. "carry" and "interlace" are the two local order facts about
-- sharing/alternating endpoints (see the manuscript and the SMT checks).
def carry {A : Type u} (E : A → A → Prop) (H : A → ℕ → Prop) : Prop :=
∀ a b, E a b → ∀ l h, (∀ x, H a x → inside l h x) →
  ∃ y, H b y ∧ inside l h y

def covers (H : A → ℕ → Prop) (l h : ℕ) : Prop :=
∃ a x y, H a x ∧ H a y ∧ inside l h x ∧ ¬inside l h y

def in_block (E : A → A → Prop) (H : A → ℕ → Prop) (o : A) (x : ℕ) :=
∃ a, walk E o a ∧ H a x

theorem reverse_path {a b : A} {G : A → A → Prop}
    (sym : ∀ a b, G a b → G b a) (h : walk G a b) : walk G b a :=
begin
  induction h with u v path e ih,
  { exact walk.nil },
  { exact append (walk.snoc walk.nil (sym u v e)) ih }
end

theorem blocked_path {H : A → ℕ → Prop} {G : A → A → Prop} {a b : A}
    (touch : carry G H) {l h : ℕ} (miss : ¬covers H l h)
    (path : walk G a b) (start : ∃ x, H a x ∧ inside l h x) :
    ∀ y, H b y → inside l h y :=
begin
  have all_in : ∀ s, (∃ x, H s x ∧ inside l h x) → ∀ y, H s y → inside l h y,
  { intros s hit y hy, cases hit with x hx,
    exact classical.by_contradiction (λ ho, miss ⟨s,x,y,hx.1,hy,hx.2,ho⟩) },
  induction path with u v p e ih,
  { exact all_in a start },
  { exact all_in v (touch u v e l h ih) }
end

theorem span_filled {H : A → ℕ → Prop} {G : A → A → Prop}
    {o b : A} (touch : carry G H) (p : walk G o b) (x : ℕ)
    (low : ∃ y, H o y ∧ y ≤ x) (high : ∃ z, H b z ∧ x ≤ z) :
    ∃ a i j, walk G o a ∧ H a i ∧ H a j ∧ i ≤ x ∧ x ≤ j :=
begin
  induction p with u v path e ih,
  { cases low with i hi, cases high with j hj,
    exact ⟨o,i,j,walk.nil,hi.1,hj.1,hi.2,hj.2⟩ },
  { cases classical.em (∃ z, H u z ∧ x ≤ z) with up down,
    { exact ih up },
    have small : ∀ y, H u y → inside 0 x y,
    { intros y hy, refine ⟨nat.zero_le y,_⟩,
      exact le_of_lt (lt_of_not_ge (λ h, down ⟨y,hy,h⟩)) },
    cases touch u v e 0 x small with i hi,
    cases high with j hj,
    exact ⟨v,i,j,walk.snoc path e,hi.1,hj.1,hi.2.2,hj.2⟩ }
end

theorem drop_criterion {H : A → ℕ → Prop} {G : A → A → Prop}
    (sym : ∀ a b, G a b → G b a) (touch : carry G H)
    (interlace : ∀ a b i j x y, H a i → H a j → H b x → H b y →
       i ≤ x → x ≤ j → ¬inside i j y → G a b)
    (o : A) (v lo hi l h : ℕ)
    (anchor : H o l) (top : in_block G H o h)
    (bounds : ∀ y, in_block G H o y → inside l h y)
    (marked : in_block G H o v) :
    (∀ i j, inside i j v → lo ≤ i → j ≤ hi → covers H i j) ↔
      (∃ y, in_block G H o y ∧ ¬inside lo hi y) :=
begin
  split,
  { intro all_hit, apply classical.by_contradiction, intro no_escape,
    have contained : ∀ y, in_block G H o y → inside lo hi y,
    { intros y hy, exact classical.by_contradiction (λ hno, no_escape ⟨y,hy,hno⟩) },
    have low : in_block G H o l := ⟨o,walk.nil,anchor⟩,
    cases all_hit l h (bounds v marked) (contained l low).1 (contained h top).2 with b pair,
    cases pair with x xy, cases xy with y hit,
    cases top with z hz,
    cases span_filled touch hz.1 x ⟨l,anchor,hit.2.2.1.1⟩ ⟨h,hz.2,hit.2.2.1.2⟩ with a ha,
    cases ha with i hi', cases hi' with j w,
    have ilo := (bounds i ⟨a,w.1,w.2.1⟩).1,
    have jhi := (bounds j ⟨a,w.1,w.2.2.1⟩).2,
    have out : ¬inside i j y :=
      λ hy, hit.2.2.2 ⟨le_trans ilo hy.1,le_trans hy.2 jhi⟩,
    have link := interlace a b i j x y w.2.1 w.2.2.1 hit.1 hit.2.1 w.2.2.2.1 w.2.2.2.2 out,
    exact hit.2.2.2 (bounds y ⟨b,walk.snoc w.1 link,hit.2.1⟩) },
  { intros esc i j vij li jh, cases esc with y hy,
    cases marked with a ha, cases hy.1 with b hb,
    apply classical.by_contradiction, intro miss,
    have go := append (reverse_path sym ha.1) hb.1,
    have xy := blocked_path touch miss go ⟨v,ha.2,vij⟩ y hb.2,
    exact hy.2 ⟨le_trans li xy.1,le_trans xy.2 jh⟩ }
end

-- Tight example, with money multiplied by 4t. L = 3t - 2 is half
-- the path price. Each arc has at least one supporting copy. The paper
-- constructs charge by distributing each copy's own potential.
theorem trap (use : A → Q → Prop) (star : Q → Prop) (L : ℕ)
    (charge : A → Q → ℕ) (paid : A → ℕ) (arcs : list A) (phi : ℕ)
    (nonempty : ∀ a, ∃ q, use a q)
    (single : ∀ a q, use a q → (∀ b, use a b → b=q) →
            ¬star q ∧ L+L ≤ paid a)
    (pair : ∀ a q b, use a q → use a b → b ≠ q → charge a q + charge a b ≤ paid a)
    (floor : ∀ a q, use a q → L ≤ charge a q)
    (extra : ∀ a q, use a q → star q → L < charge a q)
    (account : total paid arcs ≤ phi) (stop : phi ≤ total (λ _ : A, L+L) arcs) :
    ∀ a, a ∈ arcs → ∀ q, use a q → ¬star q :=
begin
  have point : ∀ a q, use a q → L+L ≤ paid a ∧ (star q → L+L < paid a),
  { intros a q hq,
    cases classical.em (∃ b, use a b ∧ b ≠ q) with second no_second,
    { cases second with b hb,
      have cap := pair a q b hq hb.1 hb.2,
      have right := floor a b hb.1,
      refine ⟨le_trans (nat.add_le_add (floor a q hq) right) cap,_⟩,
      intro st, exact lt_of_lt_of_le
        (lt_of_lt_of_le (nat.add_lt_add_right (extra a q hq st) L)
          (nat.add_le_add_left right (charge a q))) cap },
    { have solo := single a q hq
        (λ b h, classical.by_contradiction (λ neq, no_second ⟨b,h,neq⟩)),
      exact ⟨solo.2,λ st, false.elim (solo.1 st)⟩ } },
  have all_paid : ∀ a, L+L ≤ paid a,
  { intro a, cases nonempty a with q hq, exact (point a q hq).1 },
  intros a ha q hq st,
  have gap := budget (λ _ : A, L+L) paid all_paid arcs a ha ((point a q hq).2 st),
  exact (not_le_of_gt gap) (le_trans account stop)
end

-- The concrete overlap relation: a point of either set lies in the
-- span of two points of the other. Repetition is allowed for a shared point.
def bridges (H : A → ℕ → Prop) (a b : A) : Prop :=
∃ i j x, H a i ∧ H a j ∧ H b x ∧ i ≤ x ∧ x ≤ j

def adjacent (H : A → ℕ → Prop) (a b : A) : Prop :=
bridges H a b ∧ bridges H b a

theorem linked_carry (H : A → ℕ → Prop) : carry (adjacent H) H :=
begin
  intros a b hit l h mem,
  cases hit.1 with i p, cases p with j p, cases p with x p,
  exact ⟨x,p.2.2.1,le_trans (mem i p.1).1 p.2.2.2.1,
    le_trans p.2.2.2.2 (mem j p.2.1).2⟩
end

theorem exact_drop (H : A → ℕ → Prop) (o : A) (v lo hi l h : ℕ)
    (anchor : H o l) (top : in_block (adjacent H) H o h)
    (bounds : ∀ y, in_block (adjacent H) H o y → inside l h y)
    (marked : in_block (adjacent H) H o v) :
    (∀ i j, inside i j v → lo ≤ i → j ≤ hi → covers H i j) ↔
      (∃ y, in_block (adjacent H) H o y ∧ ¬inside lo hi y) :=
begin
  refine drop_criterion (λ a b e, ⟨e.2,e.1⟩) (linked_carry H) _ o v lo hi l h
    anchor top bounds marked,
  intros a b i j x y ha hj hx hy ix xj ho,
  refine ⟨⟨i,j,x,ha,hj,hx,ix,xj⟩,_⟩,
  cases le_total y i with left right,
  { exact ⟨y,x,i,hy,hx,ha,left,ix⟩ },
  { have ypos : j ≤ y := le_of_lt (lt_of_not_ge (λ yj, ho ⟨right,yj⟩)),
    exact ⟨x,y,j,hx,hy,hj,xj,ypos⟩ }
end

-- The no-touch case follows from the one-point interval at v.
theorem untouched (H : A → ℕ → Prop) (v lo hi : ℕ)
    (ok : inside lo hi v) (none_at : ∀ a, ¬H a v) :
    ¬(∀ i j, inside i j v → lo ≤ i → j ≤ hi → covers H i j) :=
begin
  intro all_hit,
  cases all_hit v v ⟨le_refl _,le_refl _⟩ ok.1 ok.2 with a ha,
  cases ha with x hx, cases hx with y w,
  have veq : v=x := le_antisymm w.2.2.1.1 w.2.2.1.2,
  exact none_at a (veq.symm ▸ w.1)
end

-- Reattach one child to a vertex that is no deeper than the child.
-- The fixed point of the old parent map is the root.
theorem up_depth (p : V → V) (depth : V → ℕ)
    (dec : ∀ a, p a = a ∨ depth (p a) < depth a)
    (path : walk (follow p) x y) : x=y ∨ depth y < depth x :=
begin
  induction path with a b w e ih,
  { exact or.inl rfl },
  { have eqn : p a=b := e,
    cases dec a with he hd,
    { have ab : a=b := he.symm.trans eqn, exact ab ▸ ih },
    { have lt : depth b < depth a := eqn ▸ hd,
      cases ih with h h,
      { subst a, exact or.inr lt },
      { exact or.inr (lt_trans lt h) } } }
end

theorem reattach (p q : V → V) (depth : V → ℕ) (r v x : V)
    (rooted : ∀ a, walk (follow p) a r)
    (dec : ∀ a, p a = a ∨ depth (p a) < depth a)
    (different : x ≠ v) (safe : depth x ≤ depth v)
    (change : q v=x) (same : ∀ a, a ≠ v → q a=p a) :
    ∀ a, walk (follow q) a r :=
begin
  have x_safe : ∀ y, walk (follow p) x y → walk (follow q) x y,
  { intros y path, induction path with a b w e ih,
    { exact walk.nil },
    { have away : a ≠ v,
      { intro av, subst a,
        cases up_depth p depth dec w with hv lt,
        { exact different hv },
        { exact (not_le_of_gt lt) safe } },
      exact walk.snoc ih ((same a away).trans e) } },
  have vr : walk (follow q) v r :=
    append (walk.snoc walk.nil change) (x_safe r (rooted x)),
  have sim : ∀ a b, walk (follow p) a b →
      walk (follow q) a r ∨ walk (follow q) a b,
  { intros a b path, induction path with u z w e ih,
    { exact or.inr walk.nil },
    { cases ih with done prev,
      { exact or.inl done },
      cases classical.em (u=v) with eq ne',
      { subst u, exact or.inl (append prev vr) },
      { exact or.inr (walk.snoc prev ((same u ne').trans e)) } } },
  intro a, exact or.elim (sim a r (rooted a)) id id
end

-- z lies strictly inside the first arc, t inside the second.
-- Each candidate parent is an endpoint of the opposite arc.
theorem choose_crossing (depth : V → ℕ) (u v a b z t : V)
    (uv : depth u < depth v) (ab : depth a < depth b)
    (hz : z=a ∨ z=b) (ht : t=u ∨ t=v) :
    depth z ≤ depth v ∨ depth t ≤ depth b :=
begin
  cases le_total (depth b) (depth v) with h h,
  { left, cases hz with he he,
    { subst z, exact le_trans (le_of_lt ab) h },
    { subst z, exact h } },
  { right, cases ht with he he,
    { subst t, exact le_trans (le_of_lt uv) h },
    { subst t, exact h } }
end

end SRAP

#print axioms SRAP.iterate
#print axioms SRAP.caps
#print axioms SRAP.shorten
#print axioms SRAP.splice
#print axioms SRAP.first_entry
#print axioms SRAP.open_cycle
#print axioms SRAP.glue
#print axioms SRAP.reach_cut
#print axioms SRAP.joint
#print axioms SRAP.flag_merge
#print axioms SRAP.sum_bound
#print axioms SRAP.budget
#print axioms SRAP.telescope
#print axioms SRAP.up_depth
#print axioms SRAP.reattach
#print axioms SRAP.choose_crossing
#print axioms SRAP.exact_drop
#print axioms SRAP.untouched
#print axioms SRAP.reverse_path
#print axioms SRAP.blocked_path
#print axioms SRAP.span_filled
#print axioms SRAP.drop_criterion
#print axioms SRAP.trap
