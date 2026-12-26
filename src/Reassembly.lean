import Opening
import Forest

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Tree
variables {V B U : Type} {r : V} {p q : V → V}

/- A component may have its base in another component, or two
   components may have the same base. Only the deleted heads are owned. -/
structure attachment (q : V → V) (lost : V → Prop) (owner : V → B)
    (base : B → V) (rank : V → ℕ) : Prop :=
(par : ∀ v, lost v → q v = base (owner v) ∨
    lost (q v) ∧ owner (q v) = owner v ∧ rank (q v) < rank v)

lemma back_to_base {lost : V → Prop} {owner : V → B} {base : B → V} {rank : V → ℕ}
    (h : attachment q lost owner base rank) :
    ∀ v, lost v → SRAP.walk (SRAP.follow q) v (base (owner v)) :=
begin
  suffices aux : ∀ n : ℕ, ∀ v, rank v = n → lost v →
      SRAP.walk (SRAP.follow q) v (base (owner v)),
  { exact λ v,aux _ v rfl },
  intro n, induction n using nat.strong_induction_on with k ih,
  intros v eq hv, rcases h.par v hv with done|⟨hv',same,dec⟩,
  { exact SRAP.walk.snoc SRAP.walk.nil done },
  rw ←same,
  exact SRAP.append (Tours.link q v) (ih _ (dec.trans_eq eq) _ rfl hv')
end

/-- Lemma 3.6 with no disjointness requirement on the roots. -/
lemma simultaneous {lost : V → Prop} {owner : V → B} {base : B → V} {rank : V → ℕ}
    (old : rooted p r) (h : attachment q lost owner base rank)
    (d : V → ℕ) (old_rank : ∀ v, v ≠ r → d (p v) < d v)
    (root : ¬lost r) (kept : ∀ v, ¬lost v → q v=p v)
    (above : ∀ v, lost v → d (base (owner v)) < d v) :
    rooted q r :=
begin
  refine ⟨(kept r root).trans old.1,SRAP.glue q r d _⟩,
  intros v hv, by_cases e : lost v,
  { exact ⟨_,back_to_base h v e,above v e⟩ },
  exact ⟨p v,SRAP.walk.snoc SRAP.walk.nil (kept v e),old_rank v hv⟩
end

lemma preserved {pos : V → ℕ} {n : ℕ} (path : moves pos r p q n) (v : V) (l h : ℕ) :
    SRAP.enters l h (pos (q v)) (pos v) → SRAP.enters l h (pos (p v)) (pos v) :=
begin
  induction path with f f g a x n s seq ih,
  { exact id },
  intro e, have hit := ih e,
  by_cases eq : v=a,
  { subst v, rw function.update_same at hit,
    have b := s.2.1, unfold nearer interior at b,
    exact SRAP.shorten (show SRAP.between (pos (f a)) (pos x) (pos a),
      by { unfold SRAP.between, omega }) hit },
  { rw function.update_noteq eq at hit, exact hit }
end

end Tree

/-- U indexes the Euler tour arc occurrences. Each group supplies a
    traversal order with intersections. Its merged circuit and tail
    shortenings are constructed below. -/
structure merged (V B U : Type) [fintype U] (pos : V → ℕ) (p : V → V) (r : V) :=
(old : Tree.rooted p r)
(inj : function.injective pos)
(depth : V → ℕ)
(old_rank : ∀ v, v ≠ r → depth (p v) < depth v)
(lost : V → Prop)
(keep : ¬lost r)
(base : B → V)
(block : U → B)
(rep : V → U)
(label : U → ℕ)
(rep_pos : ∀ v, lost v → label (rep v) = pos v)
(above : ∀ v, lost v → depth (base (block (rep v))) < depth v)
(before : U → U)
(groups : ∀ b, Tours.ordered_group before label {x | block x=b})
(span : ∀ b, Tours.spanned label {x | block x=b} (pos (base b)))

namespace merged
variables {V B U : Type} [fintype U] {p : V → V} {r : V} {pos : V → ℕ}
  (M : merged V B U pos p r)

def after := classical.some (Tours.batch M.block M.groups)
lemma legal : Tours.legal M.label M.before M.after :=
  (classical.some_spec (Tours.batch M.block M.groups)).1
lemma cycles : ∀ b, Tours.circuit M.after {x | M.block x=b} :=
  (classical.some_spec (Tours.batch M.block M.groups)).2

def marked (a : U) : Prop := ∃ v, M.lost v ∧ M.rep v=a
def region (b : B) : set U := {u | M.block u=b}
def owner (v : V) := M.block (M.rep v)

/-- Compression data from every merged cycle, retaining the component
    index in all source relations. -/
structure compression :=
(d : B → U → ℕ)
(tail : B → U → ℕ)
(prev : B → U → U → Prop)
(ends : ∀ b x, x ∈ M.region b → M.marked x →
  Tours.target (M.region b) M.label (pos (M.base b)) M.marked (d b) x (tail b x))
(uniq : ∀ b x y z, M.marked x → M.marked y → prev b x z → prev b y z → x=y)
(back : ∀ b x, x ∈ M.region b → M.marked x → ∀ l h,
  SRAP.enters l h (tail b x) (M.label x) →
  ∃ z, z ∈ M.region b ∧ prev b x z ∧
    SRAP.enters l h (M.label (M.after z)) (M.label z))

lemma compressors : nonempty M.compression :=
begin
  have ex := λ b, Tours.open_and_compress (M.cycles b) (M.span b) M.marked,
  let d := λ b, classical.some (ex b),
  let t := λ b, classical.some (classical.some_spec (ex b)),
  let h := λ b, classical.some_spec (classical.some_spec (ex b)),
  exact ⟨⟨d,t,λ b,classical.some (h b),λ b,(classical.some_spec (h b)).1,
    λ b,(classical.some_spec (h b)).2.1,λ b,(classical.some_spec (h b)).2.2⟩⟩
end

def local_depth (C : M.compression) (v : V) := C.d (M.owner v) (M.rep v)

def parent_ok (C : M.compression) (v u : V) : Prop :=
  (¬M.lost v → u=p v) ∧ (M.lost v →
    pos u = C.tail (M.owner v) (M.rep v) ∧
    (u=M.base (M.owner v) ∨ (M.lost u ∧ M.owner u=M.owner v ∧
      M.local_depth C u < M.local_depth C v)))

lemma parent_exists (C : M.compression) (v : V) : ∃ u, M.parent_ok C v u :=
begin
  by_cases hv : M.lost v,
  { have t := C.ends (M.owner v) (M.rep v) rfl ⟨v,hv,rfl⟩,
    rcases t with done|⟨y,by',⟨u,hu,e⟩,py,dec⟩,
    { exact ⟨M.base (M.owner v),λ h,(h hv).elim, λ _,⟨done.symm,or.inl rfl⟩⟩ },
    { subst y,
      have own : M.owner u = M.owner v := by',
      have dd : M.local_depth C u < M.local_depth C v :=
        by { unfold local_depth, rw own, exact dec },
      exact ⟨u,λ h,(h hv).elim,λ _,⟨(M.rep_pos u hu).symm.trans py,or.inr ⟨hu,own,dd⟩⟩⟩ } },
  exact ⟨p v,λ _,rfl,λ h,(hv h).elim⟩
end
end merged

end RingAug
