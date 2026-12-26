import Reassembly

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace merged
variables {V B U : Type} [fintype U] {p : V → V} {r : V} {pos : V → ℕ}
  (M : merged V B U pos p r)

structure result :=
(parent : V → V)
(special : Tree.special pos parent r)
(prev : V → U → Prop)
(uniq : ∀ a b z, prev a z → prev b z → a=b)
(old_hit : ∀ a, ¬M.lost a → ∀ l h, SRAP.enters l h (pos (parent a)) (pos a) →
  SRAP.enters l h (pos (p a)) (pos a))
(new_hit : ∀ a, M.lost a → ∀ l h, SRAP.enters l h (pos (parent a)) (pos a) →
  ∃ z, prev a z ∧ SRAP.enters l h (M.label (M.before z)) (M.label z))

/-- The normalization theorem from ordered groups of labelled tours. The old
    parent map is not required to be special. -/
theorem normalize [fintype V] : nonempty M.result :=
begin
  obtain ⟨C⟩ := M.compressors,
  let q := λ v, classical.some (M.parent_exists C v),
  have spec : ∀ v, M.parent_ok C v (q v) := λ v,classical.some_spec (M.parent_exists C v),
  have att : Tree.attachment q M.lost M.owner M.base (M.local_depth C) :=
    ⟨λ v hv, ((spec v).2 hv).2⟩,
  have rooted := Tree.simultaneous M.old att M.depth M.old_rank M.keep
    (λ v, (spec v).1) M.above,
  obtain ⟨f,n,path,sp,bound⟩ := Tree.finish pos M.inj rooted,
  let R := λ a z, M.lost a ∧ M.block z=M.owner a ∧ C.prev (M.owner a) (M.rep a) z,
  refine ⟨⟨f,sp,R,_,_,_⟩⟩,
  { rintro a b z ⟨ha,za,pa⟩ ⟨hb,zb,pb⟩,
    have eq : M.owner b=M.owner a := zb.symm.trans za,
    rw eq at pb, have re := C.uniq _ _ _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ pa pb,
    exact M.inj ((M.rep_pos a ha).symm.trans ((congr_arg M.label re).trans (M.rep_pos b hb))) },
  { intros a h l u e, have back := Tree.preserved path a l u e,
    rw (spec a).1 h at back, exact back },
  { intros a h l u e, have back := Tree.preserved path a l u e,
    rw [((spec a).2 h).1,←M.rep_pos a h] at back,
    obtain ⟨z,hz,pz,hit⟩ := C.back (M.owner a) (M.rep a) rfl ⟨a,h,rfl⟩ l u back,
    exact ⟨z,⟨h,hz,pz⟩,SRAP.shorten (M.legal z) hit⟩ }
end

/-- Disjoint old and new source identities supply a single predecessor
    relation for the propagation theorem. -/
variables {Q D : Type} (T : M.result) (old : V → Q → Prop) (new : U → Q → Prop)
  (bounds : D → ℕ × ℕ)

def original : SRAP.state (V ⊕ U) Q D :=
{ enters := λ a x, sum.elim
    (λ v, ¬M.lost v ∧ SRAP.enters (bounds x).1 (bounds x).2 (pos (p v)) (pos v))
    (λ z, SRAP.enters (bounds x).1 (bounds x).2 (M.label (M.before z)) (M.label z)) a,
  uses := λ a q, sum.elim (λ v, ¬M.lost v ∧ old v q) (λ z,new z q) a }

def sources (a b : V ⊕ U) : Prop :=
  sum.elim (λ v, sum.elim (λ i, ¬M.lost v ∧ v=i) (λ z,M.lost v ∧ T.prev v z) b)
    (λ _,false) a

def normalized : SRAP.state (V ⊕ U) Q D :=
{ enters := λ a x, sum.elim
    (λ v, SRAP.enters (bounds x).1 (bounds x).2 (pos (T.parent v)) (pos v))
    (λ _,false) a,
  uses := λ a q, ∃ b, M.sources T a b ∧ (M.original old new bounds).uses b q }

def propagate : SRAP.step (M.original old new bounds) (M.normalized T old new bounds) :=
{ prev := M.sources T,
  unique := begin
    rintro (v|v) (w|w) (i|i) h k; try {exact false.elim h}; try {exact false.elim k},
    { exact congr_arg sum.inl (h.2.trans k.2.symm) },
    { exact congr_arg sum.inl (T.uniq v w i h.2 k.2) }
  end,
  support := λ a q,iff.rfl,
  back := begin
    rintro (v|z) x e,
    { by_cases h : M.lost v,
      { obtain ⟨i,hi,hit⟩ := T.new_hit v h (bounds x).1 (bounds x).2 e,
        exact ⟨sum.inr i,⟨h,hi⟩,hit⟩ },
      { exact ⟨sum.inl v,⟨h,rfl⟩,⟨h,T.old_hit v h _ _ e⟩⟩ } },
    { exact false.elim e }
  end }

theorem certified_result (hit : Q → D → Prop)
    (hc : SRAP.certified (M.original old new bounds) hit)
    (cap : ∀ q, SRAP.cap2 (M.original old new bounds) q)
    (proper : ∀ x : D, ¬SRAP.inside (bounds x).1 (bounds x).2 (pos r) ∧
       ∃ v, SRAP.inside (bounds x).1 (bounds x).2 (pos v)) :
    SRAP.certified (M.normalized T old new bounds) hit ∧
    SRAP.real_cover (M.normalized T old new bounds) hit ∧
    (∀ q, SRAP.cap2 (M.normalized T old new bounds) q) :=
begin
  have step := M.propagate T old new bounds,
  have fc : SRAP.feasible (M.normalized T old new bounds),
  { intro x, let mem := λ v,SRAP.inside (bounds x).1 (bounds x).2 (pos v),
    obtain ⟨hr,v,hv⟩ := proper x,
    obtain ⟨a,b,e,ha,hb⟩ := SRAP.first_entry (λ u,¬mem u)
      (T.special.1.2 v) (λ n,n hv) hr,
    have eq : T.parent a=b := e,
    exact ⟨sum.inl a,show ¬mem (T.parent a) ∧ mem a, from
      ⟨eq.symm ▸ hb,classical.by_contradiction ha⟩⟩ },
  have h := SRAP.forward step hc,
  exact ⟨h,SRAP.actual h fc,λ q,(SRAP.caps step q).2.2 (cap q)⟩
end
end merged

end RingAug
