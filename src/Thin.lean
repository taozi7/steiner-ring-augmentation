import Intervals
import Accounting

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Thin
variables {V K H : Type}

/-- The root-penalty identity (25) once the deletion blocks have
    been identified. U k is the set of vertices of component k. -/
lemma revenue (components : finset K) (U : K → finset V) (root : K → V)
    (w : V → ℝ) (d : ℝ)
    (sep : (↑components : set K).pairwise_disjoint U) :
    (∑ v in components.bUnion (λ k,(U k).erase (root k)), w v) - d =
    (∑ v in components.bUnion U, w v) - d -
      ∑ k in components, (if root k ∈ U k then w (root k) else 0) :=
begin
  have e : (↑components : set K).pairwise_disjoint (λ k,(U k).erase (root k)) :=
    λ i hi j hj ne, (sep hi hj ne).mono (erase_subset _ _) (erase_subset _ _),
  rw [sum_bUnion e,sum_bUnion sep],
  have eq : (∑ k in components, ∑ v in (U k).erase (root k), w v) +
       (∑ k in components, if root k ∈ U k then w (root k) else 0) =
       ∑ k in components, ∑ v in U k, w v,
  { rw ←sum_add_distrib, apply sum_congr rfl, intros k hk,
    by_cases m : root k ∈ U k,
    { rw if_pos m, exact sum_erase_add _ _ m },
    { rw [if_neg m,erase_eq_of_not_mem m,add_zero] } },
  linarith
end

def meet (Y : finset H) (inc : H → V → Prop) (J : V → Prop) :=
  Y.filter (λ e,∃ v, inc e v ∧ J v)

def border (Y : finset H) (inc : H → V → Prop) (J : V → Prop) :=
  (meet Y inc J).filter (λ e, ∃ v, inc e v ∧ ¬J v)

/-- The equality of the two sets of shared hyperlinks in (28)
    suffices to reconstruct both child restrictions exactly. -/
theorem compatible (Y Z : finset H) (inc : H → V → Prop) (I J : V → Prop)
    (sep : ∀ v, I v → ¬J v)
    (left : meet Y inc I = Y) (right : meet Z inc J = Z)
    (eq : meet (border Y inc I) inc J = meet (border Z inc J) inc I) :
    meet (Y ∪ Z) inc I = Y ∧ meet (Y ∪ Z) inc J = Z :=
begin
  have allY : ∀ e ∈ Y, ∃ v, inc e v ∧ I v :=
    λ e he,(mem_filter.mp (show e ∈ meet Y inc I,by rwa left)).2,
  have allZ : ∀ e ∈ Z, ∃ v, inc e v ∧ J v :=
    λ e he,(mem_filter.mp (show e ∈ meet Z inc J,by rwa right)).2,
  unfold border at eq, rw [left,right] at eq, split,
  { ext e, rw [meet,mem_filter,mem_union], split,
    { rintro ⟨(hy|hz),x,ex,ix⟩, exact hy,
      have a : e ∈ meet (Z.filter (λ u,∃ v,inc u v ∧ ¬J v)) inc I :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨hz,x,ex,sep x ix⟩,x,ex,ix⟩,
      rw ←eq at a, exact (mem_filter.mp (mem_filter.mp a).1).1 },
    { exact λ he,⟨or.inl he,allY e he⟩ } },
  { ext e, rw [meet,mem_filter,mem_union], split,
    { rintro ⟨(hy|hz),x,ex,jx⟩,
      { have a : e ∈ meet (Y.filter (λ u,∃ v,inc u v ∧ ¬I v)) inc J :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨hy,x,ex,λ h,sep x h jx⟩,x,ex,jx⟩,
        rw eq at a, exact (mem_filter.mp (mem_filter.mp a).1).1 },
      exact hz },
    { exact λ he,⟨or.inr he,allZ e he⟩ } }
end

/-- The parent boundary is obtained from child boundaries, even
    for links present in both children. -/
lemma boundary (Y : finset H) (inc : H → V → Prop) (I J : V → Prop) :
    border Y inc (λ v,I v ∨ J v) =
    (border Y inc I ∪ border Y inc J).filter (λ e,∃ v, inc e v ∧ ¬(I v ∨ J v)) :=
begin
  ext e, simp only [border,meet,mem_filter,mem_union], split,
  { rintro ⟨⟨h,x,ex,(ix|jx)⟩,y,ey,ny⟩,
    { exact ⟨or.inl ⟨⟨h,x,ex,ix⟩,y,ey,λ i,ny (or.inl i)⟩,y,ey,ny⟩ },
    { exact ⟨or.inr ⟨⟨h,x,ex,jx⟩,y,ey,λ j,ny (or.inr j)⟩,y,ey,ny⟩ } },
  { rintro ⟨(⟨⟨h,x,ex,ix⟩,_⟩|⟨⟨h,x,ex,jx⟩,_⟩),y,ey,ny⟩,
    { exact ⟨⟨h,x,ex,or.inl ix⟩,y,ey,ny⟩ },
    { exact ⟨⟨h,x,ex,or.inr jx⟩,y,ey,ny⟩ } }
end

/-- Equation (29) for an arbitrary number of grouped components. -/
lemma flags (members : K → V → Prop) (above : V → V → Prop) (root : K → V) (r : V)
    (anti : ∀ u v, above u v → above v u → u=v)
    (high : ∀ i, above r (root i))
    (low : ∀ i x, members i x → above (root i) x) :
    (∃ i, members i r) ↔ ∃ i, members i (root i) ∧ root i=r :=
begin
  split,
  { rintro ⟨i,h⟩, have e := anti _ _ (low i r h) (high i), exact ⟨i,e.symm ▸ h,e⟩ },
  { rintro ⟨i,h,e⟩, exact ⟨i,e ▸ h⟩ }
end

/-- The recurrence (30) in terms of finite sets of charged vertices,
    designated hyperlinks and closed components. -/
lemma merge_value (V₁ V₂ : finset V) (Y₁ Y₂ : finset H) (K₁ K₂ N : finset K)
    (w : V → ℝ) (d : H → ℝ) (π : K → ℝ)
    (hv : disjoint V₁ V₂) (hy : disjoint Y₁ Y₂) (hk : disjoint K₁ K₂)
    (hn : disjoint (K₁ ∪ K₂) N) :
    (∑ v in V₁ ∪ V₂, w v) - (∑ e in Y₁ ∪ Y₂, d e) - (∑ k in K₁ ∪ K₂ ∪ N, π k) =
    ((∑ v in V₁,w v) - (∑ e in Y₁,d e) - ∑ k in K₁,π k) +
    ((∑ v in V₂,w v) - (∑ e in Y₂,d e) - ∑ k in K₂,π k) - ∑ k in N, π k :=
by { rw [sum_union hv,sum_union hy,sum_union hn,sum_union hk], ring }
end Thin

end RingAug
