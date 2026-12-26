import Main

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Ring
variables {A L Q H S B U : Type} [fintype A] [fintype L] [fintype Q] [fintype U]

/- The ring consists of labels 0,...,m-1. Off-ring endpoints have labels
   at least m. Additional isolated natural-number labels are immaterial.
   none is the root and has position zero. -/
def ring (m : ℕ) : set ℕ := {i | i < m}
def danger (m : ℕ) (pos : option A → ℕ) :=
  {c : ℕ × ℕ // 0 < c.1 ∧ c.1 ≤ c.2 ∧ c.2 < m ∧
                    ∃ a : A, SRAP.inside c.1 c.2 (pos (some a))}
def interval {m : ℕ} {pos : option A → ℕ} (c : danger m pos) : set ℕ :=
  {i | SRAP.inside c.val.1 c.val.2 i}
def coordinates {m : ℕ} {pos : option A → ℕ}
    (x : lifts (ring m) (@interval A _ m pos)) := x.val.1.val

def feasible (m : ℕ) (pos : option A → ℕ) (ends : L → ℕ × ℕ) (T : finset L) :=
  ∀ c : danger m pos, straddles ends T (ring m) (interval c)

lemma proper {m : ℕ} {pos : option A → ℕ} (root : pos none = 0) :
    ∀ x, ¬shore pos (@coordinates A _ m pos) x none ∧
      ∃ v, shore pos (@coordinates A _ m pos) x v :=
begin
  intro x, obtain ⟨lb,_,_,a,h⟩ := x.val.1.property,
  refine ⟨_,some a,h⟩, intro e,
  exact (not_le_of_gt lb) (le_trans e.1 root.le)
end

/-- Concrete instantiation over all lifts and the component cost optimum.
    'build' is the remaining interface to the input graph construction. -/
theorem conditional_ring_search
    (m : ℕ) (pos : option A → ℕ) (ends : L → ℕ × ℕ) (cost : L → ℝ)
    (hc : ∀ l, 0 ≤ cost l) (link : Q → L) (ε : ℝ) (epos : 0 < ε) (small : ε ≤ 1)
    (n : 0 < (fintype.card A : ℝ)) (feas : ∃ T, feasible m pos ends T)
    (build : ∀ T, feasible m pos ends T →
      (∀ S, feasible m pos ends S → (∑ l in T,cost l) ≤ ∑ l in S,cost l) →
      nonempty (premises (ring_data ends (ring m) (@interval A _ m pos) cost hc)
        link pos (@coordinates A _ m pos) H S B U ε (∑ l in T,cost l))) :
    ∃ (T : finset L) (F : premises (ring_data ends (ring m) (@interval A _ m pos) cost hc)
        link pos (@coordinates A _ m pos) H S B U ε (∑ l in T,cost l)) (j : ℕ),
      feasible m pos ends T ∧
      (∀ Z, feasible m pos ends Z → (∑ l in T,cost l) ≤ ∑ l in Z,cost l) ∧
      halts F.machine.P F.machine.g (fintype.card A) ε j ∧
      (∀ i < j, ¬halts F.machine.P F.machine.g (fintype.card A) ε i) ∧
      (j:ℝ) ≤ 10*(fintype.card A:ℝ)/ε ∧
      feasible m pos ends (F.machine.out (F.machine.states j)) ∧
      (∑ l in F.machine.out (F.machine.states j), cost l) ≤
        (3/2 + 7/10*ε)*(∑ l in T,cost l) :=
begin
  let I := ring_data ends (ring m) (@interval A _ m pos) cost hc,
  have equiv : ∀ S, covers_all I S ↔ feasible m pos ends S :=
    ring_coverage ends (ring m) (@interval A _ m pos) cost hc,
  obtain ⟨V,hv⟩ := feas,
  obtain ⟨T,ht,best⟩ := optimum_exists I ⟨V,(equiv _).mpr hv⟩,
  have ft := (equiv _).mp ht,
  have comp : ∀ Z, feasible m pos ends Z → (∑ l in T,cost l) ≤ ∑ l in Z,cost l :=
    λ Z hz,best Z ((equiv Z).mpr hz),
  obtain ⟨F⟩ := build T ft comp,
  obtain ⟨j,h,prev,lim,fy,by',_⟩ := F.certified_search n epos small T rfl best,
  exact ⟨T,F,j,ft,comp,h,prev,lim,(equiv _).mp fy,by'⟩
end
end Ring

end RingAug
