import Input
import Residues

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Initial
variables {V : Type} {r : V} {p q : V → V} {pos : V → ℕ}

/- A partial price table is sufficient. 'available' distinguishes
   finite prices from dummy values in unavailable entries. -/
structure pricing (pos : V → ℕ) :=
(price : V → V → ℝ)
(available : V → V → Prop)
(clos : ∀ u x v, Tree.interior (pos u) (pos x) (pos v) → available u v →
  available x v ∧ price x v ≤ price u v)

namespace pricing
variables (K : pricing pos)
def finite (p : V → V) (r : V) := ∀ v, v ≠ r → K.available (p v) v
def sum_price [fintype V] (p : V → V) (r : V) :=
  ∑ v in univ.erase r, K.price (p v) v

lemma monotone [fintype V] (n : ℕ) (h : Tree.moves pos r p q n)
    (ok : K.finite p r) : K.finite q r ∧ K.sum_price q r ≤ K.sum_price p r :=
begin
  induction h with f f g a x n s seq ih,
  { exact ⟨ok,le_rfl⟩ },
  have move := K.clos (f a) x a s.2.1 (ok a s.1),
  have avail : K.finite (function.update f a x) r,
  { intros v ne, by_cases eq : v=a,
    { subst v, rw function.update_same, exact move.1 },
    { rw function.update_noteq eq, exact ok v ne } },
  refine ⟨(ih avail).1,(ih avail).2.trans _⟩,
  refine sum_le_sum (λ v hv,_), by_cases eq : v=a,
  { subst v, rw function.update_same, exact move.2 },
  { rw function.update_noteq eq }
end

/-- A comparison arborescence suffices. It need not be special. -/
lemma comparison_bound [fintype V] (inj : function.injective pos)
    (old : Tree.rooted p r) (ok : K.finite p r)
    (best : ∀ f, Tree.special pos f r → K.finite f r → K.sum_price q r ≤ K.sum_price f r) :
    K.sum_price q r ≤ K.sum_price p r :=
begin
  obtain ⟨f,n,m,h,_⟩ := Tree.finish pos inj old,
  obtain ⟨hf,cost⟩ := K.monotone n m ok,
  exact (best f h hf).trans cost
end
end pricing
end Initial

variables {A Q L X H S B U : Type} [fintype A] [fintype Q] [fintype U]
  {I : instance_data L X} {link : Q → L} {pos : option A → ℕ} {bounds : X → ℕ × ℕ}
  {ε opt : ℝ}

/-- Explicit premises for instantiation. The state index S can record
    the fresh-copy pool and trace history. Only accepted choices need a
    new batch of copies. A batch uses U as its occurrence type. -/
structure premises (I : instance_data L X) (link : Q → L)
    (pos : option A → ℕ) (bounds : X → ℕ × ℕ)
    (H S B U : Type) [fintype U] (ε opt : ℝ) :=
(proper : ∀ x, ¬shore pos bounds x none ∧ ∃ v, shore pos bounds x v)
(inj : function.injective pos)
(view : S → valid I link pos bounds)
(start : S)
(private_copies : ∀ q, ((view start).val.W q).card ≤ 1)
(K : Initial.pricing pos)
(agrees : paid (fee I link) (view start).val.W = K.sum_price (view start).val.parent none)
(best : ∀ f, Tree.special pos f none → K.finite f none →
  K.sum_price (view start).val.parent none ≤ K.sum_price f none)
(competitor : ∃ p, Tree.rooted p none ∧ K.finite p none ∧ K.sum_price p none ≤ 2*opt)
(d : H → ℝ)
(hd : ∀ h, 0 ≤ d h)
(thin : finset (finset H))
(empty_ok : ∅ ∈ thin)
(inc : H → ℕ → Prop)
(pieces : comparison H d (ε/10) opt)
(classes : ∀ s, residues thin (deletions inc (view s)) pieces.family (ε/10))
(batch : ∀ s Z, Z ∈ thin →
  phi (fee I link) (view s).val.W ≠ 0 →
  ε/10 * phi (fee I link) (view s).val.W <
    (fintype.card A : ℝ) * gain (weight (fee I link) (view s).val.W) (deletions inc (view s)) d Z →
  ∃ J : tour_input B U (view s) (restriction inc Z) (∑ i in Z, d i),
     ∀ R : J.make.M.result, ∃ s', view s' = J.make.after R)

namespace premises
variables (F : premises I link pos bounds H S B U ε opt)

lemma init : paid (fee I link) (F.view F.start).val.W ≤ 2*opt :=
begin
  obtain ⟨p,hp,ok,b⟩ := F.competitor,
  rw F.agrees, exact (F.K.comparison_bound F.inj hp ok F.best).trans b
end

def machine : implementation I link (shore pos bounds) H S ε opt :=
{ proper := F.proper,
  tree := λ s, (F.view s).val,
  start := F.start,
  private_copies := F.private_copies,
  initial_price := F.init,
  d := F.d,
  d_nonneg := F.hd,
  thin := F.thin,
  empty_ok := F.empty_ok,
  del := λ s, deletions F.inc (F.view s),
  O := F.pieces.family,
  restricted := F.pieces.restricted F.hd,
  partition := λ s,(F.classes s).weighted _
     (weight_nonneg _ _ implementation.fees_nonneg),
  normalize := begin
    intros s Z hZ ne high,
    obtain ⟨raw,closed⟩ := F.batch s Z hZ ne high,
    let J := raw.make,
    obtain ⟨R⟩ := J.M.normalize,
    obtain ⟨t,eq⟩ := closed R,
    refine ⟨t,_,_⟩,
    { rw eq, intros q h, refine ⟨id,_⟩, change J.newW R q ⊆ _,
      rw J.oldonly R q h, simp },
    { rw eq, exact J.bill R }
  end }

include F
/-- Relative form of Theorem 1.1. Read 'premises' for the unproved
    construction obligations. The conclusion concerns the selected
    physical links and the actual first stop of the defined recurrence. -/
theorem certified_search (n : 0 < (fintype.card A : ℝ)) (e : 0 < ε) (e' : ε ≤ 1)
    (T : finset L) (ho : opt = price I T)
    (best : ∀ Y, covers_all I Y → opt ≤ price I Y) :
  ∃ j : ℕ, halts F.machine.P F.machine.g (fintype.card A) ε j ∧
    (∀ i < j, ¬halts F.machine.P F.machine.g (fintype.card A) ε i) ∧
    (j:ℝ) ≤ 10*(fintype.card A:ℝ)/ε ∧
    covers_all I (F.machine.out (F.machine.states j)) ∧
    price I (F.machine.out (F.machine.states j)) ≤ (3/2+7/10*ε)*opt ∧
    price I (F.machine.out (F.machine.states j)) ≤ (3/2+ε)*opt :=
begin
  have nn : 0 ≤ opt := by { rw ho, exact sum_nonneg (λ i _, I.nonneg i) },
  exact F.machine.algorithm_one n e e' nn best
end
end premises

/-- Corollary 1.2 at the level of an approximation-preserving reduction. -/
theorem transport {Y L' : Type} (I : instance_data L X) (J : instance_data L' Y)
    (α : ℝ) (p : 0 ≤ α)
    (forward : ∀ S, covers_all I S → ∃ T, covers_all J T ∧ price J T ≤ price I S)
    (back : ∀ T, covers_all J T → ∃ S, covers_all I S ∧ price I S ≤ price J T)
    (T : finset L') (hT : covers_all J T)
    (b : ∀ U, covers_all J U → price J T ≤ α*price J U) :
    ∃ S, covers_all I S ∧ ∀ R, covers_all I R → price I S ≤ α*price I R :=
begin
  obtain ⟨S,hs,bs⟩ := back T hT, refine ⟨S,hs,_⟩, intros R hr,
  obtain ⟨U,hu,bu⟩ := forward R hr,
  exact bs.trans ((b U hu).trans (mul_le_mul_of_nonneg_left bu p))
end

end RingAug
