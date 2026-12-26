import Cuts
import Stopping

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

variables {A Q H S X L : Type} [fintype A] [fintype Q]
variables {I : instance_data L X} {link : Q → L} {inside : X → option A → Prop}

/-- Slots are nonroot terminal labels. 'none' stands for the root. -/
structure tree_state (I : instance_data L X) (link : Q → L) (inside : X → option A → Prop) :=
(parent : option A → option A)
(root : parent none = none)
(reach : ∀ v, SRAP.walk (SRAP.follow parent) v none)
(W : Q → finset A)
(cap : capped W)
(cert : ∀ x a, inside x (some a) → ¬inside x (parent (some a)) →
  ∃ q, a ∈ W q ∧ I.hit (link q) x)

lemma tree_output (T : tree_state I link inside)
    (proper : ∀ x, ¬inside x none ∧ ∃ v, inside x v) :
    covers_all I (output link T.W) :=
begin
  apply recover, intro x,
  obtain ⟨hr,v,hv⟩ := proper x,
  obtain ⟨a,b,hp,ha,hb⟩ := SRAP.first_entry (λ u, ¬inside x u)
    (T.reach v) (λ h, h hv) hr,
  cases a with a,
  { exact false.elim (ha hr) },
  have eqn : T.parent (some a) = b := hp,
  obtain ⟨q,hq,h⟩ := T.cert x a (classical.by_contradiction ha) (eqn.symm ▸ hb),
  exact ⟨q,ne_of_gt (card_pos.mpr ⟨a,hq⟩),h⟩
end

/-- The exact hypotheses used from Sections 2--4. S indexes admissible
    states, e.g. the states whose terminal arborescence is special.
    The comparison and partition hypotheses do not mention an output
    ratio, convergence, reduced costs, or a best move. -/
structure implementation (I : instance_data L X) (link : Q → L) (inside : X → option A → Prop)
    (H S : Type) (ε opt : ℝ) :=
(proper : ∀ x, ¬inside x none ∧ ∃ v, inside x v)
(tree : S → tree_state I link inside)
(start : S)
(private_copies : ∀ q, ((tree start).W q).card ≤ 1)
(initial_price : paid (fee I link) (tree start).W ≤ 2*opt)
(d : H → ℝ)
(d_nonneg : ∀ h, 0 ≤ d h)
(thin : finset (finset H))
(empty_ok : ∅ ∈ thin)
(del : S → finset H → finset A)
(O : finset H)
(restricted : ∑ h in O, d h ≤ (1+ε/10)*opt)
(partition : ∀ s, partition_data thin (del s) (weight (fee I link) (tree s).W) O (ε/10))
(normalize : ∀ s Z, Z ∈ thin →
  phi (fee I link) (tree s).W ≠ 0 →
  ε/10 * phi (fee I link) (tree s).W <
    (fintype.card A : ℝ) * gain (weight (fee I link) (tree s).W) (del s) d Z →
  ∃ t, inherited (tree s).W (tree t).W (del s Z) ∧
  fresh (fee I link) (tree s).W (tree t).W ≤ ∑ h in Z, d h)

namespace implementation
variables {ε opt : ℝ} (M : implementation I link inside H S ε opt)

def score (s : S) := gain (weight (fee I link) (M.tree s).W) (M.del s) M.d
def pot (s : S) := phi (fee I link) (M.tree s).W
def cost (s : S) := paid (fee I link) (M.tree s).W
def out (s : S) := output link (M.tree s).W

lemma maximum (s : S) : ∃ Z ∈ M.thin, ∀ Y ∈ M.thin, M.score s Y ≤ M.score s Z :=
exists_max_image M.thin (M.score s) ⟨∅,M.empty_ok⟩

def pick (s : S) := classical.some (M.maximum s)

lemma chosen (s : S) : M.pick s ∈ M.thin ∧ ∀ Y ∈ M.thin, M.score s Y ≤ M.score s (M.pick s) :=
begin
  obtain ⟨a,b⟩ := classical.some_spec (M.maximum s), exact ⟨a,b⟩
end

def accept (s : S) : Prop := M.pot s ≠ 0 ∧
  ε/10 * M.pot s < (fintype.card A : ℝ) * M.score s (M.pick s)

def go (s : S) := if h : M.accept s then
  classical.some (M.normalize s (M.pick s) (M.chosen s).1 h.1 h.2) else s
def states (n : ℕ) : S := nat.rec_on n M.start (λ _ (s : S), M.go s)
def G (s : S) := M.score s (M.pick s)
def P (n : ℕ) := M.pot (M.states n)
def g (n : ℕ) := M.G (M.states n)

lemma fees_nonneg : ∀ q, 0 ≤ fee I link q := λ q, I.nonneg (link q)

lemma aggregate (s : S) :
  (1-ε/10)*M.cost s - 3/2*(∑ h in M.O, M.d h) ≤ (fintype.card A : ℝ) * M.G s :=
begin
  have hn := weight_nonneg (fee I link) (M.tree s).W (fees_nonneg),
  have g0 : 0 ≤ M.G s,
  { refine le_trans _ ((M.chosen s).2 ∅ M.empty_ok),
    unfold score gain, rw [sum_empty,mul_zero,sub_zero], exact sum_nonneg (λ a _, hn a) },
  have bound := compare_best (M.partition s) hn M.d M.d_nonneg (M.G s) g0 (M.chosen s).2,
  rw [account _ _ (M.tree s).cap] at bound, exact bound
end

lemma gain_decrease (s : S) (ha : M.accept s) : M.pot (M.go s) + M.G s ≤ M.pot s :=
begin
  have step : inherited (M.tree s).W (M.tree (M.go s)).W (M.del s (M.pick s)) ∧
      fresh (fee I link) (M.tree s).W (M.tree (M.go s)).W ≤ ∑ i in M.pick s, M.d i,
  { unfold go, rw dif_pos ha, exact classical.some_spec (M.normalize s (M.pick s)
      (M.chosen s).1 ha.1 ha.2) },
  exact exchange_bound (fee I link) (M.tree s).W (M.tree (M.go s)).W
    fees_nonneg (M.tree s).cap (M.del s (M.pick s)) _ step.1 step.2
end

lemma initial_bound : M.P 0 ≤ 2*opt :=
begin
  change phi (fee I link) (M.tree M.start).W ≤ 2*opt,
  refine le_trans _ M.initial_price, apply sum_le_sum, intros q hq,
  have small := M.private_copies q,
  have eq : ∀ k : ℕ, k ≤ 1 → harm k = live k :=
    by { intros k hk, interval_cases k; norm_num [harm,live] },
  rw eq _ small
end

lemma feasible (s : S) : covers_all I (M.out s) := tree_output (M.tree s) M.proper

lemma trace (n_pos : 0 < (fintype.card A : ℝ)) (he : 0 < ε)
    (minimum : ∀ T, covers_all I T → opt ≤ price I T) :
    trace_bounds M.P M.g opt (fintype.card A) ε :=
begin
  refine ⟨n_pos,he,_,M.initial_bound,_⟩,
  { intro i,
    exact (minimum _ (M.feasible (M.states i))).trans
      ((output_bound I link _).trans (potential_bounds _ _ fees_nonneg).1) },
  { intros i h g, exact M.gain_decrease (M.states i) ⟨h,g⟩ }
end

/-- Algorithm 1. Only a prefix ending at the first halt is used, and
    no assumption is made about a bound on that prefix. -/
theorem algorithm_one (n_pos : 0 < (fintype.card A : ℝ)) (he : 0 < ε) (he' : ε ≤ 1)
    (ho : 0 ≤ opt) (minimum : ∀ T, covers_all I T → opt ≤ price I T) :
    ∃ j : ℕ, halts M.P M.g (fintype.card A) ε j ∧
      (∀ i < j, ¬halts M.P M.g (fintype.card A) ε i) ∧
      (j : ℝ) ≤ 10 * (fintype.card A : ℝ) / ε ∧
      covers_all I (M.out (M.states j)) ∧
      price I (M.out (M.states j)) ≤ (3/2 + 7/10*ε)*opt ∧
      price I (M.out (M.states j)) ≤ (3/2 + ε)*opt :=
begin
  obtain ⟨j,hj,prev,limit⟩ := first_halt (M.trace n_pos he minimum) ho,
  refine ⟨j,hj,prev,limit,M.feasible _,_⟩,
  let s := M.states j,
  have b := potential_bounds (fee I link) (M.tree s).W fees_nonneg,
  have a : price I (M.out s) ≤ (3/2+7/10*ε)*opt,
  { refine le_trans (output_bound I link (M.tree s).W) _,
    cases hj with zero stop,
    { change phi (fee I link) (M.tree s).W = 0 at zero,
      refine b.1.trans _, rw zero, exact mul_nonneg (by linarith) ho },
    { exact stopped_ratio he he' ho b.2 M.restricted (M.aggregate s) stop } },
  exact ⟨a,a.trans (mul_le_mul_of_nonneg_right (by linarith) ho)⟩
end

end implementation

end RingAug
