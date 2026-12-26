import Accounting

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

/-- Clearing the positive denominator in (21), including its sharpened
    coefficient 7/10. The hypotheses are precisely the two scalar bounds
    obtained after summing the partition and applying the stopping test. -/
theorem stopped_ratio {ε C P G D opt n : ℝ}
    (he : 0 < ε) (h1 : ε ≤ 1) (ho : 0 ≤ opt)
    (cap : P ≤ 3/2 * C) (comp : D ≤ (1+ε/10)*opt)
    (lb : (1-ε/10)*C - 3/2*D ≤ n*G)
    (stop : n*G ≤ ε/10*P) :
    C ≤ (3/2+7/10*ε)*opt :=
begin
  have d : 0 < 1-ε/4 := by linarith,
  have c : (1-ε/4)*C ≤ 3/2*(1+ε/10)*opt :=
    by linarith only [lb,stop,comp,mul_le_mul_of_nonneg_left cap (le_of_lt he)],
  have a : 3/2*(1+ε/10) ≤ (1-ε/4)*(3/2+7/10*ε) :=
    by nlinarith [mul_nonneg (le_of_lt he) (sub_nonneg.mpr h1)],
  apply le_of_mul_le_mul_left _ d, rw ←mul_assoc,
  exact c.trans (mul_le_mul_of_nonneg_right a ho)
end

/-- The inexact oracle in Section 5.4 with theta = xi = beta * epsilon / 20. -/
theorem inexact_stop {ε β P n G g : ℝ}
    (b : 0 < β) (lb : β*(n*G) - β*ε/20*P ≤ n*g) (stop : n*g ≤ β*ε/20*P) :
    n*G ≤ ε/10*P :=
begin
  apply le_of_mul_le_mul_left _ b, linarith only [lb,stop]
end

/-- An arbitrary length run, with no assumption that it terminates. -/
structure trace_bounds (P g : ℕ → ℝ) (opt n ε : ℝ) :=
(npos : 0 < n)
(epos : 0 < ε)
(lower : ∀ i, opt ≤ P i)
(start : P 0 ≤ 2*opt)
(decrease : ∀ i, P i ≠ 0 → ε/10 * P i < n * g i → P (i+1) + g i ≤ P i)

def halts (P g : ℕ → ℝ) (n ε : ℝ) (i : ℕ) :=
  P i = 0 ∨ n * g i ≤ ε/10 * P i

variables {P g : ℕ → ℝ} {opt n ε : ℝ}

/-- Summed decrement of an accepted prefix. -/
lemma prefix_bound (h : trace_bounds P g opt n ε) (j : ℕ)
    (ok : ∀ i < j, ¬halts P g n ε i) :
    n * P j + (j : ℝ) * (ε/10*opt) ≤ n * P 0 :=
begin
  induction j with j ih,
  { simp },
  have a := ok j (nat.lt_succ_self j),
  have nz : P j ≠ 0 := λ z, a (or.inl z),
  have large : ε/10 * P j < n*g j := lt_of_not_ge (λ z, a (or.inr z)),
  have step := mul_le_mul_of_nonneg_left (h.decrease j nz large) h.npos.le,
  have minloss := mul_le_mul_of_nonneg_left (h.lower j) h.epos.le,
  have prev := ih (λ i hi, ok i (lt_trans hi (nat.lt_succ_self j))),
  rw nat.cast_succ,
  linarith only [prev,step,minloss,large]
end

lemma prefix_length (h : trace_bounds P g opt n ε) (ho : 0 ≤ opt) (j : ℕ)
    (ok : ∀ i < j, ¬halts P g n ε i) :
    (j : ℝ) ≤ 10*n/ε :=
begin
  apply (le_div_iff h.epos).mpr,
  rcases eq_or_lt_of_le ho with z|pos,
  { have h0 : P 0 = 0 := by linarith [h.lower 0,h.start],
    have zj : j = 0 := nat.eq_zero_of_le_zero (le_of_not_gt (λ hj, ok 0 hj (or.inl h0))),
    rw [zj,nat.cast_zero,zero_mul], linarith [h.npos] },
  { apply le_of_mul_le_mul_right _ pos,
    linarith only [prefix_bound h j ok,
      mul_le_mul_of_nonneg_left h.start h.npos.le,
      mul_le_mul_of_nonneg_left (h.lower j) h.npos.le] }
end

theorem first_halt (h : trace_bounds P g opt n ε) (ho : 0 ≤ opt) :
    ∃ j : ℕ, halts P g n ε j ∧ (∀ i < j, ¬halts P g n ε i) ∧
      (j : ℝ) ≤ 10*n/ε :=
begin
  have hx : ∃ j, halts P g n ε j,
  { by_contra hn, obtain ⟨k,hk⟩ := exists_nat_gt (10*n/ε),
    exact not_le_of_gt hk (prefix_length h ho k (λ i _, λ hi, hn ⟨i,hi⟩)) },
  let j := nat.find hx,
  have prev : ∀ i < j, ¬halts P g n ε i := λ i hi, nat.find_min hx hi,
  exact ⟨j,nat.find_spec hx,prev,prefix_length h ho j prev⟩
end

end RingAug
