import PaperCore
import algebra.big_operators.order
import data.real.basic
import data.finset.lattice
import data.fintype.basic
import tactic.linarith
import tactic.ring
import tactic.norm_num
import tactic.push_neg
import tactic.field_simp
import tactic.interval_cases
import tactic.omega
import tactic.tauto

noncomputable theory
open_locale big_operators classical
open finset

namespace RingAug

def harm (k : ℕ) : ℝ := if k = 0 then 0 else if k = 1 then 1 else 3/2

lemma harm_le (k : ℕ) : harm k ≤ 3/2 :=
by { unfold harm, split_ifs; norm_num }

end RingAug
