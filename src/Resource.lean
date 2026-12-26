import Accounting

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Resource

/-- Polynomial bounds on natural-valued operation counts. -/
def poly (f : ℕ → ℕ) : Prop := ∃ c k : ℕ, ∀ n : ℕ, f n ≤ c*(n+1)^k

lemma fixed (k : ℕ) : poly (λ _,k) := ⟨k,0,λ n,by simp⟩
lemma input : poly (λ n,n) := ⟨1,1,λ n,by simp⟩

namespace poly
variables {f g : ℕ → ℕ}

lemma down (hg : poly g) (le : ∀ n, f n ≤ g n) : poly f :=
begin
  obtain ⟨c,k,h⟩ := hg, exact ⟨c,k,λ n,(le n).trans (h n)⟩
end

lemma mul (hf : poly f) (hg : poly g) : poly (λ n,f n*g n) :=
begin
  obtain ⟨c,a,h⟩ := hf, obtain ⟨d,b,k⟩ := hg,
  refine ⟨c*d,a+b,λ n, (nat.mul_le_mul (h n) (k n)).trans _⟩,
  rw pow_add, exact le_of_eq (by ring)
end

lemma add (hf : poly f) (hg : poly g) : poly (λ n,f n+g n) :=
begin
  obtain ⟨c,a,h⟩ := hf, obtain ⟨d,b,k⟩ := hg,
  refine ⟨c+d,a+b,_⟩, intro n,
  have z : 1 ≤ n+1 := nat.succ_pos _,
  rw add_mul, refine (nat.add_le_add (h n) (k n)).trans _,
  exact nat.add_le_add
    (nat.mul_le_mul_left c (pow_le_pow (nat.succ_pos n) (nat.le_add_right a b)))
    (nat.mul_le_mul_left d (pow_le_pow (nat.succ_pos n) (nat.le_add_left b a)))
end

lemma pow (hf : poly f) (k : ℕ) : poly (λ n,(f n)^k) :=
begin
  induction k with k ih,
  { simp only [pow_zero], exact fixed 1 },
  { simp only [pow_succ], exact hf.mul ih }
end
end poly

/-- Gross copy creation, including copies later deleted. -/
lemma copies (q : ℕ → ℕ) (N m n M j : ℕ) (init : q 0 ≤ N*(m-1)*(n-1))
    (step : ∀ i < j, q (i+1) ≤ q i + M*(n-1)) :
    q j ≤ N*(m-1)*(n-1) + j*(M*(n-1)) :=
begin
  induction j with j ih,
  { simpa using init },
  have a := step j (nat.lt_succ_self j),
  have b := ih (λ i hi,step i (lt_trans hi (nat.lt_succ_self j))),
  rw [nat.succ_mul, ←add_assoc], exact a.trans (nat.add_le_add_right b _)
end

/-- Count support incidences directly from the two-witness bound. -/
lemma incidence {A Q : Type} [fintype A] [fintype Q] (W : Q → finset A)
    (b : capped W) (copies : finset Q) :
    ∑ q in copies, (W q).card ≤ copies.card * 2 :=
begin
  refine (sum_le_sum (λ q (_ : q ∈ copies),b q)).trans _,
  rw [sum_const, smul_eq_mul]
end

/-- Appendix A, stated count of boundary descriptions. -/
def state_bound (α bell : ℕ) (m M : ℕ) :=
  m^2*(M+1)^α*bell*(2*m^2)^α

lemma state_poly (α bell : ℕ) (m M : ℕ → ℕ) (hm : poly m) (hM : poly M) :
    poly (λ n,state_bound α bell (m n) (M n)) :=
  (((hm.pow 2).mul ((hM.add (fixed 1)).pow α)).mul (fixed bell)).mul
    (((fixed 2).mul (hm.pow 2)).pow α)

/-- Abstract cost model. The count bound and the bit costs of individual
    operations remain input obligations when applying this theorem. -/
theorem search_poly (α bell : ℕ) (m M init loops work time : ℕ → ℕ)
    (hm : poly m) (hM : poly M) (hi : poly init) (hl : poly loops) (hw : poly work)
    (count : ∀ n, time n ≤ init n + (loops n + 1) *
      ((state_bound α bell (m n) (M n) + 1)^2 * work n)) :
    poly time :=
  (hi.add ((hl.add (fixed 1)).mul ((((state_poly α bell m M hm hM).add
    (fixed 1)).pow 2).mul hw))).down count
end Resource

end RingAug
