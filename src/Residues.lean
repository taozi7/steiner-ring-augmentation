import Decomposition

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

variables {A Hyper : Type} [fintype A] {thin : finset (finset Hyper)}
    {del : finset Hyper → finset A} {O : finset Hyper} {η : ℝ}

/-- The weight-free portion of the dependency-path argument of Hathcock
    and Zlatin. Each residue has a partition, regardless of the weights
    that a later iteration will put on the arcs. -/
structure residues (thin : finset (finset Hyper)) (del : finset Hyper → finset A)
    (O : finset Hyper) (η : ℝ) :=
(q : ℕ)
(large : 1 ≤ (q : ℝ)*η)
(bad : fin q → finset A)
(separate : ∀ i j, i ≠ j → disjoint (bad i) (bad j))
(parts : fin q → finset (finset Hyper))
(allowed : ∀ i, parts i ⊆ thin)
(sub : ∀ i, ∀ Z ∈ parts i, Z ⊆ O)
(sep : ∀ i, ∀ y ∈ parts i, ∀ z ∈ parts i, y ≠ z → disjoint y z)
(drop : ∀ i, ∀ a ∉ bad i, ∃ Z ∈ parts i, a ∈ del Z)

namespace residues
variables (R : residues thin del O η)
include R

lemma cheap (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∃ i : fin R.q, ∑ a in R.bad i, w a ≤ η * ∑ a, w a :=
begin
  have hq : 0 < R.q,
  { apply nat.pos_of_ne_zero, intro z, have h := R.large, rw [z,nat.cast_zero,zero_mul] at h,
    exact not_le_of_gt zero_lt_one h },
  have total := packing_sum w hw univ (univ : finset (fin R.q)) R.bad
    (λ i _,subset_univ _) (λ i _ j _,R.separate i j),
  have ne : (univ : finset (fin R.q)).nonempty := ⟨⟨0,hq⟩,mem_univ _⟩,
  obtain ⟨k,hk,h⟩ := exists_min_image univ (λ i,∑ a in R.bad i, w a) ne,
  have small := (sum_le_sum (λ i hi, h i hi)).trans total,
  rw [sum_const,card_univ,fintype.card_fin,nsmul_eq_mul] at small,
  have big := le_mul_of_one_le_left (sum_nonneg (λ a (_ : a ∈ (univ : finset A)),hw a)) R.large,
  refine ⟨k,le_of_mul_le_mul_left _ (nat.cast_pos.mpr hq : 0 < (R.q:ℝ))⟩,
  rw ←mul_assoc, exact small.trans big
end

def weighted (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) : partition_data thin del w O η :=
let i := classical.some (R.cheap w hw) in
⟨R.parts i,R.bad i,R.allowed i,R.sub i,R.sep i,classical.some_spec (R.cheap w hw),R.drop i⟩
end residues

/-- Give a bounded-size comparison object by a family of pieces. The
    pieces can repeat the same hyperlink. We pay for each distinct
    hyperlink once and allow expansion to be cheaper than the piece. -/
structure comparison (Hyper : Type) (d : Hyper → ℝ) (η opt : ℝ) :=
(pieces : finset ℕ)
(name : ℕ → Hyper)
(charge : ℕ → ℝ)
(replace : ∀ i ∈ pieces, d (name i) ≤ charge i)
(tree_bound : ∑ i in pieces, charge i ≤ (1+η)*opt)

namespace comparison
variables {d : Hyper → ℝ} {opt : ℝ} (C : comparison Hyper d η opt)

def family := C.pieces.image C.name

theorem restricted (hd : ∀ h, 0 ≤ d h) :
    ∑ h in C.family, d h ≤ (1+η)*opt :=
begin
  have cov : ∀ h, h ∈ C.family → ∃ i ∈ C.pieces, h ∈ ({C.name i} : finset Hyper),
  { intros h hh, obtain ⟨i,hi,rfl⟩ := mem_image.mp hh, exact ⟨i,hi,mem_singleton_self _⟩ },
  have a := cover_sum d hd C.family C.pieces (λ i,({C.name i}:finset Hyper))
    (by { intros h hh, obtain ⟨i,hi,e⟩ := cov h hh, exact ⟨i,hi,e⟩ }),
  simp only [sum_singleton] at a, exact (a.trans (sum_le_sum C.replace)).trans C.tree_bound
end
end comparison

end RingAug
