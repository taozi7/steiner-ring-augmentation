import Accounting

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

variables {A H I : Type}

/-- Summing nonnegative weights over a cover. The indexed sets may overlap. -/
lemma cover_sum (w : A → ℝ) (hw : ∀ x, 0 ≤ w x)
    (s : finset A) (t : finset I) (f : I → finset A)
    (cov : ∀ x ∈ s, ∃ i ∈ t, x ∈ f i) :
    ∑ x in s, w x ≤ ∑ i in t, ∑ x in f i, w x :=
begin
  let z := λ (x : A) (i : I), if x ∈ f i then w x else (0:ℝ),
  have nz : ∀ x i, 0 ≤ z x i := by { intros x i, dsimp [z], split_ifs, exact hw x, refl },
  calc ∑ x in s, w x ≤ ∑ x in s, ∑ i in t, z x i :
    begin
      apply sum_le_sum, intros x hx, obtain ⟨i,hi,hxi⟩ := cov x hx,
      have e : w x = z x i := (if_pos hxi).symm,
      exact e.trans_le (single_le_sum (λ j _, nz x j) hi)
    end
  ... = ∑ i in t, ∑ x in s, z x i : sum_comm
  ... ≤ ∑ i in t, ∑ x in f i, w x :
    begin
      apply sum_le_sum, intros i hi, dsimp [z], rw sum_ite_mem,
      exact sum_le_sum_of_subset_of_nonneg (inter_subset_right _ _) (λ x _ _, hw x)
    end
end

lemma packing_sum (w : A → ℝ) (hw : ∀ x, 0 ≤ w x)
    (s : finset A) (t : finset I) (f : I → finset A)
    (pack : ∀ i ∈ t, f i ⊆ s)
    (sep : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → disjoint (f i) (f j)) :
    ∑ i in t, ∑ x in f i, w x ≤ ∑ x in s, w x :=
begin
  have h : (↑t : set I).pairwise_disjoint f := λ i hi j hj ne, sep i hi j hj ne,
  rw ←sum_bUnion h,
  refine sum_le_sum_of_subset_of_nonneg _ (λ x _ _, hw x),
  intros x hx, obtain ⟨i,hi,hxi⟩ := mem_bUnion.mp hx, exact pack i hi hxi
end

def gain (w : A → ℝ) (del : finset H → finset A) (d : H → ℝ) (Z : finset H) :=
  (∑ a in del Z, w a) - 3/2 * ∑ i in Z, d i

/-- Abstract form of the partition supplied by Proposition 4.3, with
    the comparison family of Proposition 4.2 kept explicit. -/
structure partition_data [fintype A] (thin : finset (finset H))
    (del : finset H → finset A) (w : A → ℝ) (O : finset H) (η : ℝ) :=
(parts : finset (finset H))
(bad : finset A)
(allowed : parts ⊆ thin)
(sub : ∀ i ∈ parts, i ⊆ O)
(sep : ∀ i ∈ parts, ∀ j ∈ parts, i ≠ j → disjoint i j)
(cheap : ∑ a in bad, w a ≤ η * ∑ a, w a)
(drop : ∀ a ∉ bad, ∃ i ∈ parts, a ∈ del i)

variables [fintype A] {thin : finset (finset H)} {del : finset H → finset A}
  {w : A → ℝ} {O : finset H} {η : ℝ}

/-- Choose one part per good arc and remove duplicate choices. -/
lemma representatives (P : partition_data thin del w O η) :
  ∃ J : finset (finset H), J ⊆ P.parts ∧ J.card ≤ fintype.card A ∧
    ∀ a ∉ P.bad, ∃ i ∈ J, a ∈ del i :=
begin
  let f : A → finset H := λ a, if h : a ∉ P.bad then classical.some (P.drop a h) else ∅,
  have spec : ∀ a, a ∉ P.bad → f a ∈ P.parts ∧ a ∈ del (f a),
  { intros a h, dsimp [f], rw dif_pos h, obtain ⟨h₁,h₂⟩ := classical.some_spec (P.drop a h), exact ⟨h₁,h₂⟩ },
  refine ⟨(univ \ P.bad).image f, _, card_image_le.trans (card_le_univ _), _⟩,
  { intros i hi, obtain ⟨a,ha,rfl⟩ := mem_image.mp hi, exact (spec a (mem_sdiff.mp ha).2).1 },
  { intros a ha, exact ⟨f a,mem_image.mpr ⟨a,mem_sdiff.mpr ⟨mem_univ a,ha⟩,rfl⟩,(spec a ha).2⟩ }
end

/-- Lemma 5.2, before bounding the comparison cost. -/
theorem representative_gain (P : partition_data thin del w O η)
    (hw : ∀ a, 0 ≤ w a) (d : H → ℝ) (hd : ∀ h, 0 ≤ d h) :
    ∃ J : finset (finset H), J ⊆ thin ∧ J.card ≤ fintype.card A ∧
    (1-η) * (∑ a, w a) - 3/2 * (∑ h in O, d h) ≤ ∑ Z in J, gain w del d Z :=
begin
  obtain ⟨J,hj,hn,covers⟩ := representatives P,
  refine ⟨J,hj.trans P.allowed,hn,_⟩,
  have cover := cover_sum w hw (univ \ P.bad) J del
    (λ a ha, covers a (mem_sdiff.mp ha).2),
  have pack := packing_sum d hd O J id (λ i hi, P.sub i (hj hi))
    (λ i hi j hj' ne, P.sep i (hj hi) j (hj hj') ne),
  change (∑ Z in J, ∑ i in Z, d i) ≤ ∑ i in O, d i at pack,
  have split : (∑ a in univ \ P.bad, w a) + ∑ a in P.bad, w a = ∑ a, w a :=
    sum_sdiff (subset_univ P.bad),
  unfold gain, rw [sum_sub_distrib, ←mul_sum],
  linarith only [cover, pack, split, P.cheap]
end

lemma compare_best (P : partition_data thin del w O η)
    (hw : ∀ a, 0 ≤ w a) (d : H → ℝ) (hd : ∀ h, 0 ≤ d h)
    (G : ℝ) (hG : 0 ≤ G) (best : ∀ Z ∈ thin, gain w del d Z ≤ G) :
    (1-η) * (∑ a, w a) - 3/2 * (∑ h in O, d h) ≤ (fintype.card A : ℝ) * G :=
begin
  obtain ⟨J,hj,hn,gs⟩ := representative_gain P hw d hd,
  refine gs.trans ((sum_le_sum (λ Z hZ, best Z (hj hZ))).trans _),
  rw [sum_const,nsmul_eq_mul],
  exact mul_le_mul_of_nonneg_right (nat.cast_le.mpr hn) hG
end

end RingAug
