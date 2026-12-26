import Tours

noncomputable theory
open_locale big_operators classical
open finset
namespace RingAug

namespace Tours
variables {U : Type} {X Y : set U} {p : U → U} {pos : U → ℕ}

def spans (pos : U → ℕ) (X Y : set U) : Prop :=
  ∃ i ∈ X, ∃ j ∈ X, ∃ u ∈ Y, pos i ≤ pos u ∧ pos u ≤ pos j
def same (pos : U → ℕ) (X Y : set U) : Prop :=
  ∃ i ∈ X, ∃ j ∈ Y, pos i = pos j
def extremes (pos : U → ℕ) (X : set U) (l h : U) :=
  l ∈ X ∧ h ∈ X ∧ ∀ i ∈ X, pos l ≤ pos i ∧ pos i ≤ pos h

lemma extrema [fintype U] (s : spans pos X Y) : ∃ l h, extremes pos X l h :=
begin
  obtain ⟨i,hi,_⟩ := s, let D := univ.filter (λ u, u ∈ X),
  have ok : ∀ u, u ∈ D ↔ u ∈ X := by { intro u, simp [D] },
  have ne : D.nonempty := ⟨i,(ok _).mpr hi⟩,
  obtain ⟨l,hl,lo⟩ := exists_min_image D pos ne,
  obtain ⟨h,hh,up⟩ := exists_max_image D pos ne,
  exact ⟨l,h,(ok _).mp hl,(ok _).mp hh,λ z hz,
    ⟨lo z ((ok z).mpr hz), up z ((ok z).mpr hz)⟩⟩
end

def exchangeable (pos : U → ℕ) (p : U → U) (X Y : set U) :=
  ∃ a ∈ X, ∃ b ∈ Y, SRAP.between (pos (p a)) (pos (p b)) (pos a) ∧
    SRAP.between (pos (p b)) (pos (p a)) (pos b)

lemma cross_left {l u h a b v : ℕ}
    (au : a < l) (lu : l < u) (uh : u < h)
    (bv : l ≤ b) (av : a ≤ v ∧ v ≤ u) (bo : ¬(a ≤ b ∧ b ≤ u)) :
    SRAP.between u v a ∧ SRAP.between v u b :=
  by { unfold SRAP.between, omega }

lemma cross_right {l u h a b v : ℕ}
    (ha : h < a) (lu : l < u) (uh : u < h)
    (bh : b ≤ h) (av : u ≤ v ∧ v ≤ a) (bo : ¬(u ≤ b ∧ b ≤ a)) :
    SRAP.between u v a ∧ SRAP.between v u b :=
  by { unfold SRAP.between, omega }

lemma from_left (c : circuit p X) (d : circuit p Y)
    (no : ¬ same pos X Y) (bridge : spans pos Y X)
    {x l h : U} (hx : x ∈ X) (e : extremes pos Y l h) (lt : pos x < pos l) :
    exchangeable pos p X Y :=
begin
  obtain ⟨i,hi,j,hj,z,hz,iz,zj⟩ := bridge,
  let m := λ u, pos l ≤ pos u ∧ pos u ≤ pos h,
  have mz : m z := ⟨(e.2.2 i hi).1.trans iz,zj.trans (e.2.2 j hj).2⟩,
  obtain ⟨a,ha,out,inn⟩ := first_in c hx hz m (λ h,not_le_of_gt lt h.1) mz,
  have pa := c.closed a ha,
  have low : pos l < pos (p a) := lt_of_le_of_ne inn.1 (λ eq,no ⟨_,pa,l,e.1,eq.symm⟩),
  have top : pos (p a) < pos h := lt_of_le_of_ne inn.2 (λ eq,no ⟨_,pa,h,e.2.1,eq⟩),
  refine ⟨a,ha,_⟩, cases lt_or_ge (pos a) (pos l) with left right,
  { let g := λ u, pos a ≤ pos u ∧ pos u ≤ pos (p a),
    obtain ⟨b,hb,bo,bi⟩ := first_in d e.2.1 e.1 g (λ q,not_le_of_gt top q.2)
      ⟨left.le,low.le⟩,
    exact ⟨b,hb,cross_left left low top (e.2.2 b hb).1 bi bo⟩ },
  { have rt : pos h < pos a := lt_of_not_ge (λ he,out ⟨right,he⟩),
    let g := λ u, pos (p a) ≤ pos u ∧ pos u ≤ pos a,
    obtain ⟨b,hb,bo,bi⟩ := first_in d e.1 e.2.1 g (λ q,not_le_of_gt low q.1)
      ⟨top.le,rt.le⟩,
    exact ⟨b,hb,cross_right rt low top (e.2.2 b hb).2 bi bo⟩ }
end

lemma can_switch [fintype U] (c : circuit p X) (d : circuit p Y)
    (a : spans pos X Y) (b : spans pos Y X) : exchangeable pos p X Y :=
begin
  by_cases sh : same pos X Y,
  { obtain ⟨i,hi,j,hj,eq⟩ := sh,
    obtain ⟨x,hx,ex⟩ := incoming c hi, obtain ⟨y,hy,ey⟩ := incoming d hj,
    refine ⟨x,hx,y,hy,_⟩, rw [ex,ey,eq], unfold SRAP.between, omega },
  obtain ⟨l,h,e⟩ := extrema a, obtain ⟨u,v,f⟩ := extrema b,
  rcases lt_trichotomy (pos l) (pos u) with sm|eq|gt,
  { exact from_left c d sh b e.1 f sm },
  { exact (sh ⟨l,e.1,u,f.1,eq⟩).elim },
  { have not' : ¬same pos Y X,
    { rintro ⟨i,hi,j,hj,q⟩, exact sh ⟨j,hj,i,hi,q.symm⟩ },
    obtain ⟨x,hx,y,hy,h₁,h₂⟩ := from_left d c not' a f.1 e gt,
    exact ⟨y,hy,x,hx,h₂,h₁⟩ }
end

/-- Lemma 3.4 at the arc-occurrence level. Repeated vertices are
    allowed, and every arc keeps its own identity and support. -/
theorem merge [fintype U] (c : circuit p X) (d : circuit p Y)
    (dj : ∀ i ∈ X, i ∉ Y) (a : spans pos X Y) (b : spans pos Y X) :
    ∃ f, circuit f (X ∪ Y) ∧ legal pos p f ∧ ∀ i ∉ X ∪ Y, f i = p i :=
begin
  obtain ⟨x,hx,y,hy,m,n⟩ := can_switch c d a b,
  refine ⟨change p x y,switched c d hx hy dj,valid_switch pos m n,_⟩,
  intros i hi, have s : i ≠ x := λ e,hi (or.inl (e.symm ▸ hx)),
  have t : i ≠ y := λ e,hi (or.inr (e.symm ▸ hy)), simp [change,s,t]
end
end Tours

end RingAug
