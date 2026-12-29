import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-!
# EFX and Pareto optimality for personalized bi-valued goods

Main theorem: PB.personal_bivalued_goods. The data are a finite nonempty
agent type I, a finite good type G, and a real matrix with positive rows
each taking at most two values. Bundles are fibers of a total assignment.
There are no restrictions on how the high-value sets overlap.

Proof of existence only. The finite maximum in config_exists is used
for a contradiction, not as a polynomial-time search algorithm.
-/

-- Auxiliary prices and the transfer of individual comparisons.
noncomputable section
open Finset
open scoped Classical
namespace PB
variable {I G : Type} [Fintype I] [Fintype G]

def dot (i j : I) : ℕ := if i = j then 1 else 0
def count (X : G → Option I) (i : I) : ℕ :=
  ∑ g, if X g = some i then 1 else 0

def upper (p : I → ℝ) (H : I → G → Prop) (X : G → Option I) : Prop :=
  (∀ g i, X g = some i → H i g ∧ ∀ j, H j g → p j ≤ p i) ∧
  (∀ g, X g = none → ∀ i, H i g → p i ≤ 1)

structure Row (r p z : ℝ) (q e : ℕ) : Prop where
  one : 1 ≤ p
  cap : 0 < q → p ≤ r
  low : p < r → (e : ℝ) < p
  full : z ≤ q * p + e
  highRem : q * p ≤ z + p
  lowRem : 0 < e → q * p + e ≤ z + 1

structure Config (H : I → G → Prop) (r : I → ℝ) (X : G → Option I)
    (e : I → ℕ) (p : I → ℝ) (z : ℝ) : Prop where
  nonneg : 0 ≤ z
  win : upper p H X
  row : ∀ i, Row (r i) (p i) z (count X i) (e i)

def size (X : G → Option I) (e : I → ℕ) : ℕ := ∑ i, (count X i + e i)
def score (r : I → ℝ) (X : G → Option I) : ℝ := ∑ i, count X i * r i

lemma dot_sum (i : I) : ∑ j, dot i j = 1 := by simp [dot]
lemma dot_weight (i : I) (r : I → ℝ) : (∑ j, (dot i j : ℝ) * r j) = r i := by
  simp [dot]

lemma compare_aux {r p z : ℝ} {q e : ℕ} (a : Row r p z q e) (u v : ℕ) :
    (u * p + v ≤ q * p + (e : ℝ) → u * r + (v : ℝ) ≤ q * r + (e : ℝ)) ∧
    (q * r + (e : ℝ) ≤ u * r + (v : ℝ) → q * p + (e : ℝ) ≤ u * p + (v : ℝ)) := by
  by_cases hu : u ≤ q
  · have hh : (u : ℝ) * r + q * p ≤ (q : ℝ) * r + u * p := by
      by_cases h : 0 < q
      · have : (u : ℝ) ≤ q := by exact_mod_cast hu
        nlinarith [mul_nonneg (sub_nonneg.mpr this) (sub_nonneg.mpr (a.cap h))]
      · have hz : u = 0 := by omega
        simp [hz,show q = 0 by omega]
    constructor <;> intro <;> linarith
  · by_cases hr : p < r
    · have h : (q : ℝ) + 1 ≤ u := by exact_mod_cast (show q + 1 ≤ u by omega)
      have hd : (q : ℝ) * p + e < u * p + (v : ℝ) := by
        nlinarith [a.one, a.low hr, mul_le_mul_of_nonneg_right h (show 0 ≤ p by linarith [a.one])]
      exact ⟨fun l => (not_le.mpr hd l).elim, fun _ => hd.le⟩
    · have h : (q : ℝ) ≤ u := by exact_mod_cast le_of_not_ge hu
      have hh := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (le_of_not_gt hr))
      constructor <;> intro <;> nlinarith
end PB
end

-- Reassign real goods along a path of agents with equal prices.
noncomputable section
open Finset
open scoped Classical
namespace PB
variable {I G : Type} [Fintype I] [Fintype G]
variable {H : I → G → Prop} {r p : I → ℝ} {X Y : G → Option I} {e : I → ℕ} {z : ℝ}

def Arc (H : I → G → Prop) (X : G → Option I) (i j : I) :=
  ∃ g, X g = some i ∧ H j g
abbrev reaches (H : I → G → Prop) (X : G → Option I) :=
  Relation.ReflTransGen (Arc H X)

omit [Fintype I] [Fintype G] in
lemma downhill (w : upper p H X) {a b : I} (s : reaches H X a b) : p b ≤ p a := by
  induction s with
  | refl => exact le_rfl
  | tail h t ih =>
    obtain ⟨g, hg, hj⟩ := t
    exact ((w.1 g _ hg).2 _ hj).trans ih

def unitAt (a : Option I) (i : I) : ℕ := if a = some i then 1 else 0
omit [Fintype I] in
lemma put {g : G} {b : I} (w : upper p H X) (hb : H b g)
    (best : ∀ i, H i g → p i ≤ p b) :
    ∃ Y, upper p H Y ∧ (∀ f, f ≠ g → Y f = X f) ∧
      ∀ i, count Y i + unitAt (X g) i = count X i + dot b i := by
  let Y := Function.update X g (some b)
  refine ⟨Y, ⟨?_, ?_⟩, fun f h => Function.update_of_ne h _ _, ?_⟩
  · intro f i hf
    by_cases h : f = g
    · subst f
      simp [Y] at hf
      subst i
      exact ⟨hb,best⟩
    · exact w.1 f i (by simpa [Y,h] using hf)
  · intro f hf
    by_cases h : f = g
    · simp [Y,h] at hf
    · exact w.2 f (by simpa [Y,h] using hf)
  · intro i
    unfold count
    rw [← add_sum_erase _ _ (mem_univ g), ← add_sum_erase _ (fun f => if X f = some i then 1 else 0) (mem_univ g)]
    have he : (∑ f ∈ univ.erase g, if Y f = some i then 1 else 0) =
        ∑ f ∈ univ.erase g, if X f = some i then 1 else 0 := by
      exact sum_congr rfl fun f hf => by simp [Y, (mem_erase.mp hf).1]
    rw [he]
    simp only [Y, Function.update_self, Option.some.injEq, unitAt, dot]
    omega

def Moved (H : I → G → Prop) (p : I → ℝ) (X Y : G → Option I) (a b : I) :=
  upper p H Y ∧ (∀ i, count Y i + dot a i = count X i + dot b i) ∧
    ∀ g, X g = none → Y g = none

omit [Fintype I] in
lemma transfer (w : upper p H X) {a b : I} (s : reaches H X a b) (h : p a = p b) :
    ∃ Y, Moved H p X Y a b := by
  suffices ∃ (Y : G → Option I) (F : I → Prop), Moved H p X Y a b ∧
      (∀ g i, X g = some i → Y g ≠ X g → F i) ∧
      ∀ i, F i → ∃ Z, Moved H p X Z i b ∧ ∀ g j, X g = some j → Z g ≠ X g → F j by
    obtain ⟨Y, _, hy, _⟩ := this
    exact ⟨Y,hy⟩
  induction s using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨X, fun _ => False, ⟨w, fun _ => rfl, fun _ ht => ht⟩,
      (fun _ _ _ hn => (hn rfl).elim), fun _ hf => hf.elim⟩
  | @head a d hd s ih =>
    obtain ⟨g,hg,hgd⟩ := hd
    have pe := (w.1 g a hg).2 d hgd
    have pd := downhill w s
    obtain ⟨Y, F, hy, changed, touched⟩ := ih (by linarith)
    by_cases fa : F a
    · obtain ⟨Z,hz,hh⟩ := touched a fa
      exact ⟨Z,F,hz,hh,touched⟩
    have yg : Y g = some a := (show Y g = X g from Classical.byContradiction fun hn => fa (changed g a hg hn)).trans hg
    obtain ⟨Z,wz,eq,sz⟩ := put hy.1 hgd (fun i hi => ((w.1 g a hg).2 i hi).trans (by linarith))
    have hz : Moved H p X Z a b := by
      refine ⟨wz, ?_, ?_⟩
      · intro i
        have t := sz i
        rw [yg, show unitAt (some a) i = dot a i by simp [unitAt,dot]] at t
        have := hy.2.1 i
        omega
      · intro f hf
        rw [eq f (by rintro rfl; simp [hf] at hg)]
        exact hy.2.2 f hf
    have hh : ∀ f i, X f = some i → Z f ≠ X f → i = a ∨ F i := by
      intro f i hf hn
      by_cases hg' : f = g
      · subst f
        exact .inl (Option.some.inj (hf.symm.trans hg))
      · rw [eq f hg'] at hn
        exact .inr (changed f i hf hn)
    refine ⟨Z, fun i => i = a ∨ F i, hz, hh, ?_⟩
    rintro i (rfl | fi)
    · exact ⟨Z,hz,hh⟩
    · obtain ⟨W,hw,ww⟩ := touched i fi
      exact ⟨W,hw, fun f j hf hn => .inr (ww f j hf hn)⟩
end PB
end

-- The effective upper bound at i is the minimum over its ancestors.
noncomputable section
open Finset
open scoped Classical
namespace PB
variable {I G : Type} [Fintype I] [Fintype G]
variable {H : I → G → Prop} {r p : I → ℝ} {X Y : G → Option I} {e : I → ℕ} {z : ℝ}

def reserved (H : I → G → Prop) (X : G → Option I) (i : I) :=
  ∃ g, X g = none ∧ H i g
def bound (H : I → G → Prop) (r : I → ℝ) (X : G → Option I) (i : I) :=
  if reserved H X i then (1 : ℝ) else r i

def floorCap (H : I → G → Prop) (X : G → Option I) (f : I → ℝ) (i : I) : ℝ :=
  (univ.filter fun j => reaches H X j i).inf'
    ⟨i, mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩⟩ f

omit [Fintype G] in
lemma attain (H : I → G → Prop) (X : G → Option I) (f : I → ℝ) (i : I) :
    ∃ j, reaches H X j i ∧ floorCap H X f i = f j := by
  unfold floorCap
  obtain ⟨j,hj,h⟩ := exists_mem_eq_inf' (s := univ.filter fun j => reaches H X j i) ⟨i, mem_filter.mpr ⟨mem_univ _, .refl⟩⟩ f
  exact ⟨j,(mem_filter.mp hj).2,h⟩
omit [Fintype G] in
lemma cap_le {i j : I} (s : reaches H X j i) (f : I → ℝ) :
    floorCap H X f i ≤ f j :=
  inf'_le f (show j ∈ univ.filter (fun a => reaches H X a i) from mem_filter.mpr ⟨mem_univ _,s⟩)

def R (H : I → G → Prop) (r : I → ℝ) (X : G → Option I) :=
  floorCap H X (bound H r X)

def localCap (H : I → G → Prop) (r : I → ℝ) (X : G → Option I) (z : ℝ) (j : I) :=
  if 1 < count X j then min (bound H r X j) (z / (count X j - (1:ℝ)))
  else bound H r X j

def price (H : I → G → Prop) (r : I → ℝ) (X : G → Option I) (z : ℝ) :=
  floorCap H X (localCap H r X z)

omit [Fintype I] in
lemma local_le (H : I → G → Prop) (r : I → ℝ) (X : G → Option I) (z : ℝ) (i : I) :
    localCap H r X z i ≤ bound H r X i := by
  unfold localCap
  split
  · exact min_le_left _ _
  · exact le_rfl

lemma price_le (H : I → G → Prop) (r : I → ℝ) (X : G → Option I) (z : ℝ) (i : I) :
    price H r X z i ≤ R H r X i := by
  obtain ⟨j,s,h⟩ := attain H X (bound H r X) i
  exact (cap_le s _).trans ((local_le H r X z j).trans h.ge)

omit [Fintype G] in
lemma cap_self (hr : ∀ i, 1 < r i) (H : I → G → Prop) (X : G → Option I) (i : I) :
    R H r X i ≤ r i := by
  apply (cap_le (show reaches H X i i from .refl) _).trans
  unfold bound
  split
  · exact (hr i).le
  · exact le_rfl

structure Good (H : I → G → Prop) (r : I → ℝ) (X : G → Option I)
    (e : I → ℕ) (p : I → ℝ) (z : ℝ) : Prop extends Config H r X e p z where
  bounded : ∀ i, p i ≤ r i

lemma liftPrice (c : Good H r X e p z) {v : ℝ} (hz : z ≤ v) (i : I) :
    p i ≤ price H r X v i := by
  obtain ⟨j,s,h⟩ := attain H X (localCap H r X v) i
  unfold price
  rw [h]
  apply (downhill c.win s).trans
  have ha : p j ≤ bound H r X j := by
    unfold bound
    split
    · next ht =>
        obtain ⟨g,hg,hj⟩ := ht
        exact c.win.2 g hg j hj
    · exact c.bounded j
  unfold localCap
  split
  · next hj =>
      have : (1:ℝ) < count X j := by exact_mod_cast hj
      exact le_min ha ((le_div_iff₀ (by linarith : 0 < (count X j : ℝ) - 1)).mpr
        (by linarith [(c.row j).highRem]))
  · exact ha

lemma liftUpper (c : Good H r X e p z) (v : ℝ) : upper (price H r X v) H X := by
  constructor
  · intro g i hi
    refine ⟨(c.win.1 g i hi).1, ?_⟩
    intro j hj
    obtain ⟨a,s,ha⟩ := attain H X (localCap H r X v) i
    exact (cap_le (s.tail (show Arc H X i j from ⟨g,hi,hj⟩)) _).trans ha.ge
  · intro g hg i hi
    apply (price_le H r X v i).trans
    apply (cap_le (show reaches H X i i from .refl) _).trans
    simp [bound, show reserved H X i from ⟨g,hg,hi⟩]

lemma lift_rem (c : Good H r X e p z) {v : ℝ} (hv : z ≤ v) (i : I) :
    count X i * price H r X v i ≤ v + price H r X v i := by
  have hh : price H r X v i ≤ localCap H r X v i :=
    cap_le (show reaches H X i i from .refl) _
  unfold localCap at hh
  split at hh
  · next hi =>
      have : (1:ℝ) < count X i := by exact_mod_cast hi
      linarith [(le_div_iff₀ (by linarith : 0 < (count X i : ℝ) - 1)).mp (le_min_iff.mp hh).2]
  · next hi =>
      have : (count X i : ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hi
      have hp := (c.row i).one.trans (liftPrice c hv i)
      nlinarith [c.nonneg]

lemma dichotomy (hr : ∀ i, 1 < r i) (c : Good H r X e p z) {v : ℝ} (hv : z ≤ v) (i : I) :
    price H r X v i = R H r X i ∨ (count X i : ℝ) * price H r X v i ≥ v := by
  by_cases he : price H r X v i = R H r X i
  · exact Or.inl he
  right
  have hlt := lt_of_le_of_ne (price_le H r X v i) he
  obtain ⟨j,s,h⟩ := attain H X (localCap H r X v) i
  change price H r X v i = _ at h
  have hbound : R H r X i ≤ bound H r X j := cap_le s _
  unfold localCap at h
  split at h
  · next hj =>
      have hj' : (1:ℝ) < count X j := by exact_mod_cast hj
      rw [min_eq_right (by by_contra! hbad; rw [min_eq_left hbad.le] at h; linarith)] at h
      have heq := (eq_div_iff (by linarith : (count X j : ℝ) - 1 ≠ 0)).mp h
      have hp := (c.row i).one.trans (liftPrice c hv i)
      by_cases hq : count X j ≤ count X i + 1
      · have : (count X j : ℝ) ≤ (count X i : ℝ) + 1 := by exact_mod_cast hq
        nlinarith
      · have hq' : (count X i : ℝ) + 2 ≤ count X j := by exact_mod_cast (show count X i + 2 ≤ count X j by omega)
        have hpi : p i < r i := lt_of_le_of_lt (liftPrice c hv i) (hlt.trans_le (cap_self hr H X i))
        have hm := mul_le_mul_of_nonneg_left (downhill c.win s) (show 0 ≤ (count X j : ℝ) - 1 by linarith)
        have hn := mul_le_mul_of_nonneg_right hq' (show 0 ≤ p i by linarith [(c.row i).one])
        linarith [(c.row i).low hpi, (c.row i).full, (c.row j).highRem]
  · linarith

end PB
end

-- A positive virtual demand can be kept at the limiting price R.
-- Lift the common level directly to min_i (q_i R_i + e_i).
noncomputable section
open Finset
open scoped Classical
namespace PB
variable {I G : Type} [Fintype I] [Fintype G]
variable {H : I → G → Prop} {r p : I → ℝ} {X Y : G → Option I} {e : I → ℕ} {z : ℝ}

lemma fewest {x y : ℝ} {a : ℕ} (h : y ≤ x + a) :
    ∃ b : ℕ, b ≤ a ∧ y ≤ x + b ∧ (0 < b → x + b < y + 1) := by
  have hex : ∃ k : ℕ, y ≤ x + k := ⟨a,h⟩
  let b := Nat.find hex
  refine ⟨b,Nat.find_min' hex h,Nat.find_spec hex, ?_⟩
  intro hb
  have hl := Nat.find_min hex (show b-1 < b by omega)
  rw [Nat.cast_sub hb,Nat.cast_one] at hl
  linarith

def Ready (H : I → G → Prop) (r : I → ℝ) (X : G → Option I)
    (e : I → ℕ) (z : ℝ) :=
  Good H r X e (price H r X z) z ∧
  ∀ i, 0 < e i → price H r X z i = R H r X i

lemma prepare (hr : ∀ i, 1 < r i) (c : Good H r X e p z) :
    ∃ d, Ready H r X d z ∧ size X d ≤ size X e := by
  have h (i : I) := fewest ((c.row i).full.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (liftPrice c le_rfl i) (Nat.cast_nonneg _)) _))
  choose d hd hfull hrem using h
  refine ⟨d, ⟨⟨⟨c.nonneg, liftUpper c z, ?_⟩, fun i =>
    (price_le H r X z i).trans (cap_self hr H X i)⟩, ?_⟩,
    sum_le_sum (fun i _ => Nat.add_le_add_left (hd i) _)⟩
  · intro i
    have hpi := liftPrice c le_rfl i
    refine ⟨(c.row i).one.trans hpi, fun _ => (price_le H r X z i).trans (cap_self hr H X i),
      ?_, hfull i, lift_rem c le_rfl i, fun he => (hrem i he).le⟩
    intro hp
    exact lt_of_le_of_lt (by exact_mod_cast hd i : (d i : ℝ) ≤ e i)
      (((c.row i).low (hpi.trans_lt hp)).trans_le hpi)
  · intro i hi
    rcases dichotomy hr c le_rfl i with hi'|hi'
    · exact hi'
    · have he : (1:ℝ) ≤ d i := by exact_mod_cast hi
      linarith [hrem i hi]

lemma advance [Nonempty I] (hr : ∀ i, 1 < r i) (h : Ready H r X e z) :
    ∃ v b, Ready H r X e v ∧ price H r X v b = R H r X b ∧
      v = count X b * price H r X v b + e b := by
  let f (i : I) := count X i * R H r X i + e i
  obtain ⟨b,_,hbmin⟩ := exists_mem_eq_inf' univ_nonempty f
  have hmin (i : I) (hi : i ∈ univ) : f b ≤ f i := hbmin.ge.trans (inf'_le f hi)
  let v := f b
  have hv : z ≤ v := (h.1.row b).full.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (price_le H r X z b) (Nat.cast_nonneg _)) _)
  have keep (i : I) (hi : 0 < e i) : price H r X v i = R H r X i :=
    le_antisymm (price_le H r X v i) ((h.2 i hi).ge.trans (liftPrice h.1 hv i))
  have hb : price H r X v b = R H r X b := by
    rcases dichotomy hr h.1 hv b with t|t
    · exact t
    by_cases hq : count X b = 0
    · by_cases he : 0 < e b
      · exact keep b he
      have hz : v = 0 := by simp [v,f,hq,show e b = 0 by omega]
      obtain ⟨a,s,ha⟩ := attain H X (localCap H r X v) b
      change price H r X v b = _ at ha
      have hp := (h.1.row b).one.trans (liftPrice h.1 hv b)
      have hh : R H r X b ≤ bound H r X a := cap_le s _
      apply le_antisymm (price_le H r X v b)
      unfold localCap at ha
      split at ha
      · rw [hz,zero_div] at ha
        rw [hz] at hp
        linarith [min_le_right (bound H r X a) (0:ℝ)]
      · linarith
    have ht : count X b * R H r X b ≤ v := le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact le_antisymm (price_le H r X v b) (le_of_mul_le_mul_left (ht.trans t)
      (by exact_mod_cast Nat.pos_of_ne_zero hq : (0:ℝ) < count X b))
  refine ⟨v,b,⟨⟨⟨h.1.nonneg.trans hv,liftUpper h.1 v,?_⟩,fun i =>
    (price_le H r X v i).trans (cap_self hr H X i)⟩,keep⟩,hb, by rw [hb]⟩
  intro i
  have hp := liftPrice h.1 hv i
  refine ⟨(h.1.row i).one.trans hp, fun _ => (price_le H r X v i).trans (cap_self hr H X i),
    fun t => ((h.1.row i).low (hp.trans_lt t)).trans_le hp, ?_, lift_rem h.1 hv i, ?_⟩
  · rcases dichotomy hr h.1 hv i with hh|hh
    · rw [hh]
      exact hmin i (mem_univ i)
    · exact le_add_of_le_of_nonneg hh (Nat.cast_nonneg _)
  · intro he
    rw [keep i he, ← h.2 i he]
    linarith [(h.1.row i).lowRem he]

end PB
end

-- A blocked agent permits either a reserve activation or a transfer.
noncomputable section
open Finset
open scoped Classical
namespace PB
variable {I G : Type} [Fintype I] [Fintype G]
variable {H : I → G → Prop} {r p : I → ℝ} {X Y : G → Option I} {e : I → ℕ} {z : ℝ}

lemma gain {a b : I} (h : ∀ i, count Y i + dot a i = count X i + dot b i)
    (hr : r a < r b) : score r X < score r Y := by
  have ht := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ =>
    congrArg (fun t : ℕ => (t : ℝ) * r i) (h i))
  simp only [Nat.cast_add,add_mul,sum_add_distrib,dot_weight] at ht
  unfold score
  linarith

omit [Fintype I] in
lemma receive {b : I} (c : Good H r X e p z)
    (hb : z = count X b * p b + e b) (hlt : p b < r b) :
    Row (r b) (p b) z (count X b + 1) 0 := by
  refine ⟨(c.row b).one,fun _ => hlt.le, fun _ => ?_, ?_, ?_, by simp⟩ <;>
    push_cast <;> linarith [(c.row b).one, (c.row b).low hlt, Nat.cast_nonneg (α:=ℝ) (e b)]

def Progress (H : I → G → Prop) (r : I → ℝ) (X : G → Option I) (e : I → ℕ) :=
  ∃ Y d p z, Good H r Y d p z ∧ score r X < score r Y ∧ size Y d ≤ size X e + 1

lemma activate {a b : I} (c : Good H r X e p z)
    (hb : z = count X b * p b + e b) (hlt : p b < r b)
    (s : reaches H X a b) (hg : reserved H X a) : Progress H r X e := by
  obtain ⟨g,hn,ha⟩ := hg
  have ht := c.win.2 g hn a ha
  have he := downhill c.win s
  have hp := (c.row b).one
  obtain ⟨Y,hy⟩ := transfer c.win s (by linarith)
  obtain ⟨Z,hz,_,hc⟩ := put hy.1 ha (fun i hi => (c.win.2 g hn i hi).trans (c.row a).one)
  have hc' (i : I) : count Z i = count X i + dot b i := by
    have := hy.2.1 i
    have h := hc i
    rw [hy.2.2 g hn] at h
    simp [unitAt] at h
    omega
  have eb : e b = 0 := by
    have hh := (c.row b).low hlt
    have : (e b : ℝ) < 1 := by linarith
    have : e b < 1 := by exact_mod_cast this
    omega
  refine ⟨Z,e,p,z,⟨⟨c.nonneg,hz,?_⟩,c.bounded⟩,?_,?_⟩
  · intro i
    rw [hc']
    by_cases h : b = i
    · subst i
      rw [eb]; simpa [dot] using receive c hb hlt
    · simp [dot,h]; exact c.row i
  · unfold score
    simp only [hc',Nat.cast_add,add_mul,sum_add_distrib,dot_weight]
    linarith
  · unfold size
    simp only [hc',sum_add_distrib,dot_sum]
    omega


lemma donate {a b : I} (c : Good H r X e p z)
    (hb : z = count X b * p b + e b) (hlt : p b < r b)
    (s : reaches H X a b) (pa : p a = p b) (ra : p a = r a)
    (stuck : p b ≤ (e b : ℝ) + 1) : Progress H r X e := by
  have hr : r a < r b := by linarith
  have hab : a ≠ b := by rintro rfl; exact lt_irrefl _ hr
  obtain ⟨Y,hy⟩ := transfer c.win s pa
  have qa : count Y a + 1 = count X a := by simpa [dot,Ne.symm hab] using hy.2.1 a
  have qb : count Y b = count X b + 1 := by simpa [dot,hab] using hy.2.1 b
  have he : (count Y a : ℝ) * p a + p a = count X a * p a := by
    rw [← qa, Nat.cast_add, Nat.cast_one, add_mul,one_mul]
  have hw : z ≤ count Y a * p a + ((e a + e b + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [(c.row a).full]
  obtain ⟨k,hk,hfull,hrem⟩ := fewest hw
  let d (i : I) := if a = i then k else if b = i then 0 else e i
  refine ⟨Y,d,p,z,⟨⟨c.nonneg,hy.1,?_⟩,c.bounded⟩,gain hy.2.1 hr,?_⟩
  · intro i
    by_cases h : a = i
    · subst i
      rw [show d a = k from if_pos rfl]
      refine ⟨(c.row a).one,fun _ => ra.le,fun h => (h.ne ra).elim,hfull,
        ?_, fun hi => (hrem hi).le⟩
      linarith [(c.row a).highRem,(c.row a).one]
    by_cases h' : b = i
    · subst i
      rw [qb,show d b = 0 by simp [d,hab]]
      exact receive c hb hlt
    rw [show count Y i = count X i by simpa [dot,h,h'] using hy.2.1 i,
        show d i = e i by simp [d,h,h']]
    exact c.row i
  · have hs : ∑ i, count Y i = ∑ i, count X i := by
      have hh := sum_congr (s₁:=univ) rfl (fun i _ => hy.2.1 i)
      simpa only [sum_add_distrib,dot_sum,Nat.add_right_cancel_iff] using hh
    have hh (i : I) : d i + dot b i * e b ≤ e i + dot a i * (e b + 1) := by
      by_cases h : a = i
      · subst i; simpa [d,dot,Ne.symm hab, Nat.add_assoc] using hk
      by_cases h' : b = i
      · subst i; simp [d,dot,h]
      simp [d,dot,h,h']
    have hv := sum_le_sum (s:=univ) (fun i _ => hh i)
    simp [sum_add_distrib,dot,ite_mul] at hv
    unfold size
    rw [sum_add_distrib,sum_add_distrib,hs]
    omega

lemma blocked {b : I} (c : Good H r X e p z)
    (hb : z = count X b * p b + e b) (hlt : p b < r b)
    (hp : p b = R H r X b) (stuck : p b ≤ (e b : ℝ) + 1) :
    Progress H r X e := by
  obtain ⟨a,s,ha⟩ := attain H X (bound H r X) b
  change R H r X b = _ at ha
  unfold bound at ha
  split at ha
  · next ht => exact activate c hb hlt s ht
  · have := downhill c.win s
    have ht := c.bounded a
    exact donate c hb hlt s (by linarith) (by linarith) stuck

end PB
end

-- Maximize the score over feasible partial assignments. A blocked step
-- would improve it, so virtual positions can be added up to size |G|.
noncomputable section
open Finset
open scoped Classical
namespace PB
variable {I G : Type} [Fintype I] [Fintype G]
variable {H : I → G → Prop} {r p : I → ℝ} {X Y : G → Option I} {e : I → ℕ} {z : ℝ}

variable [Nonempty I]

def Possible (H : I → G → Prop) (r : I → ℝ) (X : G → Option I) :=
  ∃ e p z, Good H r X e p z ∧ size X e ≤ Fintype.card G

omit [Nonempty I] in
lemma start (hr : ∀ i, 1 < r i) (H : I → G → Prop) :
    Possible H r (fun _ => none) := by
  refine ⟨fun _ => 0, fun _ => 1, 0,
    ⟨⟨le_rfl,⟨by simp,fun _ _ _ _ => le_rfl⟩,?_⟩,fun i => (hr i).le⟩, by simp [size,count]⟩
  intro i
  constructor <;> simp [count]

lemma next_one (hr : ∀ i, 1 < r i) (h : Ready H r X e z)
    (hs : size X e < Fintype.card G)
    (opt : ∀ Y, Possible H r Y → score r Y ≤ score r X) :
    ∃ d v, Ready H r X d v ∧ size X d = size X e + 1 := by
  obtain ⟨v,b,hv,hp,hb⟩ := advance hr h
  have ok : price H r X v b < r b → (e b : ℝ) + 1 < price H r X v b := by
    intro ht
    by_contra! hno
    obtain ⟨Y,d,p',z',hy,hh,hy'⟩ := blocked hv.1 hb ht hp hno
    exact (not_le.mpr hh) (opt Y ⟨d,p',z',hy,hy'.trans hs⟩)
  let d (i : I) := e i + dot b i
  refine ⟨d,v,⟨⟨⟨hv.1.nonneg,hv.1.win,?_⟩,hv.1.bounded⟩,?_⟩,?_⟩
  · intro i
    by_cases hbi : b = i
    · subst i
      rw [show d b = e b + 1 by simp [d,dot]]
      refine ⟨(hv.1.row b).one, (hv.1.row b).cap, ?_, ?_, (hv.1.row b).highRem, ?_⟩
      · simpa only [Nat.cast_add,Nat.cast_one] using ok
      · push_cast; linarith
      · intro; push_cast; linarith
    · rw [show d i = e i by simp [d,dot,hbi]]
      exact hv.1.row i
  · intro i hi
    by_cases hbi : b = i
    · subst i; exact hp
    · exact hv.2 i (by simpa [d,dot,hbi] using hi)
  · simp only [size,d,sum_add_distrib,dot_sum,Nat.add_assoc]

theorem config_exists (hr : ∀ i, 1 < r i) (H : I → G → Prop) :
    ∃ X e p z, Good H r X e p z ∧ size X e = Fintype.card G := by
  let S := univ.filter (Possible H r)
  have hn : S.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,start hr H⟩⟩
  obtain ⟨X,hx,hbest⟩ := exists_mem_eq_sup' hn (score r)
  have opt (Y) (hy : Possible H r Y) : score r Y ≤ score r X :=
    (le_sup' (score r) (show Y ∈ S from mem_filter.mpr ⟨mem_univ _,hy⟩)).trans hbest.le
  obtain ⟨e,p,z,c,hs⟩ := (mem_filter.mp hx).2
  obtain ⟨d,hd,le⟩ := prepare hr c
  have fill (k : ℕ) (hk : size X d ≤ k) (hm : k ≤ Fintype.card G) :
      ∃ f v, Ready H r X f v ∧ size X f = k := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨d,z,hd,rfl⟩
    | succ k _ ih =>
      obtain ⟨f,v,hf,hk⟩ := ih (by omega)
      obtain ⟨f',v',hf',hk'⟩ := next_one hr hf (by omega) opt
      exact ⟨f',v',hf',by omega⟩
  obtain ⟨f,v,hf,hk⟩ := fill _ (le.trans hs) le_rfl
  exact ⟨X,f,_,v,hf.1,hk⟩

end PB
end

-- Count and distribute all unassigned goods, including universally low goods.
noncomputable section
open Finset
open scoped Classical
namespace PB
variable {I G : Type} [Fintype I] [Fintype G]
variable {H : I → G → Prop} {r p : I → ℝ} {X Y : G → Option I} {e : I → ℕ} {z : ℝ}

def bundle (A : G → I) (i : I) := univ.filter (fun g => A g = i)

def val (H : I → G → Prop) (r : I → ℝ) (i : I) (g : G) : ℝ :=
  if H i g then r i else 1

def util (H : I → G → Prop) (r : I → ℝ) (i : I) (S : Finset G) :=
  ∑ g ∈ S, val H r i g

lemma sum_bundles (A : G → I) (f : I → G → ℝ) :
    ∑ i, ∑ g ∈ bundle A i, f i g = ∑ g, f (A g) g := by
  simp only [bundle,sum_filter]
  rw [sum_comm]
  simp

lemma reserve_card (h : size X e = Fintype.card G) :
    ∑ i, e i = (univ.filter fun g => X g = none).card := by
  unfold size count at h
  rw [sum_add_distrib,sum_comm] at h
  have ha : (∑ g, ∑ i : I, if X g = some i then 1 else 0 : ℕ) +
      (univ.filter fun g => X g = none).card = Fintype.card G := by
    rw [card_filter,← sum_add_distrib]
    calc
      _ = ∑ _g : G, (1 : ℕ) := by
        apply sum_congr rfl
        intro g _
        cases hg : X g <;> simp
      _ = _ := by simp
  omega

omit [Fintype G] in
lemma allot [Nonempty I] (s : Finset G) (d : I → ℕ) (h : ∑ i, d i = s.card) :
    ∃ B : G → I, ∀ i, ∑ g ∈ s, (if B g = i then 1 else 0 : ℕ) = d i := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    refine ⟨fun _ => Classical.arbitrary I, fun i => ?_⟩
    have := single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [card_empty] at h
    rw [sum_empty]
    omega
  | @insert g s hg ih =>
    rw [card_insert_of_not_mem hg] at h
    obtain ⟨b,hb⟩ : ∃ b, 0 < d b := by
      by_contra! hh
      have hz : ∑ i, d i = 0 := sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hh i)
      omega
    let d' i := d i - dot b i
    have he (i : I) : d' i + dot b i = d i := by
      by_cases hi : b = i
      · subst i; simp [d',dot]; omega
      · simp [d',dot,hi]
    have hs := sum_congr (s₁:=univ) rfl (fun i _ => he i)
    rw [sum_add_distrib,dot_sum] at hs
    obtain ⟨B,hB⟩ := ih d' (Nat.add_right_cancel (hs.trans h))
    refine ⟨Function.update B g b, ?_⟩
    intro i
    rw [sum_insert hg,Function.update_self]
    have heq : ∑ f ∈ s, (if Function.update B g b f = i then 1 else 0 : ℕ) = d' i := by
      rw [← hB i]
      apply sum_congr rfl
      intro f hf
      rw [Function.update_of_ne (by rintro rfl; contradiction : f ≠ g)]
    rw [heq,add_comm]
    exact he i

end PB
end

-- Completion preserves the owner's high and low counts and auxiliary optimality.
noncomputable section
open Finset
open scoped Classical
namespace PB
variable {I G : Type} [Fintype I] [Fintype G]
variable {H : I → G → Prop} {r p : I → ℝ} {X Y : G → Option I} {e : I → ℕ} {z : ℝ}

def big (H : I → G → Prop) (i : I) (S : Finset G) : ℕ :=
  ∑ g ∈ S, if H i g then 1 else 0
def small (H : I → G → Prop) (i : I) (S : Finset G) : ℕ :=
  ∑ g ∈ S, if H i g then 0 else 1

omit [Fintype I] [Fintype G] in
lemma util_eq (H : I → G → Prop) (p : I → ℝ) (i : I) (S : Finset G) :
    util H p i S = big H i S * p i + small H i S := by
  unfold util big small
  rw [Nat.cast_sum,Nat.cast_sum,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun g _ => by by_cases h : H i g <;> simp [val,h]

structure Cert (H : I → G → Prop) (r p : I → ℝ) (z : ℝ) (A : G → I) : Prop where
  best : ∀ g i, val H p i g ≤ val H p (A g) g
  row : ∀ i, Row (r i) (p i) z (big H i (bundle A i)) (small H i (bundle A i))

theorem complete [Nonempty I] (hr : ∀ i, 1 < r i) (c : Good H r X e p z)
    (hs : size X e = Fintype.card G) : ∃ A, Cert H r p z A := by
  obtain ⟨B,hB⟩ := allot _ _ (reserve_card hs)
  let A (g : G) := (X g).getD (B g)
  have low (g : G) (hg : X g = none) : ¬ H (B g) g := by
    intro ht
    have hp := c.win.2 g hg _ ht
    have hl := (c.row (B g)).low (hp.trans_lt (hr _))
    have he : 0 < e (B g) := by
      rw [← hB]
      exact sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨g,mem_filter.mpr ⟨mem_univ _,hg⟩,by simp⟩
    have : (1:ℝ) ≤ e (B g) := by exact_mod_cast he
    linarith
  refine ⟨A,?_,?_⟩
  · intro g i
    cases hx : X g with
    | none =>
      have ha : A g = B g := by simp [A,hx]
      rw [ha]
      by_cases hi : H i g
      · simpa [val,hi,low g hx] using c.win.2 g hx i hi
      · simp [val,hi,low g hx]
    | some j =>
      have ha : A g = j := by simp [A,hx]
      rw [ha]
      obtain ⟨hj,hm⟩ := c.win.1 g j hx
      by_cases hi : H i g
      · simpa [val,hi,hj] using hm i hi
      · simpa [val,hi,hj] using (c.row j).one
  · intro i
    have hb : big H i (bundle A i) = count X i := by
      unfold big bundle count
      rw [sum_filter]
      apply sum_congr rfl
      intro g _
      cases hx : X g with
      | none =>
        by_cases hi : B g = i
        · subst i; simp [A,hx,low g hx]
        · simp [A,hx,hi]
      | some j =>
        by_cases hi : j = i
        · subst j; simp [A,hx,(c.win.1 g i hx).1]
        · simp [A,hx,hi]
    have hl : small H i (bundle A i) = e i := by
      unfold small bundle
      rw [← hB,sum_filter,sum_filter]
      apply sum_congr rfl
      intro g _
      cases hx : X g with
      | none =>
        by_cases hi : B g = i
        · subst i; simp [A,hx,low g hx]
        · simp [A,hx,hi]
      | some j =>
        by_cases hi : j = i
        · subst j; simp [A,hx,(c.win.1 g i hx).1]
        · simp [A,hx,hi]
    rw [hb,hl]
    exact c.row i

end PB
end

-- EFX and ordinary Pareto optimality for total assignments of indivisible goods.
noncomputable section
open Finset
open scoped Classical
namespace PB
variable {I G : Type} [Fintype I] [Fintype G]
variable {H : I → G → Prop} {r p : I → ℝ} {X Y : G → Option I} {e : I → ℕ} {z : ℝ}

def utility (u : I → G → ℝ) (i : I) (S : Finset G) := ∑ g ∈ S, u i g
def EFX (u : I → G → ℝ) (A : G → I) : Prop :=
  ∀ i j, i ≠ j → ∀ g ∈ bundle A j,
    utility u i ((bundle A j).erase g) ≤ utility u i (bundle A i)
def PO (u : I → G → ℝ) (A : G → I) : Prop :=
  ¬ ∃ B : G → I, (∀ i, utility u i (bundle A i) ≤ utility u i (bundle B i)) ∧
    ∃ i, utility u i (bundle A i) < utility u i (bundle B i)

variable {A : G → I}

omit [Fintype I] in
lemma residual (c : Cert H r p z A) (j : I) (g : G) (hg : g ∈ bundle A j) :
    util H p j ((bundle A j).erase g) ≤ z := by
  have he : util H p j ((bundle A j).erase g) + val H p j g =
      util H p j (bundle A j) := sum_erase_add _ _ hg
  rw [util_eq H p j (bundle A j)] at he
  have h := c.row j
  by_cases hs : 0 < small H j (bundle A j)
  · have hv : 1 ≤ val H p j g := by unfold val; split; exact h.one; exact le_rfl
    linarith [h.lowRem hs]
  have hi : H j g := by
    by_contra ht
    apply hs
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨g,hg,by simp [ht]⟩
  rw [show val H p j g = p j by simp [val,hi],
      show small H j (bundle A j) = 0 by omega, Nat.cast_zero] at he
  linarith [h.highRem]

omit [Fintype I] in
theorem fair (c : Cert H r p z A) : EFX (val H r) A := by
  intro i j _ g hg
  let S := (bundle A j).erase g
  have hm : util H p i S ≤ util H p j S := by
    apply sum_le_sum
    intro f hf
    have hh := c.best f i
    rw [(mem_filter.mp (mem_of_mem_erase hf)).2] at hh
    exact hh
  have hh := hm.trans (residual c j g hg)
  change util H r i S ≤ util H r i (bundle A i)
  rw [util_eq,util_eq]
  rw [util_eq] at hh
  exact (compare_aux (c.row i) _ _).1 (hh.trans (c.row i).full)

theorem efficient (c : Cert H r p z A) : PO (val H r) A := by
  rintro ⟨B,h,⟨j,hj⟩⟩
  have ha (i : I) : util H p i (bundle A i) ≤ util H p i (bundle B i) := by
    have hi : util H r i (bundle A i) ≤ util H r i (bundle B i) := h i
    rw [util_eq,util_eq] at hi ⊢
    exact (compare_aux (c.row i) _ _).2 hi
  have hb : util H p j (bundle A j) < util H p j (bundle B j) := by
    apply lt_of_not_ge
    intro hno
    apply (not_le.mpr hj)
    change util H r j (bundle B j) ≤ util H r j (bundle A j)
    rw [util_eq,util_eq] at hno ⊢
    exact (compare_aux (c.row j) _ _).1 hno
  have hs := sum_lt_sum (s:=univ) (fun i _ => ha i) ⟨j,mem_univ _,hb⟩
  unfold util at hs
  rw [sum_bundles A (val H p), sum_bundles B (val H p)] at hs
  exact (not_le.mpr hs) (sum_le_sum fun g _ => c.best g (B g))

theorem normalized [Nonempty I] (hr : ∀ i, 1 < r i) (H : I → G → Prop) :
    ∃ A, EFX (val H r) A ∧ PO (val H r) A := by
  obtain ⟨X,e,p,z,c,hs⟩ := config_exists hr H
  obtain ⟨A,ha⟩ := complete hr c hs
  exact ⟨A,fair ha,efficient ha⟩

end PB
end

-- Undo row-by-row normalization by a positive factor.
noncomputable section
open Finset
open scoped Classical
namespace PB
variable {I G : Type} [Fintype I] [Fintype G]

/-- Each row has its own two positive values. Either may be absent.
    The assignment A maps every good to exactly one agent. -/
theorem personal_bivalued_goods [Nonempty I] (u : I → G → ℝ)
    (rows : ∀ i, ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ g, u i g = a ∨ u i g = b) :
    ∃ A : G → I, EFX u A ∧ PO u A := by
  choose a b ha hab huv using rows
  let H (i : I) (g : G) := u i g = b i
  let r (i : I) := b i / a i
  have hr (i : I) : 1 < r i := (one_lt_div (ha i)).mpr (hab i)
  have he (i : I) (g : G) : u i g = a i * val H r i g := by
    unfold val
    split
    · next h =>
      change u i g = b i at h
      rw [h]
      exact (mul_div_cancel₀ _ (ha i).ne').symm
    · next h =>
      rw [mul_one]
      exact (huv i g).resolve_right h
  have sum_eq (i : I) (S : Finset G) :
      utility u i S = a i * utility (val H r) i S := by
    unfold utility
    rw [mul_sum]
    exact sum_congr rfl fun g _ => he i g
  obtain ⟨A,hf,hp⟩ := normalized hr H
  refine ⟨A,?_,?_⟩
  · intro i j h g hg
    rw [sum_eq,sum_eq]
    exact mul_le_mul_of_nonneg_left (hf i j h g hg) (ha i).le
  · rintro ⟨B,h,⟨j,hj⟩⟩
    apply hp
    refine ⟨B,?_,j,?_⟩
    · intro i
      have hi := h i
      rw [sum_eq,sum_eq] at hi
      exact le_of_mul_le_mul_left hi (ha i)
    · rw [sum_eq,sum_eq] at hj
      exact lt_of_not_ge (fun hno => (not_le.mpr hj) (mul_le_mul_of_nonneg_left hno (ha j).le))

#print axioms personal_bivalued_goods
#check personal_bivalued_goods
end PB
end
