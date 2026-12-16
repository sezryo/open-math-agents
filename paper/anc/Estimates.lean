import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Selected inequalities in "When do groups of order 2^m form a majority?"
This checks the cubic optimization and the polynomial estimates in the
infinite range after majorizing the logarithms.  The variables p,w,z stand
for d/b,x/b,y/b.  The index condition is w+z ≥ 1/18.

This file only uses arithmetic and order, independently of the group counts
and the finite computations.
-/

noncomputable section

namespace DyadicGroups

def fixed (p w : ℝ) : ℝ := w * (p - 3 * w / 4)

def moved (p w : ℝ) : ℝ := (p^2 + (p-w)^2) / 4

def loss (p w z : ℝ) : ℝ := (1-p-z) * fixed p w + z * moved p w

def first (p : ℝ) : ℝ := p^2 / 36

def second (p : ℝ) : ℝ := p * (11/12 - p) / 18

def low (p : ℝ) : ℝ := p*(1-p)^2/2

def high (p : ℝ) : ℝ := (1-p)*p^2/2 + (1-p)^3/8

private lemma at_right (p w z : ℝ)
    (hq : p ≤ 1) (hz : z ≤ 1-p)
    (hle : moved p w ≤ fixed p w) :
    (1-p)*p^2/4 ≤ loss p w z := by
  have h1 := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hle)
  have h2 := mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg (p-w))
  unfold loss
  unfold moved at *
  linarith only [h1, h2]

private lemma at_left (p w z : ℝ) (hz : 0 ≤ z)
    (hle : fixed p w ≤ moved p w) :
    (1-p)*fixed p w ≤ loss p w z := by
  unfold loss
  linarith only [mul_nonneg hz (sub_nonneg.mpr hle)]

private lemma at_slant (p w z : ℝ) (hw : w ≤ 1/18)
    (ht : 1/18 ≤ w+z) (hle : fixed p w ≤ moved p w) :
    first p + w*(p*(11/12 - 3*p/2) + w*(9*p/4 - 3/4)) ≤ loss p w z := by
  have h1 := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hle)
  have h2 := mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hw)
  unfold loss first
  unfold moved fixed at *
  linarith only [h1, h2]

lemma loss_low (p w z : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1/3) (hw0 : 0 ≤ w) (hwp : w ≤ p)
    (hz : 0 ≤ z) (hz' : z ≤ 1-p) (ht : 1/18 ≤ w+z) :
    first p ≤ loss p w z := by
  rcases le_total (moved p w) (fixed p w) with hr | hl
  · refine le_trans ?_ (at_right p w z (by linarith) hz' hr)
    unfold first
    linarith only [mul_nonneg (show 0 ≤ 8-9*p by linarith) (sq_nonneg p)]
  rcases le_total (1/18 : ℝ) w with hw | hw
  · refine le_trans ?_ (at_left p w z hz hl)
    have h1 := mul_nonneg (show 0 ≤ 1-p by linarith)
        (mul_nonneg hw0 (sub_nonneg.mpr hwp))
    have h2 := mul_nonneg (show 0 ≤ 1-p by linarith)
        (mul_nonneg hp (sub_nonneg.mpr hw))
    have h3 := mul_nonneg hp (show 0 ≤ 1-3*p by linarith)
    unfold first fixed
    linarith only [h1, h2, h3]
  refine le_trans ?_ (at_slant p w z hw ht hl)
  have h1 := mul_nonneg (sub_nonneg.mpr hwp) (show 0 ≤ 3-9*p by linarith)
  have h2 : 0 ≤ p*(11/12-3*p/2)+w*(9*p/4-3/4) := by
    linarith only [h1, hp, sq_nonneg p]
  exact le_add_of_nonneg_right (mul_nonneg hw0 h2)

lemma loss_high (p w z : ℝ)
    (hp : 1/3 ≤ p) (hq : p ≤ 1) (hw0 : 0 ≤ w) (hwp : w ≤ p)
    (hz : 0 ≤ z) (hz' : z ≤ 1-p) (ht : 1/18 ≤ w+z) :
    min (first p) (second p) ≤ loss p w z := by
  have hp0 : 0 ≤ p := by linarith
  rcases le_total (moved p w) (fixed p w) with hr | hl
  · refine le_trans (min_le_right _ _) (le_trans ?_ (at_right p w z hq hz' hr))
    have h1 := mul_nonneg (sub_nonneg.mpr hq)
        (mul_nonneg hp0 (show 0 ≤ 9*p-2 by linarith))
    unfold second
    linarith only [h1, hp0]
  rcases le_total (1/18 : ℝ) w with hw | hw
  · refine le_trans (min_le_right _ _) (le_trans ?_ (at_left p w z hz hl))
    have h1 := mul_nonneg (sub_nonneg.mpr hq)
        (mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ p-3*(w+1/18)/4 by linarith))
    unfold second fixed
    linarith only [h1, hp]
  refine le_trans ?_ (at_slant p w z hw ht hl)
  have h1 := mul_nonneg (sq_nonneg w) (show 0 ≤ 9*p/4-3/4 by linarith)
  have h2 := mul_nonneg (show 0 ≤ 1-18*w by linarith)
    (sub_nonneg.mpr (min_le_left (first p) (second p)))
  have h3 := mul_nonneg hw0 (sub_nonneg.mpr (min_le_right (first p) (second p)))
  generalize min (first p) (second p) = a at *
  unfold first second at *
  linarith only [h1, h2, h3]

private lemma low_first (p : ℝ) (hp : p ≤ 1/3) : low p - first p ≤ 57/800 := by
  have h1 := mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (p-1/3))
  have h2 := sq_nonneg (p-1/3+1/54)
  unfold low first
  linarith only [h1, h2, sq_nonneg (p-1/3)]

private lemma high_first (p : ℝ) (hp : 1/3 ≤ p) : high p - first p ≤ 57/800 := by
  unfold high first
  rcases le_total p (1/2 : ℝ) with h | h
  · have h1 := mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (p-1/2))
    have h2 := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h)
    linarith only [h1, h2, h]
  · have h1 := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (p-1/2))
    linarith only [h1, sq_nonneg (p-1/2-1/52)]

private lemma high_second (p : ℝ) (hp : 1/3 ≤ p) : high p - second p ≤ 57/800 := by
  unfold high second
  rcases le_total p (3/5 : ℝ) with h | h
  · have h1 := mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (p-3/5))
    linarith only [h1, h, sq_nonneg (p-3/5)]
  · have h1 := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (p-3/5))
    linarith only [h1, sq_nonneg (p-3/5-17/420)]

theorem cubic_bound (p w z : ℝ)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hw0 : 0 ≤ w) (hwp : w ≤ p)
    (hz : 0 ≤ z) (hz' : z ≤ 1-p) (ht : 1/18 ≤ w+z) :
    (if p ≤ 1/3 then low p else high p) - loss p w z ≤ 57/800 := by
  split
  next h =>
    exact le_trans (sub_le_sub_left (loss_low p w z hp h hw0 hwp hz hz' ht) _)
      (low_first p h)
  next h =>
    have h' := (not_le.mp h).le
    have hmin := loss_high p w z h' hq hw0 hwp hz hz' ht
    rcases le_total (first p) (second p) with hf | hs
    · rw [min_eq_left hf] at hmin
      exact le_trans (sub_le_sub_left hmin _) (high_first p h')
    · rw [min_eq_right hs] at hmin
      exact le_trans (sub_le_sub_left hmin _) (high_second p h')

/-- The two cubic expressions before collecting the loss terms. -/
theorem layer_bound (p w z : ℝ)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hw0 : 0 ≤ w) (hwp : w ≤ p)
    (hz : 0 ≤ z) (hz' : z ≤ 1-p) (ht : 1/18 ≤ w+z) :
    (1-p-z)*((p-w)^2/2 + w^2/4) + z*(p^2-(p-w)^2)/4 +
      (if p ≤ 1/3 then p*(1-p)*(1-2*p)/2 else (1-p)^3/8) ≤ 57/800 := by
  have h := cubic_bound p w z hp hq hw0 hwp hz hz' ht
  unfold low high loss fixed moved at h
  by_cases hcase : p ≤ 1/3
  · rw [if_pos hcase] at h ⊢
    linarith only [h]
  · rw [if_neg hcase] at h ⊢
    linarith only [h]


def expense (d e : ℝ) : ℝ :=
  if 2*d < e then d*e*(e-d)/2 + (e-d)^2/4 else e^3/8

def D (d : ℝ) : ℝ := d*(d+1)/2

def layers (b d x y : ℝ) : ℝ :=
  d+2*(b-d)+expense d (b-d) +
    (b-d-y)*(D (d-x)+x^2/4) + y*(D d-D (d-x))/2

private lemma homogeneous (b d x y : ℝ)
    (hb : 0 < b) (hd : 0 ≤ d) (hdb : d ≤ b)
    (hx : 0 ≤ x) (hxd : x ≤ d) (hy : 0 ≤ y)
    (hye : y ≤ b-d) (ht : b ≤ 18*(x+y)) :
    (b-d-y)*((d-x)^2/2+x^2/4) + y*(d^2-(d-x)^2)/4 +
      (if 3*d ≤ b then d*(b-d)*(b-2*d)/2 else (b-d)^3/8) ≤ 57*b^3/800 := by
  have h := layer_bound (d/b) (x/b) (y/b) (div_nonneg hd hb.le)
    (by rw [div_le_iff₀ hb]; linarith) (div_nonneg hx hb.le)
    ((div_le_div_iff_of_pos_right hb).mpr hxd) (div_nonneg hy hb.le)
    (by rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hb]; linarith)
    (by rw [← add_div, le_div_iff₀ hb]; linarith)
  have hcase : d/b ≤ 1/3 ↔ 3*d ≤ b := by
    rw [div_le_iff₀ hb]
    constructor <;> intro h' <;> linarith
  simp only [hcase] at h
  by_cases hpart : 3*d ≤ b
  · rw [if_pos hpart] at h ⊢
    field_simp at h
    linarith only [h]
  · rw [if_neg hpart] at h ⊢
    field_simp at h
    linarith only [h]

private lemma expense_le (b d : ℝ) (hd : 0 ≤ d) (hdb : d ≤ b) :
    expense d (b-d) ≤ (if 3*d ≤ b then d*(b-d)*(b-2*d)/2 else (b-d)^3/8) + b^2/4 := by
  unfold expense
  rcases lt_trichotomy (3*d) b with h | h | h
  · rw [if_pos (by linarith : 2*d < b-d), if_pos h.le]
    linarith only [mul_nonneg hd (sub_nonneg.mpr hdb)]
  · rw [← h, if_neg (by linarith : ¬ 2*d < 3*d-d), if_pos le_rfl]
    linarith only [sq_nonneg d]
  · rw [if_neg (by linarith : ¬ 2*d < b-d), if_neg (not_le.mpr h)]
    exact le_add_of_nonneg_right (by positivity)

/-- The full real expression for a single feasible pair (x,y), including
the linear terms of D and an upper bound on the inflation costs. -/
theorem count_bound (b d x y : ℝ)
    (hb : 0 < b) (hd : 0 ≤ d) (hdb : d ≤ b)
    (hx : 0 ≤ x) (hxd : x ≤ d) (hy : 0 ≤ y)
    (hye : y ≤ b-d) (ht : b ≤ 18*(x+y)) :
    layers b d x y ≤ 57*b^3/800 + 3*b^2/8 + 2*b := by
  have h1 := homogeneous b d x y hb hd hdb hx hxd hy hye ht
  have h2 := expense_le b d hd hdb
  have h3 := mul_nonneg hx (sub_nonneg.mpr hye)
  have h4 := mul_nonneg hy (show 0 ≤ 2*d-x by linarith)
  unfold layers D
  linarith only [h1, h2, h3, h4, hd, sq_nonneg (b-2*d)]

def Q (m : ℝ) : ℝ := 2*m^2*(m-6)/27

private lemma Q_lower (b j : ℝ) (hb : 0 ≤ b) (hj : 0 ≤ j) :
    2*b^3/27+(2*j/9-4/9)*b^2-b-3 ≤ Q (b+j) := by
  unfold Q
  have h1 := mul_nonneg hb (sq_nonneg (j-2))
  have h2 := mul_nonneg (show 0 ≤ j+2 by linarith) (sq_nonneg (j-4))
  linarith only [hb, h1, h2]

private lemma slack (b : ℝ) (hb : 1006 ≤ b) :
    (3/8 + 4/9 + 29/18 + 11/500)*b^2 + 76*b + 703 <
      (2/27-57/800)*b^3 := by
  have h1 := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hb)
  have h2 := mul_nonneg (show 0 ≤ b by linarith) (sub_nonneg.mpr hb)
  linarith only [hb, h1, h2]

/-- The large-index test in the infinite range. Here j=m-b, the quotient
cost Y is at most 700, log₂ b ≤ b, C ≤ 11 b²/500 and Ω(u) ≤ 5. -/
theorem large_index (b d x y i j : ℝ)
    (hb : 1006 ≤ b) (hd : 0 ≤ d) (hdb : d ≤ b)
    (hx : 0 ≤ x) (hxd : x ≤ d) (hy : 0 ≤ y)
    (hye : y ≤ b-d) (ht : b ≤ 18*(x+y))
    (hi : 0 ≤ i) (hi' : i ≤ 11) (hj : 0 ≤ j) (hij : 9*i-4*j ≤ 29) :
    700 + b*D i + b + 11*b^2/500 + layers b d x y +
      i*(d*b-d^2/2) + 6*d < Q (b+j) := by
  have hb0 : 0 < b := by linarith
  have h1 := count_bound b d x y hb0 hd hdb hx hxd hy hye ht
  have h2 := Q_lower b j hb0.le hj
  have h3 := slack b hb
  have h4 := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hij)
  have h5 := mul_nonneg hi (sq_nonneg (d-b))
  have h6 : b*D i ≤ 66*b := by
    have h := mul_nonneg hb0.le
      (mul_nonneg (sub_nonneg.mpr hi') (show 0 ≤ i+12 by linarith))
    unfold D
    linarith only [h]
  linarith only [h1, h2, h3, h4, h5, h6, hdb]


/-! The remaining polynomial comparisons in the infinite range.
After the elementary logarithm bound log₂(m+1) ≤ m/100, all the
following estimates involve only rational constants. -/

private lemma dominate (m : ℝ) (hm : 1024 ≤ m) :
    1024*m ≤ m^2 ∧ 1024*m^2 ≤ m^3 := by
  have h := sub_nonneg.mpr hm
  constructor
  · linarith only [mul_nonneg h (show 0 ≤ m by linarith)]
  · linarith only [mul_nonneg h (sq_nonneg m)]

theorem ratio (m : ℝ) (hm : 1024 ≤ m) :
    14*m^2/100 ≤
      (Q m - ((2/25)*(4*m/5)^3+(4*m/5)^2/8+2*m/100))/(202*m/1000)-m^2/100 := by
  obtain ⟨h1, h2⟩ := dominate m hm
  have hm0 : 0 < m := by linarith
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  unfold Q
  linarith only [hm, h1, h2]

def charge (m r : ℝ) : ℝ := m^2/50 + 1 + r + 2*(m/100+1)

theorem charge_all (m r : ℝ) (hm : 1024 ≤ m) (hr : r ≤ m+1) :
    charge m r ≤ 11*m^2/500 := by
  unfold charge
  linarith only [hm, hr, (dominate m hm).1]

theorem charge_short (m r b : ℝ) (hm : 1024 ≤ m) (hr : r ≤ 8) (hb : m-18 ≤ b) :
    charge m r ≤ 21*m^2/1000 ∧ charge m r ≤ 11*b^2/500 := by
  have hsq := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b+(m-18) by linarith)
  unfold charge
  constructor <;> linarith only [hm, hr, hsq, (dominate m hm).1]

private lemma broad_cubic (h r : ℝ) (h1 : h ≤ 8*r) (h2 : r ≤ h) :
    (h-r)^3/12 + r^3/20 ≤ (7/125)*h^3 := by
  have ha := sub_nonneg.mpr h2
  have hb := sub_nonneg.mpr h1
  linarith only [pow_nonneg ha 3, mul_nonneg (sq_nonneg (h-r)) hb,
    mul_nonneg ha (sq_nonneg (8*r-h)), pow_nonneg hb 3]

theorem broad (m r : ℝ) (hm : 1024 ≤ m) (h1 : m+1 ≤ 8*r) (h2 : r ≤ m+1) :
    (m+1-r)^3/12 + r^3/20 + 45*(m+1)^2/100 + 2*(m+1) +
      (m+1)*m/100 + (m+1)^2/11*(m/100) + charge m r < Q m := by
  obtain ⟨ha, hb⟩ := dominate m hm
  have hc := broad_cubic (m+1) r h1 h2
  have hd := charge_all m r hm h2
  unfold Q
  linarith only [ha, hb, hc, hd, hm]

def quotient (r l : ℝ) : ℝ :=
  2*r^3/5 + (165/100+615*l/1000)*r^2 + (5+631*l/1000)*r

theorem medium (m r : ℝ) (hm : 1024 ≤ m) (h1 : 9 ≤ r) (h2 : 8*r ≤ m+1) :
    quotient r (m/100) + (m+1)*(m+3) + charge m r < 14*(r-1)*m^2/100 := by
  obtain ⟨ha, hb⟩ := dominate m hm
  have hr : 0 ≤ r := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hbound : quotient r (m/100) ≤ 9*r*m^2/1000 := by
    have h3 : 0 ≤ 126*m/1000 - r := by linarith
    have h4 := mul_nonneg h3 (show 0 ≤ 126*m/1000+r by linarith)
    have h5 := mul_nonneg h3 hm0
    have h6 : 2*r^2/5 + (165/100+615*(m/100)/1000)*r + (5+631*(m/100)/1000) ≤
        9*m^2/1000 := by
      linarith only [ha, hm, h3, h4, h5]
    unfold quotient
    linarith only [mul_le_mul_of_nonneg_left h6 hr]
  have hc := charge_all m r hm (by linarith)
  have hd := mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg m)
  linarith only [hm, ha, hbound, hc, hd]

theorem small_index (m r : ℝ) (hm : 1024 ≤ m) (hr : 2 ≤ r) (hr' : r ≤ 8) :
    700+8*r*m/5+(r-1)*(m^2/9+m/100)+charge m r < 14*(r-1)*m^2/100 := by
  have ha := (dominate m hm).1
  have hc := (charge_short m r m hm hr' (by linarith)).1
  have h1 := mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ 14*m^2/100-m^2/9-m/100-8*m/5 by linarith only [ha, hm])
  linarith only [ha, hc, h1, hm]

#print axioms ratio
#print axioms charge_all
#print axioms charge_short
#print axioms broad
#print axioms medium
#print axioms small_index
#print axioms large_index
#print axioms count_bound
#print axioms cubic_bound
#print axioms layer_bound

end DyadicGroups
