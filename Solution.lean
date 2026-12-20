module

public import Mathlib

/-!
# Short prime paths on integral three-square spheres

Ranbaixin maintains the project. OpenAI Codex developed the argument
and its Lean formalization. The sphere is defined by a positive squared
radius. A primitive seed suffices to reach every integral point, including
imprimitive targets.
-/

@[expose] public section

namespace TernaryTransfer

abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

def row (M : Mat) (i : Fin 3) (x y z : ℤ) : ℤ := M i 0*x + M i 1*y + M i 2*z

end TernaryTransfer

namespace TernaryTransfer.Denominator

open Matrix in
theorem norm_image (d : ℕ) (M : Mat) (hm : M.transpose * M = (d:ℤ)^2 • (1 : Mat))
    (x y z : ℤ) :
    (row M 0 x y z)^2+(row M 1 x y z)^2+(row M 2 x y z)^2 =
      (d:ℤ)^2*(x^2+y^2+z^2) := by
  let v : Fin 3 → ℤ := ![x,y,z]
  have h : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = (d:ℤ)^2*(v ⬝ᵥ v) := by
    calc
      _ = v ⬝ᵥ (M.transpose *ᵥ (M *ᵥ v)) := by rw [dotProduct_mulVec v M.transpose, vecMul_transpose]
      _ = _ := by rw [mulVec_mulVec, hm, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  simpa [v, row, mulVec, dotProduct, Fin.sum_univ_succ, sq, add_assoc] using h


/-- The column Gram equation already controls each row norm. -/
theorem row_norm (d : ℕ) (M : Mat) (hm : M.transpose * M = (d:ℤ)^2 • (1 : Mat))
    (i : Fin 3) : (M i 0)^2+(M i 1)^2+(M i 2)^2 = (d:ℤ)^2 := by
  let t (k : Fin 3) := (M k 0)^2+(M k 1)^2+(M k 2)^2
  have hle (j : Fin 3) : t j ≤ (d:ℤ)^2 := by
    let u (k : Fin 3) := row M k (M j 0) (M j 1) (M j 2)
    have h : (u 0)^2+(u 1)^2+(u 2)^2 = (d:ℤ)^2*t j :=
      norm_image d M hm (M j 0) (M j 1) (M j 2)
    have huu : u j = t j := by unfold u t row; ring
    have hsq : (u j)^2 ≤ (d:ℤ)^2*t j := by
      rw [← h]
      fin_cases j
      · change (u 0)^2 ≤ _
        linarith only [sq_nonneg (u 1), sq_nonneg (u 2)]
      · change (u 1)^2 ≤ _
        linarith only [sq_nonneg (u 0), sq_nonneg (u 2)]
      · change (u 2)^2 ≤ _
        linarith only [sq_nonneg (u 0), sq_nonneg (u 1)]
    rw [huu] at hsq
    by_contra! hgt
    nlinarith only [hsq, mul_pos (sub_pos.mpr hgt) (lt_of_le_of_lt (sq_nonneg (d:ℤ)) hgt)]
  have hcol (j : Fin 3) : (M 0 j)^2+(M 1 j)^2+(M 2 j)^2 = (d:ℤ)^2 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, sq, add_assoc] using
      congrArg (fun A : Mat => A j j) hm
  have ht : t 0+t 1+t 2 = 3*(d:ℤ)^2 := by unfold t; linarith only [hcol 0,hcol 1,hcol 2]
  change t i = _
  fin_cases i
  · change t 0 = _
    linarith only [ht, hle 0, hle 1, hle 2]
  · change t 1 = _
    linarith only [ht, hle 0, hle 1, hle 2]
  · change t 2 = _
    linarith only [ht, hle 0, hle 1, hle 2]

variable {R : Type} [CommRing R]

theorem root_of_row (a b c x y z : R) (ha : IsUnit a)
    (hh : a^2+b^2+c^2 = 0) (hv : a*x+b*y+c*z = 0) :
    ∃ t : R, t^2 = -(x^2+y^2+z^2) := by
  have h : (b*z-c*y)^2 = -(x^2+y^2+z^2)*a^2 := by
    linear_combination (y^2+z^2)*hh + (a*x-b*y-c*z)*hv
  obtain ⟨u,rfl⟩ := ha
  refine ⟨(b*z-c*y)*↑(u⁻¹),?_⟩
  rw [mul_pow,h,mul_assoc,← mul_pow,Units.mul_inv,one_pow,mul_one]

def HasRow (x y z : R) : Prop :=
  ∃ a b c : R, (IsUnit a ∨ IsUnit b ∨ IsUnit c) ∧ a^2+b^2+c^2 = 0 ∧ a*x+b*y+c*z = 0

theorem root_of_hasRow (x y z : R) (h : HasRow x y z) :
    ∃ t : R, t^2 = -(x^2+y^2+z^2) := by
  obtain ⟨a,b,c,hu,hh,hv⟩ := h
  rcases hu with ha|hb|hc
  · exact root_of_row a b c x y z ha hh hv
  · obtain ⟨t,ht⟩ := root_of_row b a c y x z hb (by rw [add_comm (b^2)]; exact hh)
      (by rw [add_comm (b*y)]; exact hv)
    exact ⟨t,ht.trans (by ring)⟩
  · obtain ⟨t,ht⟩ := root_of_row c a b z x y hc (by linear_combination hh)
      (by linear_combination hv)
    exact ⟨t,ht.trans (by ring)⟩

/-- Permute the coordinates so that the first two have unit sum of squares. -/
theorem modular_iff (x y z : R) (hu : IsUnit (x^2+y^2)) :
    HasRow x y z ↔ ∃ t : R, t^2 = -(x^2+y^2+z^2) := by
  refine ⟨root_of_hasRow x y z,?_⟩
  rintro ⟨t,ht⟩
  refine ⟨-z*x-t*y,-z*y+t*x,x^2+y^2,Or.inr (Or.inr hu),?_,?_⟩
  · linear_combination (x^2+y^2)*ht
  · ring

/-- For any factor m of the denominator, a numerator entry invertible
modulo m forces the negative of the input norm to be a square modulo m. -/
theorem root_of_matrix (d m : ℕ) (hd : m ∣ d) (M : Mat)
    (hm : M.transpose * M = (d:ℤ)^2 • (1 : Mat)) (x y z : ℤ)
    (hint : ∀ i, (d:ℤ) ∣ row M i x y z)
    (hu : ∃ i j, IsUnit (M i j : ZMod m)) :
    ∃ t : ZMod m, t^2 = -((x:ZMod m)^2+(y:ZMod m)^2+(z:ZMod m)^2) := by
  obtain ⟨i,j,hj⟩ := hu
  have hm' : (m:ℤ) ∣ (d:ℤ) := by exact_mod_cast hd
  have hd' := (ZMod.intCast_zmod_eq_zero_iff_dvd (d:ℤ) m).mpr hm'
  have hn := congrArg (fun u : ℤ => (u : ZMod m)) (row_norm d M hm i)
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (hm'.trans (hint i))
  unfold row at hv
  push_cast at hd' hn hv
  rw [hd',zero_pow (by decide : 2 ≠ 0)] at hn
  apply root_of_hasRow
  refine ⟨(M i 0:ZMod m),(M i 1:ZMod m),(M i 2:ZMod m),?_,hn,hv⟩
  fin_cases j
  · exact Or.inl hj
  · exact Or.inr (Or.inl hj)
  · exact Or.inr (Or.inr hj)

end TernaryTransfer.Denominator

/-!
# The obstruction at the exact common denominator

No primitivity condition on the input vector is needed for necessity.
-/

namespace TernaryTransfer.Denominator

def Reduced (d : ℕ) (M : Mat) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ d → ∃ i j, ¬ (p:ℤ) ∣ M i j

private theorem even_row (a b c : ℤ) (h : (a^2+b^2+c^2)%4 = 0) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have bits (x : ℤ) : (x^2%4 = 0 ∧ 2 ∣ x) ∨ x^2%4 = 1 := by
    obtain ⟨k,hk⟩ : ∃ k : ℤ, x = 2*k ∨ x = 2*k+1 := ⟨x/2,by omega⟩
    rcases hk with rfl|rfl
    · left
      rw [show (2*k)^2 = 4*k^2 by ring]
      exact ⟨by omega,by omega⟩
    · right
      rw [show (2*k+1)^2 = 4*(k^2+k)+1 by ring]
      omega
  have ha := bits a
  have hb := bits b
  have hc := bits c
  omega

theorem odd_of_reduced (d : ℕ) (M : Mat) (red : Reduced d M)
    (hm : M.transpose * M = (d:ℤ)^2 • (1 : Mat)) : d%2 = 1 := by
  by_contra h
  have h2 : 2 ∣ d := by omega
  obtain ⟨i,j,hj⟩ := red 2 Nat.prime_two h2
  obtain ⟨k,hk⟩ := h2
  have h4 : (d:ℤ)^2 = 4*(k:ℤ)^2 := by rw [hk]; push_cast; ring
  have hv := even_row (M i 0) (M i 1) (M i 2) (by rw [row_norm d M hm i,h4]; omega)
  apply hj
  fin_cases j
  · exact hv.1
  · exact hv.2.1
  · exact hv.2.2

private theorem unit_power (a : ℤ) (p e : ℕ) (hp : p.Prime) (ha : ¬ (p:ℤ) ∣ a) :
    IsUnit (a : ZMod (p^e)) := by
  have hu : IsUnit ((a.natAbs:ℕ) : ZMod (p^e)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hp.coprime_pow_of_not_dvd (mt Int.natCast_dvd.mpr ha))
  rcases Int.natAbs_eq a with h|h <;> rw [h] <;> simpa using hu

theorem reduced_obstruction (d : ℕ) (hd : 0 < d) (M : Mat)
    (red : Reduced d M) (hm : M.transpose * M = (d:ℤ)^2 • (1 : Mat))
    (x y z : ℤ) (hint : ∀ i, (d:ℤ) ∣ row M i x y z) :
    d%2 = 1 ∧ ∃ t : ZMod d, t^2 = -((x:ZMod d)^2+(y:ZMod d)^2+(z:ZMod d)^2) := by
  refine ⟨odd_of_reduced d M red hm,?_⟩
  suffices h : ∀ m : ℕ, m ∣ d →
      ∃ t : ZMod m, t^2 = -((x:ZMod m)^2+(y:ZMod m)^2+(z:ZMod m)^2) from h d (dvd_refl d)
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
  · intro p e hp he hh
    obtain ⟨i,j,hij⟩ := red p hp ((dvd_pow_self _ he.ne').trans hh)
    exact root_of_matrix d (p^e) hh M hm x y z hint ⟨i,j,unit_power _ p e hp hij⟩
  · intro h
    exact False.elim (hd.ne' (zero_dvd_iff.mp h))
  · intro _
    exact ⟨0,Subsingleton.elim _ _⟩
  · intro a b _ _ hab ha hb hdiv
    obtain ⟨u,hu⟩ := ha ((dvd_mul_right a b).trans hdiv)
    obtain ⟨v,hv⟩ := hb ((dvd_mul_left b a).trans hdiv)
    let e := ZMod.chineseRemainder hab
    refine ⟨e.symm (u,v), e.injective ?_⟩
    rw [map_pow,e.apply_symm_apply,map_neg,map_add,map_add,map_pow,map_pow,map_pow,
      map_intCast,map_intCast,map_intCast]
    exact Prod.ext hu hv

end TernaryTransfer.Denominator

/-!
# Integral factorization and reduction of a decomposable bivector

Division by a prime uses one invertible pivot, or a common factor of a
whole vector. This avoids a choice of Smith normal form or real lattice.
-/

namespace TernaryTransfer.Short

def minor {ι : Type} (q r : ι → ℤ) (i j : ι) := q i * r j - q j * r i

private theorem pivot {ι : Type} (q r : ι → ℤ) (p : ℕ) (hp : p.Prime)
    (h : ∀ i j, (p:ℤ) ∣ minor q r i j) (i : ι) (hi : ¬ (p:ℤ) ∣ q i) :
    ∃ k : ℤ, ∀ j, (p:ℤ) ∣ r j - k*q j := by
  have : Fact p.Prime := ⟨hp⟩
  have hu : (q i : ZMod p) ≠ 0 := fun e => hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
  let x := (r i : ZMod p) / (q i : ZMod p)
  refine ⟨(x.val:ℤ),fun j => ?_⟩
  have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (h i j)
  unfold minor at hm
  push_cast at hm
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  unfold x
  field_simp
  linear_combination hm

theorem divide_minor {ι : Type} (q r : ι → ℤ) (p : ℕ) (hp : p.Prime)
    (h : ∀ i j, (p:ℤ) ∣ minor q r i j) :
    ∃ u v : ι → ℤ, ∀ i j, (p:ℤ) * minor u v i j = minor q r i j := by
  by_cases e : ∀ i, (p:ℤ) ∣ q i
  · choose u hu using e
    refine ⟨u,r,fun i j => ?_⟩
    rw [minor, minor, hu i, hu j]
    ring
  push Not at e
  obtain ⟨i,hi⟩ := e
  obtain ⟨k,hk⟩ := pivot q r p hp h i hi
  choose v hv using hk
  refine ⟨q,v,fun j l => ?_⟩
  unfold minor
  linear_combination q l * hv j - q j * hv l

/-- A positive integral multiple of an integral alternating array is a
wedge of two integral vectors only if the array itself is such a wedge. -/
theorem integral_wedge {ι : Type} (B : ι → ι → ℤ) (n : ℕ) (hn : 0 < n)
    (q r : ι → ℤ) (h : ∀ i j, minor q r i j = (n:ℤ)*B i j) :
    ∃ u v : ι → ℤ, ∀ i j, minor u v i j = B i j := by
  induction n using Nat.strong_induction_on generalizing q r with
  | h n ih =>
    by_cases e : n = 1
    · exact ⟨q,r,fun i j => by simpa [e] using h i j⟩
    obtain ⟨p,hp,m,he⟩ := Nat.exists_prime_and_dvd e
    have hpm : (n:ℤ) = p*(m:ℤ) := by exact_mod_cast he
    obtain ⟨u,v,hv⟩ := divide_minor q r p hp fun i j =>
      ⟨(m:ℤ)*B i j,by rw [h, hpm, mul_assoc]⟩
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h0 => by rw [h0,mul_zero] at he; omega)
    refine ih m (by rw [he]; exact lt_mul_of_one_lt_left hm hp.one_lt) hm u v fun i j => ?_
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    rw [hv,h,hpm,mul_assoc]

abbrev Q4 := Fin 4 → ℤ
def sq4 (q : Q4) := (q 0)^2 + (q 1)^2 + (q 2)^2 + (q 3)^2
def pair4 (q r : Q4) := q 0*r 0 + q 1*r 1 + q 2*r 2 + q 3*r 3
def area2 (B : Fin 4 → Fin 4 → ℤ) :=
  B 0 1 ^ 2 + B 0 2 ^ 2 + B 0 3 ^ 2 + B 1 2 ^ 2 + B 1 3 ^ 2 + B 2 3 ^ 2

theorem area_identity (q r : Q4) :
    area2 (minor q r) = sq4 q * sq4 r - pair4 q r ^ 2 := by
  simp only [area2, minor, sq4, pair4]
  ring

theorem reduced_pair (B : Fin 4 → Fin 4 → ℤ) (hB : 0 < area2 B)
    (h : ∃ u v : Q4, minor u v = B) :
    ∃ q r : Q4, minor q r = B ∧ 0 < sq4 q ∧ sq4 q ≤ sq4 r ∧
      |2 * pair4 q r| ≤ sq4 q := by
  classical
  have nn (u : Q4) : 0 ≤ sq4 u := by unfold sq4; positivity
  let P (n : ℕ) := ∃ u v : Q4, minor u v = B ∧ sq4 u = (n:ℤ)
  have ex : ∃ n, P n := by
    obtain ⟨u,v,hu⟩ := h
    exact ⟨(sq4 u).toNat,u,v,hu,(Int.toNat_of_nonneg (nn u)).symm⟩
  obtain ⟨q,r,hqr,he⟩ := Nat.find_spec ex
  have hq : 0 < sq4 q := by
    rw [← hqr, area_identity] at hB
    by_contra! e
    nlinarith only [hB, sq_nonneg (pair4 q r), mul_nonpos_of_nonpos_of_nonneg e (nn r)]
  let k := (2*pair4 q r + sq4 q)/(2*sq4 q)
  let v := fun i => r i - k*q i
  have hv : minor q v = B := by
    rw [← hqr]
    funext i j
    simp only [v, minor]
    ring
  refine ⟨q,v,hv,hq,?_,?_⟩
  · have hrev : minor v (-q) = B := by
      rw [← hv]
      funext i j
      simp only [minor, Pi.neg_apply]
      ring
    have t := Nat.find_min' ex (m := (sq4 v).toNat)
      ⟨v,-q,hrev,(Int.toNat_of_nonneg (nn v)).symm⟩
    have := nn v
    omega
  · have g : pair4 q v = pair4 q r - k * sq4 q := by
      simp only [pair4, v, sq4]
      ring
    have e : (2*pair4 q r + sq4 q)%(2*sq4 q) = 2*pair4 q v + sq4 q := by
      rw [g, Int.emod_def]
      unfold k
      ring
    have hn := Int.emod_nonneg (2*pair4 q r + sq4 q) (show 2*sq4 q ≠ 0 by omega)
    have ht := Int.emod_lt_of_pos (2*pair4 q r + sq4 q) (show 0 < 2*sq4 q by omega)
    rw [abs_le]
    omega

/-- Parity improves the standard binary Hermite bound. If the shorter
vector fails the desired bound, all three reduced candidates have square
norm at most 2√R, and at least one has even square norm. -/
theorem parity_bound (n m t R : ℤ) (hn : 0 < n) (hm : n ≤ m)
    (ht : 0 ≤ t) (ht' : 2*t ≤ n) (hr : R = n*m - t^2) (bad : R < n^2) :
    n^2 ≤ 4*R ∧ m^2 ≤ 4*R ∧ (n+m-2*t)^2 ≤ 4*R := by
  have e : m ≤ n+t := by
    by_contra! h
    nlinarith only [hr,bad,mul_pos hn (sub_pos.mpr h),mul_nonneg ht (show 0 ≤ n-t by omega)]
  have main : (2*n-t)^2 ≤ 4*R := by
    nlinarith only [hr,mul_nonneg hn.le (sub_nonneg.mpr hm),
      mul_nonneg ht (show 0 ≤ 4*n-5*t by omega)]
  exact ⟨le_trans (pow_le_pow_left₀ hn.le (by omega) 2) main,
    le_trans (pow_le_pow_left₀ (by omega) (by omega) 2) main,
    le_trans (pow_le_pow_left₀ (by omega) (by omega) 2) main⟩

theorem short_pair (B : Fin 4 → Fin 4 → ℤ) (hB : 0 < area2 B)
    (h : ∃ u v : Q4, minor u v = B) :
    ∃ q r : Q4, minor q r = B ∧ 0 < sq4 q ∧
      (sq4 q ^ 2 ≤ area2 B ∨ 2 ∣ sq4 q ∧ sq4 q ^ 2 ≤ 4*area2 B) := by
  obtain ⟨q,r,he,hn,hm,ht⟩ := reduced_pair B hB h
  by_cases e : sq4 q ^ 2 ≤ area2 B
  · exact ⟨q,r,he,hn,.inl e⟩
  have hr : area2 B = sq4 q * sq4 r - |pair4 q r|^2 := by
    rw [← he,area_identity,sq_abs]
  rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ) ≤ 2)] at ht
  obtain ⟨ha,hb,hc⟩ := parity_bound _ _ _ _ hn hm (abs_nonneg _) ht hr (lt_of_not_ge e)
  by_cases hq : 2 ∣ sq4 q
  · exact ⟨q,r,he,hn,.inr ⟨hq,ha⟩⟩
  have flip (k : ℤ) : minor (r-k • q) (-q) = B := by
    rw [← he]
    funext i j
    simp only [minor, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  by_cases hr' : 2 ∣ sq4 r
  · exact ⟨r,-q,by simpa using flip 0,by omega,.inr ⟨hr',hb⟩⟩
  obtain ⟨k,hk,hkt⟩ : ∃ k : ℤ, k^2 = 1 ∧ k*pair4 q r = |pair4 q r| := by
    rcases le_total 0 (pair4 q r) with g|g
    · exact ⟨1,by decide,by rw [one_mul,abs_of_nonneg g]⟩
    · exact ⟨-1,by decide,by rw [neg_one_mul,abs_of_nonpos g]⟩
  have hv : sq4 (r-k • q) = sq4 q + sq4 r - 2*|pair4 q r| := by
    rw [← hkt]
    simp only [sq4,pair4,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination ((q 0)^2+(q 1)^2+(q 2)^2+(q 3)^2)*hk
  exact ⟨_,_,flip k,by omega,.inr ⟨by omega,by rw [hv]; exact hc⟩⟩

end TernaryTransfer.Short

/-
# Shortest element of a left ideal defined modulo an odd integer

Work in integral Hamilton quaternions. An even norm permits division by a
quaternion of norm two. For an odd norm all four rounding errors are
strictly below one half, so the nearest integral quotient is sufficient.
-/

namespace TernaryTransfer.Short

def prod4 (x y : Q4) : Q4 :=
  ![x 0*y 0-x 1*y 1-x 2*y 2-x 3*y 3,
    x 0*y 1+x 1*y 0+x 2*y 3-x 3*y 2,
    x 0*y 2+x 2*y 0+x 3*y 1-x 1*y 3,
    x 0*y 3+x 3*y 0+x 1*y 2-x 2*y 1]
def bar (x : Q4) : Q4 := ![x 0,-x 1,-x 2,-x 3]
def real4 (d : ℤ) : Q4 := ![d,0,0,0]

theorem prod_assoc (x y z : Q4) : prod4 (prod4 x y) z = prod4 x (prod4 y z) := by
  funext i
  fin_cases i <;> simp [prod4,Matrix.cons_val] <;> ring

theorem prod_sub (x y z : Q4) : prod4 (x-y) z = prod4 x z - prod4 y z := by
  funext i
  fin_cases i <;> simp [prod4,Matrix.cons_val] <;> ring

theorem prod_scale (d : ℤ) (x y : Q4) : prod4 (d • x) y = d • prod4 x y := by
  funext i
  fin_cases i <;> simp [prod4,Matrix.cons_val] <;> ring

theorem scale_prod (d : ℤ) (x y : Q4) : prod4 x (d • y) = d • prod4 x y := by
  funext i
  fin_cases i <;> simp [prod4,Matrix.cons_val] <;> ring

theorem prod_real (x : Q4) (d : ℤ) : prod4 x (real4 d) = d • x := by
  funext i
  fin_cases i <;> simp [prod4,real4,Matrix.cons_val] <;> ring

theorem real_prod (d : ℤ) (x : Q4) : prod4 (real4 d) x = d • x := by
  funext i
  fin_cases i <;> simp [prod4,real4,Matrix.cons_val]

theorem prod_bar (x : Q4) : prod4 x (bar x) = real4 (sq4 x) := by
  funext i
  fin_cases i <;> simp [prod4,bar,real4,sq4,Matrix.cons_val] <;> ring

theorem bar_prod (x : Q4) : prod4 (bar x) x = real4 (sq4 x) := by
  funext i
  fin_cases i <;> simp [prod4,bar,real4,sq4,Matrix.cons_val] <;> ring

theorem norm_prod (x y : Q4) : sq4 (prod4 x y) = sq4 x * sq4 y := by
  simp [sq4, prod4, Matrix.cons_val]
  ring

theorem norm_bar (x : Q4) : sq4 (bar x) = sq4 x := by
  simp [sq4,bar,Matrix.cons_val]

theorem norm_scale (d : ℤ) (x : Q4) : sq4 (d • x) = d^2 * sq4 x := by
  simp [sq4]
  ring

theorem norm_pos (x : Q4) (h : x ≠ 0) : 0 < sq4 x := by
  by_contra! g
  unfold sq4 at g
  apply h
  funext i
  fin_cases i <;> simp <;>
    nlinarith only [g,sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3)]

def Kills (d : ℤ) (A q : Q4) := ∃ z : Q4, prod4 q A = d • z

theorem kill_left {d : ℤ} {A q : Q4} (h : Kills d A q) (u : Q4) : Kills d A (prod4 u q) := by
  obtain ⟨z,hz⟩ := h
  exact ⟨prod4 u z,by rw [prod_assoc,hz,scale_prod]⟩

theorem kill_sub {d : ℤ} {A q r : Q4} (h : Kills d A q) (g : Kills d A r) :
    Kills d A (q-r) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw⟩ := g
  exact ⟨z-w,by rw [prod_sub,hz,hw,smul_sub]⟩

theorem half_norm (q : Q4) (he : 2 ∣ sq4 q) :
    ∃ u w : Q4, sq4 u = 2 ∧ prod4 u q = (2:ℤ) • w := by
  have par (a : ℤ) : a^2%2 = a%2 := by
    rw [sq,Int.mul_emod]
    rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with h|h <;> rw [h] <;> decide
  have a := par (q 0)
  have b := par (q 1)
  have c := par (q 2)
  have e := par (q 3)
  unfold sq4 at he
  suffices ∃ u : Q4, sq4 u = 2 ∧ ∀ i, 2 ∣ prod4 u q i by
    obtain ⟨u,hu,h⟩ := this
    choose w hw using h
    exact ⟨u,w,hu,funext hw⟩
  by_cases h : q 0%2 = q 1%2
  · refine ⟨![1,1,0,0],by decide,fun i => ?_⟩
    fin_cases i <;> simp [prod4,Matrix.cons_val] <;> omega
  by_cases g : q 0%2 = q 2%2
  · refine ⟨![1,0,1,0],by decide,fun i => ?_⟩
    fin_cases i <;> simp [prod4,Matrix.cons_val] <;> omega
  · refine ⟨![1,0,0,1],by decide,fun i => ?_⟩
    fin_cases i <;> simp [prod4,Matrix.cons_val] <;> omega

def Minimal (d : ℤ) (A q : Q4) := Kills d A q ∧ 0 < sq4 q ∧
  ∀ w : Q4, Kills d A w → 0 < sq4 w → sq4 q ≤ sq4 w

theorem minimal_exists (d : ℤ) (hd : 0 < d) (A : Q4) : ∃ q : Q4, Minimal d A q := by
  classical
  let P (n : ℕ) := ∃ q, Kills d A q ∧ 0 < sq4 q ∧ sq4 q = (n:ℤ)
  have ex : ∃ n, P n := by
    have g : 0 < sq4 (real4 d) := by
      simp [sq4,real4,Matrix.cons_val]
      positivity
    exact ⟨_,real4 d,⟨A,real_prod d A⟩,g,(Int.toNat_of_nonneg g.le).symm⟩
  obtain ⟨q,hq,hp,he⟩ := Nat.find_spec ex
  refine ⟨q,hq,hp,fun w h hw => ?_⟩
  have := Nat.find_min' ex (m := (sq4 w).toNat) ⟨w,h,hw,(Int.toNat_of_nonneg hw.le).symm⟩
  omega

theorem minimal_odd {d : ℤ} {A q : Q4} (hd : d%2 = 1) (h : Minimal d A q) :
    sq4 q % 2 = 1 := by
  by_contra bad
  obtain ⟨u,w,hu,hw⟩ := half_norm q (by omega)
  have H := kill_left h.1 u
  rw [hw] at H
  obtain ⟨z,hz⟩ := H
  rw [prod_scale] at hz
  have odd : Kills d A w := by
    refine ⟨((d+1)/2) • z - prod4 w A,?_⟩
    funext i
    have e := congrFun hz i
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at e ⊢
    have ht : 2*((d+1)/2) = d+1 := by omega
    linear_combination ((d+1)/2)*e - prod4 w A i*ht
  have m := congrArg sq4 hw
  rw [norm_prod,hu,norm_scale] at m
  have hp := h.2.1
  have := h.2.2 w odd (by nlinarith only [m,hp])
  nlinarith only [this,hp,m]

def nearest (n a : ℤ) := (a+n/2)/n

theorem nearest_bound (n a : ℤ) (hp : 0 < n) (ho : n%2 = 1) :
    4*(a-n*nearest n a)^2 < n^2 := by
  have ht : (a+n/2)%n = a - n*nearest n a + n/2 := by
    rw [nearest,Int.emod_def]
    ring
  have h1 := Int.emod_nonneg (a+n/2) hp.ne'
  have h2 := Int.emod_lt_of_pos (a+n/2) hp
  have lo : 0 < n+2*(a-n*nearest n a) := by omega
  have hi : 0 < n-2*(a-n*nearest n a) := by omega
  nlinarith only [mul_pos lo hi]

/-- Exact division for elements in the same left ideal. -/
theorem minimal_divides {d : ℤ} {A q : Q4} (hd : d%2 = 1) (h : Minimal d A q)
    (x : Q4) (hx : Kills d A x) : ∃ u : Q4, x = prod4 u q := by
  let n := sq4 q
  let y := prod4 x (bar q)
  let u : Q4 := fun i => nearest n (y i)
  let r := x - prod4 u q
  have hr : Kills d A r := kill_sub hx (kill_left h.1 u)
  have hq : 0 < n := h.2.1
  have he : prod4 r (bar q) = y - n • u := by
    unfold r
    rw [prod_sub,prod_assoc,prod_bar,prod_real]
  have bound (i : Fin 4) : 4*((y-n • u) i)^2 < n^2 :=
    nearest_bound n (y i) hq (minimal_odd hd h)
  have ht : sq4 r * n < n^2 := by
    change sq4 r * sq4 q < n^2
    rw [← norm_bar q,← norm_prod,he]
    unfold sq4
    linarith only [bound 0,bound 1,bound 2,bound 3]
  refine ⟨u,sub_eq_zero.mp ?_⟩
  change r = 0
  by_contra bad
  have hg : n ≤ sq4 r := h.2.2 _ hr (norm_pos r bad)
  nlinarith only [mul_le_mul_of_nonneg_right hg hq.le,ht]

theorem bar_bar (x : Q4) : bar (bar x) = x := by
  funext i
  fin_cases i <;> simp [bar,Matrix.cons_val]

theorem bar_scale (k : ℤ) (x : Q4) : bar (k • x) = k • bar x := by
  funext i
  fin_cases i <;> simp [bar,Matrix.cons_val]

theorem kill_bar (d : ℤ) (A : Q4) (ha : d ∣ sq4 A) : Kills d A (bar A) := by
  obtain ⟨k,hk⟩ := ha
  refine ⟨real4 k,?_⟩
  rw [bar_prod,hk]
  funext i
  fin_cases i <;> simp [real4,Matrix.cons_val]

end TernaryTransfer.Short

/- An integral quaternion of prescribed odd norm for each primitive generator. -/

namespace TernaryTransfer.Short

def Primitive4 (x : Q4) := ∃ b, pair4 x b = 1

theorem primitive_scale {x : Q4} (hx : Primitive4 x) (n d : ℤ) (z : Q4)
    (he : n • x = d • z) : d ∣ n := by
  obtain ⟨b,hb⟩ := hx
  have t (k : ℤ) (w : Q4) : pair4 (k • w) b = k * pair4 w b := by
    simp [pair4]
    ring
  have h := congrArg (fun w => pair4 w b) he
  rw [t,t,hb,mul_one] at h
  exact ⟨_,h⟩

theorem primitive_factor {A q : Q4} (hA : Primitive4 A)
    (y : Q4) (hy : bar A = prod4 y q) {k : ℤ} (z : Q4) (hz : q = k • z) : k ∣ 1 := by
  have h : A = k • bar (prod4 y z) := by
    calc
      A = bar (bar A) := (bar_bar A).symm
      _ = _ := by rw [hy,hz,scale_prod,bar_scale]
  exact primitive_scale hA 1 k _ (by rw [one_smul]; exact h)

theorem minimal_norm {d : ℤ} (hp : 0 < d) (hd : d%2 = 1) {A q : Q4}
    (ha : d ∣ sq4 A) (hA : Primitive4 A) (h : Minimal d A q) :
    sq4 q = d := by
  have hs := kill_left h.1 (bar q)
  rw [bar_prod] at hs
  obtain ⟨z,hz⟩ := hs
  rw [real_prod] at hz
  obtain ⟨k,hk⟩ := primitive_scale hA _ _ _ hz
  obtain ⟨u,hu⟩ := minimal_divides hd h (real4 d) ⟨A,real_prod d A⟩
  have eq : bar q = k • u := by
    have ht := congrArg (fun w => prod4 w (bar q)) hu
    rw [real_prod,prod_assoc,prod_bar,prod_real,hk,mul_smul] at ht
    funext i
    exact mul_left_cancel₀ hp.ne' (congrFun ht i)
  have eh : q = k • bar u := by rw [← bar_scale,← eq,bar_bar]
  obtain ⟨y,hy⟩ := minimal_divides hd h _ (kill_bar d A ha)
  have hdv := primitive_factor hA y hy _ eh
  have hpos : 0 < k := pos_of_mul_pos_right (hk ▸ h.2.1) hp.le
  have := Int.le_of_dvd (by decide : (0:ℤ) < 1) hdv
  rw [hk,show k = 1 by omega,mul_one]

/-- Existence and a division property which is uniform in the other solutions. -/
theorem generator {d : ℤ} (hp : 0 < d) (hd : d%2 = 1) {A : Q4}
    (ha : d ∣ sq4 A) (hA : Primitive4 A) :
    ∃ q, Kills d A q ∧ sq4 q = d ∧ ∀ x, Kills d A x → ∃ u, x = prod4 u q := by
  obtain ⟨q,hq⟩ := minimal_exists d hp A
  exact ⟨q,hq.1,minimal_norm hp hd ha hA hq,minimal_divides hd hq⟩

/-- Any two solutions of the prescribed norm differ by a left unit. -/
theorem associates {d : ℤ} (hp : 0 < d) (hd : d%2 = 1) {A : Q4}
    (ha : d ∣ sq4 A) (hA : Primitive4 A) (p q : Q4)
    (h1 : Kills d A p) (h2 : Kills d A q) (hp1 : sq4 p = d) (hp2 : sq4 q = d) :
    ∃ u, sq4 u = 1 ∧ p = prod4 u q := by
  obtain ⟨v,_,hv,div⟩ := generator hp hd ha hA
  obtain ⟨r,rfl⟩ := div _ h1
  obtain ⟨s,rfl⟩ := div _ h2
  rw [norm_prod,hv] at hp1 hp2
  have hr : sq4 r = 1 := mul_right_cancel₀ hp.ne' (hp1.trans (one_mul d).symm)
  have hs : sq4 s = 1 := mul_right_cancel₀ hp.ne' (hp2.trans (one_mul d).symm)
  refine ⟨prod4 r (bar s), by rw [norm_prod,norm_bar,hr,hs,one_mul],?_⟩
  rw [prod_assoc, ← prod_assoc (bar s),bar_prod,hs,real_prod,one_smul]

end TernaryTransfer.Short

/-! Integral quaternion pairs for a prescribed source and target in three dimensions. -/

namespace TernaryTransfer.Short

abbrev V3 := Fin 3 → ℤ
def sq3 (x : V3) := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
def orth (x y : V3) := x 0*y 0 + x 1*y 1 + x 2*y 2

def blade (s h : V3) : Fin 4 → Fin 4 → ℤ :=
  ![![0,-s 0,-s 1,-s 2],![s 0,0,h 2,-h 1],![s 1,-h 2,0,h 0],![s 2,h 1,-h 0,0]]

theorem blade_area (s h : V3) (e : orth s h = 0) : area2 (blade s h) = sq3 (s+h) := by
  simp [area2, blade, sq3]
  unfold orth at e
  linear_combination -2*e

set_option maxHeartbeats 2000000 in
theorem blade_wedge (s h : V3) (e : orth s h = 0) (hs : 0 < sq3 s) :
    ∃ q r : Q4, minor q r = blade s h := by
  let q : Q4 := ![0,s 0,s 1,s 2]
  let r : Q4 := ![sq3 s,h 1*s 2-h 2*s 1,h 2*s 0-h 0*s 2,h 0*s 1-h 1*s 0]
  have t : ∀ i j, minor q r i j = ((sq3 s).toNat:ℤ) * blade s h i j := by
    rw [Int.toNat_of_nonneg hs.le]
    unfold orth at e
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [minor,q,r,sq3,blade] <;>
      first | ring1 | linear_combination s 0*e | linear_combination -s 0*e |
        linear_combination s 1*e | linear_combination -s 1*e |
        linear_combination s 2*e | linear_combination -s 2*e
  obtain ⟨a,b,hab⟩ := integral_wedge _ _ (by omega) q r t
  exact ⟨a,b,funext fun i => funext (hab i)⟩

def rot4 (q : Q4) : Mat :=
  let a := q 0
  let b := q 1
  let c := q 2
  let d := q 3
  let n := sq4 q
  !![n-2*(c^2+d^2), 2*(b*c-a*d), 2*(b*d+a*c);
     2*(b*c+a*d), n-2*(b^2+d^2), 2*(c*d-a*b);
     2*(b*d-a*c), 2*(c*d+a*b), n-2*(b^2+c^2)]

def Carries (x y : V3) (d : ℤ) (M : Mat) : Prop :=
  M.transpose * M = d^2 • (1 : Mat) ∧ ∀ i, row M i (x 0) (x 1) (x 2) = d*y i

def ShortAt (x y : V3) : Prop :=
  ∃ (d : ℤ) (M : Mat), 0 < d ∧ d^2 ≤ sq3 x ∧ Carries x y d M

set_option maxHeartbeats 1500000 in
theorem rotation_gram (q : Q4) :
    (rot4 q).transpose * rot4 q = sq4 q ^ 2 • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, rot4, sq4] <;> ring

theorem rotation_even (q : Q4) (he : 2 ∣ sq4 q) : ∀ i j, 2 ∣ rot4 q i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [rot4] <;> omega

theorem rotation_image (q r : Q4) (s h : V3) (he : minor q r = blade s h) :
    Carries (s+h) (s-h) (sq4 q) (rot4 q) := by
  have g (i j : Fin 4) := congrFun (congrFun he i) j
  have a : minor q r 1 0 = s 0 := g 1 0
  have b : minor q r 2 0 = s 1 := g 2 0
  have c : minor q r 3 0 = s 2 := g 3 0
  have u : minor q r 2 3 = h 0 := g 2 3
  have v : minor q r 3 1 = h 1 := g 3 1
  have w : minor q r 1 2 = h 2 := g 1 2
  refine ⟨rotation_gram q, fun i => ?_⟩
  fin_cases i <;> simp [row, rot4, sq4, Matrix.cons_val] <;>
    rw [← a,← b,← c,← u,← v,← w] <;> unfold minor <;> ring

/-- Cancel a common factor of the denominator and all entries. -/
theorem cancel_frame (x y : V3) (k d : ℤ) (hk : 0 < k) (M : Mat)
    (h : Carries x y (k*d) M) (hc : ∀ i j, k ∣ M i j) :
    ∃ A : Mat, Carries x y d A := by
  choose F hF using hc
  let A : Mat := Matrix.of F
  have hA : ∀ i j, M i j = k*A i j := hF
  refine ⟨A, ?_, fun i => ?_⟩
  · ext i j
    have t := congrArg (fun B : Mat => B i j) h.1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hA, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_succ] at t ⊢
    apply mul_left_cancel₀ (pow_ne_zero 2 hk.ne')
    linear_combination t
  · have t := h.2 i
    simp only [row, hA] at t ⊢
    apply mul_left_cancel₀ hk.ne'
    linear_combination t

theorem aligned_short (s h : V3) (e : orth s h = 0) (hn : 0 < sq3 (s+h)) :
    ShortAt (s+h) (s-h) := by
  by_cases hs : 0 < sq3 s
  · have ha := blade_area s h e
    obtain ⟨q,r,hqr,hq,hb⟩ := short_pair _ (ha.symm ▸ hn : 0 < area2 (blade s h))
      (blade_wedge s h e hs)
    have hc := rotation_image q r s h hqr
    rw [ha] at hb
    rcases hb with hb|⟨hp,hb⟩
    · exact ⟨_,_,hq,hb,hc⟩
    obtain ⟨d,hd⟩ := hp
    have hm := rotation_even q (by exact ⟨d,hd⟩)
    rw [hd] at hc hq hb
    obtain ⟨A,hA⟩ := cancel_frame _ _ _ _ (by decide : (0:ℤ) < 2) _ hc hm
    exact ⟨d,A,by omega,by nlinarith only [hb],hA⟩
  · have sz : s = 0 := by
      unfold sq3 at hs
      ext i
      fin_cases i <;> simp <;>
        nlinarith only [hs,sq_nonneg (s 0),sq_nonneg (s 1),sq_nonneg (s 2)]
    subst s
    refine ⟨1,-1,by decide,by omega,?_,?_⟩
    · simp
    · intro i
      fin_cases i <;> simp [row]

end TernaryTransfer.Short

/-
# A short reduced denominator between any two ternary vectors of equal length

The denominator d satisfies d² ≤ R where R is the common squared length.
There is no squarefreeness or primitivity hypothesis.
-/

namespace TernaryTransfer.Short

open Denominator

theorem mod_four (x : ℤ) : x^2%4 = x%2 := by
  obtain ⟨a,ha⟩ : ∃ a : ℤ, x = 2*a ∨ x = 2*a+1 := ⟨x/2,by omega⟩
  rcases ha with rfl|rfl
  · rw [show (2*a)^2 = 4*a^2 by ring]
    omega
  · rw [show (2*a+1)^2 = 4*(a^2+a)+1 by ring]
    omega

set_option maxHeartbeats 800000 in
theorem align (x y : V3) (he : sq3 x = sq3 y) :
    ∃ p : Equiv.Perm (Fin 3), ∀ i, x i % 2 = y (p i) % 2 := by
  have h : x 0%2+x 1%2+x 2%2 = y 0%2+y 1%2+y 2%2 := by
    have a := mod_four (x 0)
    have b := mod_four (x 1)
    have c := mod_four (x 2)
    have d := mod_four (y 0)
    have e := mod_four (y 1)
    have f := mod_four (y 2)
    unfold sq3 at he
    omega
  let C (i j k : Fin 3) := x 0%2 = y i%2 ∧ x 1%2 = y j%2 ∧ x 2%2 = y k%2
  have g : C 0 1 2 ∨ C 0 2 1 ∨ C 1 0 2 ∨ C 1 2 0 ∨ C 2 0 1 ∨ C 2 1 0 := by
    clear he
    by_cases h0 : x 0%2 = y 0%2
    · by_cases h1 : x 1%2 = y 1%2
      · exact .inl ⟨h0,h1,by omega⟩
      · exact .inr (.inl ⟨h0,by omega,by omega⟩)
    by_cases h0' : x 0%2 = y 1%2
    · by_cases h1 : x 1%2 = y 0%2
      · exact .inr (.inr (.inl ⟨h0',h1,by omega⟩))
      · exact .inr (.inr (.inr (.inl ⟨h0',by omega,by omega⟩)))
    have h2 : x 0%2 = y 2%2 := by omega
    by_cases h1 : x 1%2 = y 0%2
    · exact .inr (.inr (.inr (.inr (.inl ⟨h2,h1,by omega⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨h2,by omega,by omega⟩))))
  have f (p : Equiv.Perm (Fin 3)) {i j k : Fin 3} (hi : p 0 = i) (hj : p 1 = j)
      (hk : p 2 = k) (hc : C i j k) : ∀ a, x a%2 = y (p a)%2 := by
    subst i j k
    intro a
    fin_cases a
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2
  rcases g with g|g|g|g|g|g
  · exact ⟨_,f (Equiv.refl _) rfl rfl rfl g⟩
  · exact ⟨_,f (Equiv.swap 1 2) (by decide) (by decide) (by decide) g⟩
  · exact ⟨_,f (Equiv.swap 0 1) (by decide) (by decide) (by decide) g⟩
  · exact ⟨_,f ((Equiv.swap 0 1) * (Equiv.swap 1 2)) (by decide) (by decide) (by decide) g⟩
  · exact ⟨_,f ((Equiv.swap 1 2) * (Equiv.swap 0 1)) (by decide) (by decide) (by decide) g⟩
  · exact ⟨_,f (Equiv.swap 0 2) (by decide) (by decide) (by decide) g⟩

theorem short_at (x y : V3) (hn : 0 < sq3 x) (he : sq3 x = sq3 y) : ShortAt x y := by
  obtain ⟨p,hp⟩ := align x y he
  have norm_eq (z : V3) : sq3 z = ∑ i, z i ^ 2 := by
    simp [sq3,Fin.sum_univ_succ,add_assoc]
  have ht : sq3 x = sq3 (y ∘ p) := by
    rw [he,norm_eq,norm_eq]
    exact (Equiv.sum_comp p fun i => y i ^ 2).symm
  let s : V3 := fun i => (x i+y (p i))/2
  let h : V3 := fun i => (x i-y (p i))/2
  have a : s+h = x := by
    funext i
    have := hp i
    simp only [s,h,Pi.add_apply]
    omega
  have b : s-h = y ∘ p := by
    funext i
    have := hp i
    simp only [s,h,Pi.sub_apply,Function.comp_apply]
    omega
  have o : orth s h = 0 := by
    rw [← a,← b] at ht
    simp only [sq3,Pi.add_apply,Pi.sub_apply] at ht
    unfold orth
    linarith only [ht]
  have hr := aligned_short s h o (by rwa [a])
  rw [a,b] at hr
  obtain ⟨d,M,hd,hb,hm,hi⟩ := hr
  refine ⟨d,M.submatrix p.symm id,hd,hb,?_,?_⟩
  · ext i j
    refine Eq.trans ?_ (congrArg (fun A : Mat => A i j) hm)
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.submatrix_apply,id_eq]
    exact Equiv.sum_comp p.symm fun k => M k i * M k j
  · intro i
    simpa only [row, Matrix.submatrix_apply, id_eq, Function.comp_apply, Equiv.apply_symm_apply]
      using hi (p.symm i)

/-- In lowest terms one can impose both the square-root obstruction and
the improved size bound, simultaneously, for a specified target. -/
theorem short_denominator (x y : V3) (hn : 0 < sq3 x) (he : sq3 x = sq3 y) :
    ∃ (d : ℕ) (M : Mat), 0 < d ∧ (d:ℤ)^2 ≤ sq3 x ∧ Reduced d M ∧
      Carries x y d M ∧ d%2 = 1 ∧ ∃ t : ZMod d, t^2 = -(sq3 x : ZMod d) := by
  classical
  let P (d : ℕ) := 0 < d ∧ ∃ M, Carries x y d M
  obtain ⟨k,T,hk,hb,hT⟩ := short_at x y hn he
  have hP : P k.toNat :=
    ⟨by omega,T,by rwa [Int.toNat_of_nonneg hk.le]⟩
  have ex : ∃ d, P d := ⟨_,hP⟩
  let d := Nat.find ex
  obtain ⟨hd,M,hM⟩ : P d := Nat.find_spec ex
  have red : Reduced d M := by
    intro p hprime hdiv
    by_contra bad
    push Not at bad
    obtain ⟨a,ha⟩ := hdiv
    have hpos : 0 < a := by
      apply Nat.pos_of_ne_zero
      intro e
      rw [e,mul_zero] at ha
      omega
    have eq : (d:ℤ) = (p:ℤ)*(a:ℤ) := by exact_mod_cast ha
    have hm := hM
    rw [eq] at hm
    obtain ⟨B,hB⟩ := cancel_frame _ _ _ _ (by exact_mod_cast hprime.pos) M hm bad
    have hlow : d ≤ a := Nat.find_min' ex ⟨hpos,B,hB⟩
    have hhigh : a < d := by rw [ha]; exact lt_mul_of_one_lt_left hpos hprime.one_lt
    omega
  have lb : d ≤ k.toNat := Nat.find_min' ex hP
  obtain ⟨ho,t,ht⟩ := reduced_obstruction d hd M red hM.1 (x 0) (x 1) (x 2)
    (fun i => ⟨y i,hM.2 i⟩)
  refine ⟨d,M,hd,le_trans (pow_le_pow_left₀ (by omega) (by omega) 2) hb,
    red,hM,ho,t,?_⟩
  simpa only [sq3,Int.cast_add,Int.cast_pow] using ht

end TernaryTransfer.Short

/- The exact denominator criterion for integral images of a primitive vector. -/

namespace TernaryTransfer.Short

open Denominator

def Primitive (x : V3) := ∃ a b c : ℤ, x 0*a + x 1*b + x 2*c = 1
def shift (x : V3) (t : ℤ) : Q4 := ![t,-x 0,-x 1,-x 2]

theorem primitive_shift (x : V3) (hx : Primitive x) (t : ℤ) : Primitive4 (shift x t) := by
  obtain ⟨a,b,c,h⟩ := hx
  exact ⟨![0,-a,-b,-c], by simpa [pair4,shift,Matrix.cons_val] using h⟩

theorem primitive_of_squarefree (x : V3) (n : ℕ) (hn : sq3 x = (n:ℤ))
    (hs : Squarefree n) : Primitive x := by
  let g := Int.gcd (x 0) (x 1)
  let d := Int.gcd g (x 2)
  have hx : (d:ℤ) ∣ g := Int.gcd_dvd_left _ _
  obtain ⟨a,ha⟩ := hx.trans (Int.gcd_dvd_left (x 0) (x 1))
  obtain ⟨b,hb⟩ := hx.trans (Int.gcd_dvd_right (x 0) (x 1))
  obtain ⟨c,hc⟩ := Int.gcd_dvd_right (g:ℤ) (x 2)
  have hd : d*d ∣ n := by
    rw [← Int.natCast_dvd_natCast,Nat.cast_mul,← hn]
    refine ⟨a^2+b^2+c^2,?_⟩
    rw [sq3,ha,hb,hc]
    ring
  have h1 : d = 1 := Nat.isUnit_iff.mp (hs d hd)
  let m := Int.gcdA g (x 2)
  have h2 : (1:ℤ) = (g:ℤ)*m + x 2*Int.gcdB g (x 2) := by
    have e := Int.gcd_eq_gcd_ab (g:ℤ) (x 2)
    rw [show Int.gcd (g:ℤ) (x 2) = 1 from h1, Nat.cast_one] at e
    exact e
  refine ⟨Int.gcdA (x 0) (x 1)*m, Int.gcdB (x 0) (x 1)*m, Int.gcdB g (x 2),?_⟩
  rw [h2,show (g:ℤ) = _ from Int.gcd_eq_gcd_ab (x 0) (x 1)]
  ring

theorem root_dvd (x : V3) (d : ℕ) (t : ZMod d) [NeZero d]
    (ht : t^2 = -(sq3 x : ZMod d)) : (d:ℤ) ∣ sq4 (shift x t.val) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have eq : sq4 (shift x t.val) = (t.val:ℤ)^2+sq3 x := by
    simp [sq4, shift, sq3, Matrix.cons_val]
    ring
  rw [eq]
  push_cast
  rw [ZMod.natCast_zmod_val,ht,neg_add_cancel]

theorem diag_sq (q : Q4) (p : ℤ) (hp : p ∣ sq4 q)
    (h : ∀ i, p ∣ rot4 q i i) : ∀ j, p ∣ 4 * (q j)^2 := by
  have a := h 0
  have b := h 1
  have c := h 2
  intro j
  fin_cases j
  · change p ∣ 4 * (q 0)^2
    rw [show 4 * (q 0)^2 = sq4 q + rot4 q 0 0 + rot4 q 1 1 + rot4 q 2 2 by
      simp [rot4,sq4,Matrix.cons_val]
      ring]
    exact dvd_add (dvd_add (dvd_add hp a) b) c
  · change p ∣ 4 * (q 1)^2
    rw [show 4 * (q 1)^2 = sq4 q + rot4 q 0 0 - rot4 q 1 1 - rot4 q 2 2 by
      simp [rot4,sq4,Matrix.cons_val]
      ring]
    exact dvd_sub (dvd_sub (dvd_add hp a) b) c
  · change p ∣ 4 * (q 2)^2
    rw [show 4 * (q 2)^2 = sq4 q - rot4 q 0 0 + rot4 q 1 1 - rot4 q 2 2 by
      simp [rot4,sq4,Matrix.cons_val]
      ring]
    exact dvd_sub (dvd_add (dvd_sub hp a) b) c
  · change p ∣ 4 * (q 3)^2
    rw [show 4 * (q 3)^2 = sq4 q - rot4 q 0 0 - rot4 q 1 1 + rot4 q 2 2 by
      simp [rot4,sq4,Matrix.cons_val]
      ring]
    exact dvd_add (dvd_sub (dvd_sub hp a) b) c

theorem rot_reduced (d : ℕ) (hd : d%2 = 1) (A q y : Q4) (hA : Primitive4 A)
    (hy : bar A = prod4 y q) (hn : sq4 q = (d:ℤ)) : Reduced d (rot4 q) := by
  intro p hp hpd
  by_contra bad
  push Not at bad
  have hprime := Nat.prime_iff_prime_int.mp hp
  have h2 : ¬ (p:ℤ) ∣ 2 := by
    intro h
    have e : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp (by exact_mod_cast h)).resolve_left hp.ne_one
    rw [e] at hpd
    omega
  have h4 : ¬ (p:ℤ) ∣ 4 := fun h => h2 (hprime.dvd_of_dvd_pow (n:=2) (by norm_num; exact h))
  have all (i) : (p:ℤ) ∣ q i := by
    have g := diag_sq q p (by rw [hn]; exact_mod_cast hpd) (fun j => bad j j) i
    exact hprime.dvd_of_dvd_pow ((hprime.dvd_or_dvd g).resolve_left h4)
  choose v hv using all
  exact hprime.not_isUnit (isUnit_of_dvd_one (primitive_factor hA y hy v
    (k := (p:ℤ)) (funext hv)))

theorem rot_integral (x : V3) (t d : ℤ) (q : Q4) (h : Kills d (shift x t) q) :
    ∀ i, d ∣ row (rot4 q) i (x 0) (x 1) (x 2) := by
  obtain ⟨z,hz⟩ := h
  have he : prod4 (prod4 q (shift x t)) (bar q) = d • prod4 z (bar q) := by
    rw [hz,prod_scale]
  intro i
  refine ⟨-prod4 z (bar q) i.succ,?_⟩
  have e := congrFun he i.succ
  rw [Pi.smul_apply, smul_eq_mul] at e
  rw [mul_neg,← e]
  fin_cases i <;> simp [rot4, row, prod4, shift, bar, sq4, Matrix.cons_val] <;> ring

/-- A specified root yields a quaternion of the right norm and a frame
with exact denominator. No choice of target region is built into the test. -/
theorem of_root (x : V3) (hx : Primitive x) (d : ℕ) (hp : 0 < d) (ho : d%2 = 1)
    (t : ZMod d) (ht : t^2 = -(sq3 x : ZMod d)) :
    ∃ q : Q4, sq4 q = (d:ℤ) ∧ Kills d (shift x t.val) q ∧ Reduced d (rot4 q) ∧
      (rot4 q).transpose * rot4 q = (d:ℤ)^2 • (1 : Mat) ∧
      ∀ i, (d:ℤ) ∣ row (rot4 q) i (x 0) (x 1) (x 2) := by
  have : NeZero d := ⟨hp.ne'⟩
  have hA := primitive_shift x hx t.val
  have ha := root_dvd x d t ht
  obtain ⟨q,hq,he,hdiv⟩ := generator (d:=(d:ℤ)) (by omega) (by omega) ha hA
  obtain ⟨y,hy⟩ := hdiv _ (kill_bar _ _ ha)
  exact ⟨q,he,hq,rot_reduced _ ho _ q y hA hy he,by rw [rotation_gram,he],
    rot_integral x _ _ _ hq⟩

theorem exact_iff (x : V3) (hx : Primitive x) (d : ℕ) (hp : 0 < d) :
    (∃ M : Mat, Reduced d M ∧ M.transpose * M = (d:ℤ)^2 • (1 : Mat) ∧
      ∀ i, (d:ℤ) ∣ row M i (x 0) (x 1) (x 2)) ↔
      d%2 = 1 ∧ ∃ t : ZMod d, t^2 = -(sq3 x : ZMod d) := by
  constructor
  · rintro ⟨M,hr,hm,hi⟩
    simpa only [sq3,Int.cast_add,Int.cast_pow] using
      reduced_obstruction d hp M hr hm (x 0) (x 1) (x 2) hi
  · rintro ⟨ho,t,ht⟩
    obtain ⟨q,_,_,hr,hm,hi⟩ := of_root x hx d hp ho t ht
    exact ⟨rot4 q,hr,hm,hi⟩

end TernaryTransfer.Short

/- Projective actions of quaternions of power-of-two norm on the cubic lattice. -/

namespace TernaryTransfer.Short

set_option maxHeartbeats 4000000 in
theorem rot_product (u v : Q4) : rot4 (prod4 u v) = rot4 u * rot4 v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, rot4, prod4, sq4, Matrix.cons_val] <;> ring

theorem pow_two_frame (k : ℕ) (M : Mat)
    (hm : M.transpose * M = ((2:ℤ)^k)^2 • (1 : Mat)) :
    ∃ P : Mat, P.transpose * P = 1 ∧ M = (2:ℤ)^k • P := by
  induction k generalizing M with
  | zero => exact ⟨M,by simpa using hm,by simp⟩
  | succ k ih =>
    have all (i j) : 2 ∣ M i j := by
      have he : (M 0 j)^2+(M 1 j)^2+(M 2 j)^2 = ((2:ℤ)^(k+1))^2 := by
        simpa [Matrix.mul_apply,Fin.sum_univ_succ,sq,add_assoc] using
          congrArg (fun A : Mat => A j j) hm
      rw [pow_succ (2:ℤ) k,mul_pow] at he
      have a := mod_four (M 0 j)
      have b := mod_four (M 1 j)
      have c := mod_four (M 2 j)
      fin_cases i
      · change 2 ∣ M 0 j
        omega
      · change 2 ∣ M 1 j
        omega
      · change 2 ∣ M 2 j
        omega
    choose f hf using all
    let A : Mat := Matrix.of f
    have hA : M = (2:ℤ) • A := Matrix.ext fun i j => hf i j
    rw [hA, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, pow_succ'] at hm
    have e : A.transpose * A = ((2:ℤ)^k)^2 • (1 : Mat) := by
      ext i j
      have t := congrArg (fun B : Mat => B i j) hm
      simp only [Matrix.smul_apply,smul_eq_mul] at t ⊢
      apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
      linear_combination t
    obtain ⟨P,hP,hf⟩ := ih A e
    exact ⟨P,hP,by rw [hA,hf,pow_succ',mul_smul]⟩

theorem unscale (x y : V3) (a b : ℤ) (ha : 0 < a) (M : Mat)
    (h : Carries x y (a*b) (a • M)) : Carries x y b M := by
  obtain ⟨h1,h2⟩ := h
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul] at h1
  constructor
  · ext i j
    have t := congrArg (fun B : Mat => B i j) h1
    simp only [Matrix.smul_apply,smul_eq_mul] at t ⊢
    apply mul_left_cancel₀ (pow_ne_zero 2 ha.ne')
    linear_combination t
  · intro i
    have t := h2 i
    simp only [row,Matrix.smul_apply,smul_eq_mul] at t ⊢
    apply mul_left_cancel₀ ha.ne'
    linear_combination t

theorem minimal_of_norm (d : ℤ) (hp : 0 < d) (A : Q4) (hA : Primitive4 A)
    (v : Q4) (h : Kills d A v) (hv : sq4 v = d) : Minimal d A v := by
  refine ⟨h,hv.symm ▸ hp,fun q hq hn => ?_⟩
  have hs := kill_left hq (bar q)
  rw [bar_prod] at hs
  obtain ⟨z,hz⟩ := hs
  rw [real_prod] at hz
  rw [hv]
  exact Int.le_of_dvd hn (primitive_scale hA _ _ _ hz)

theorem odd_part (n R : ℤ) (hp : 0 < n)
    (h : n^2 ≤ R ∨ 2 ∣ n ∧ n^2 ≤ 4*R) :
    ∃ k d : ℕ, n = (2:ℤ)^k*d ∧ 0 < d ∧ d%2 = 1 ∧ (d:ℤ)^2 ≤ R := by
  obtain ⟨k,d,hd,he⟩ := Nat.exists_eq_two_pow_mul_odd (show n.toNat ≠ 0 by omega)
  have eq : n = (2:ℤ)^k*d := by
    rw [← Int.toNat_of_nonneg hp.le,he]
    norm_cast
  have hd1 : d%2 = 1 := Nat.odd_iff.mp hd
  refine ⟨k,d,eq,by omega,hd1,?_⟩
  cases k with
  | zero =>
    simp only [pow_zero, one_mul] at eq
    rw [← eq]
    rcases h with h|h
    · exact h
    · omega
  | succ k =>
    rw [pow_succ] at eq
    have hb : 2*(d:ℤ) ≤ n := by
      rw [eq,mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by decide))
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(d:ℤ)) hb 2
    rcases h with h|h <;> nlinarith [sq_nonneg (d:ℤ)]

end TernaryTransfer.Short

/- Every target on a primitive sphere comes from a bounded root.
Any norm-d quaternion attached to that root works, up to a cubic isometry. -/

namespace TernaryTransfer.Short

def Path (x y : V3) :=
  ∃ d : ℕ, 0 < d ∧ (d:ℤ)^2 ≤ sq3 x ∧ d%2 = 1 ∧
    ∃ t : ZMod d, t^2 = -(sq3 x : ZMod d) ∧
      ∀ w : Q4, sq4 w = d → Kills d (shift x t.val) w →
        ∃ P : Mat, P.transpose * P = 1 ∧ Carries x y d (P * rot4 w)

theorem from_pair (x y : V3) (hx : Primitive x) (q r : Q4) (t : ℤ)
    (he : prod4 (bar q) r = shift x t) (hn : 0 < sq4 q)
    (hb : sq4 q ^ 2 ≤ sq3 x ∨ 2 ∣ sq4 q ∧ sq4 q ^ 2 ≤ 4*sq3 x)
    (hc : Carries x y (sq4 q) (rot4 q)) : Path x y := by
  obtain ⟨k,d,hd,hp,ho,hb⟩ := odd_part _ _ hn hb
  have : NeZero d := ⟨hp.ne'⟩
  have hR : t^2 + sq3 x = (2:ℤ)^k * d * sq4 r := by
    rw [← hd,← norm_bar q,← norm_prod,he]
    simp [shift,sq4,sq3,Matrix.cons_val]
    ring
  have hr : (t:ZMod d)^2 = -(sq3 x : ZMod d) := by
    have u := congrArg (fun n : ℤ => (n:ZMod d)) hR
    push_cast at u
    exact eq_neg_of_add_eq_zero_left (by simpa using u)
  refine ⟨d,hp,hb,ho,t,hr,fun w hw hm => ?_⟩
  have ht : Kills d (shift x t) q := by
    refine ⟨(2:ℤ)^k • r,?_⟩
    rw [← he,← prod_assoc,prod_bar,real_prod,hd,mul_comm,mul_smul]
  have hk : Kills d (shift x (t:ZMod d).val) q := by
    obtain ⟨z,hz⟩ := ht
    obtain ⟨m,hg⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (t-((t:ZMod d).val:ℤ)) d).mp
      (by push_cast; rw [ZMod.natCast_zmod_val,sub_self])
    have hsub : shift x (t:ZMod d).val = shift x t - real4 ((d:ℤ)*m) := by
      rw [← hg]
      funext i
      fin_cases i <;> simp [shift,real4,Matrix.cons_val]
    refine ⟨z-m • q,?_⟩
    rw [hsub]
    have hdiff : prod4 q (shift x t - real4 ((d:ℤ)*m)) =
        prod4 q (shift x t) - prod4 q (real4 ((d:ℤ)*m)) := by
      funext i
      fin_cases i <;> simp [prod4,Matrix.cons_val] <;> ring
    rw [hdiff,hz,prod_real,smul_sub,mul_smul]
  have hmin := minimal_of_norm _ (by omega : 0 < (d:ℤ)) _ (primitive_shift x hx _) w hm hw
  obtain ⟨u,hu⟩ := minimal_divides (by omega) hmin _ hk
  have hnu : sq4 u = (2:ℤ)^k := by
    rw [hu,norm_prod,hw] at hd
    exact mul_right_cancel₀ (show (d:ℤ) ≠ 0 by omega) hd
  obtain ⟨P,hP,hrot⟩ := pow_two_frame k (rot4 u) (by rw [rotation_gram,hnu])
  refine ⟨P,hP,unscale _ _ ((2:ℤ)^k) _ (by positivity) _ ?_⟩
  rw [hd,hu,rot_product,hrot,Matrix.smul_mul] at hc
  exact hc

theorem blade_product (s h : V3) (q r : Q4) (he : minor q r = blade s h) :
    prod4 (bar q) r = shift (s+h) (pair4 q r) := by
  have g (i j : Fin 4) := congrFun (congrFun he i) j
  have a : minor q r 1 0 = s 0 := g 1 0
  have b : minor q r 2 0 = s 1 := g 2 0
  have c : minor q r 3 0 = s 2 := g 3 0
  have u : minor q r 2 3 = h 0 := g 2 3
  have v : minor q r 3 1 = h 1 := g 3 1
  have w : minor q r 1 2 = h 2 := g 1 2
  funext i
  fin_cases i <;> simp [prod4,bar,shift,pair4,Matrix.cons_val,← a,← b,← c,← u,← v,← w,minor] <;> ring

theorem aligned_path (s h : V3) (ho : orth s h = 0) (hx : Primitive (s+h))
    (hn : 0 < sq3 (s+h)) : Path (s+h) (s-h) := by
  by_cases hs : 0 < sq3 s
  · have ha := blade_area s h ho
    obtain ⟨q,r,hqr,hq,hb⟩ := short_pair _ (ha.symm ▸ hn : 0 < area2 (blade s h))
      (blade_wedge s h ho hs)
    rw [ha] at hb
    exact from_pair _ _ hx q r _ (blade_product _ _ _ _ hqr) hq hb (rotation_image _ _ _ _ hqr)
  have sz : s = 0 := by
    unfold sq3 at hs
    ext i
    fin_cases i <;> simp <;>
      nlinarith only [hs,sq_nonneg (s 0),sq_nonneg (s 1),sq_nonneg (s 2)]
  rw [sz,zero_add] at hx hn
  rw [sz,zero_add,zero_sub]
  have p : Path h h := by
    have he : bar (real4 1) = real4 1 := by decide
    refine from_pair h h hx (real4 1) (shift h 0) 0 (by rw [he,real_prod,one_smul])
      (by decide) (.inl ?_) ?_
    · rw [show sq4 (real4 1) = 1 by decide]
      omega
    · refine ⟨rotation_gram _,?_⟩
      intro i
      fin_cases i <;> simp [row,rot4,real4,sq4,Matrix.cons_val]
  obtain ⟨d,hp,hb,hd,t,hr,hq⟩ := p
  refine ⟨d,hp,hb,hd,t,hr,fun w hw hm => ?_⟩
  obtain ⟨P,hP,h1,h2⟩ := hq w hw hm
  refine ⟨-P,by simp [hP],by rw [Matrix.neg_mul,Matrix.transpose_neg,neg_mul_neg,h1],fun i => ?_⟩
  have e := h2 i
  simp only [Matrix.neg_mul,Matrix.neg_apply,Pi.neg_apply,row] at e ⊢
  linear_combination -e

theorem root_path (x y : V3) (hx : Primitive x) (hn : 0 < sq3 x) (he : sq3 x = sq3 y) : Path x y := by
  obtain ⟨p,hp⟩ := align x y he
  have norm_eq (z : V3) : sq3 z = ∑ i, z i ^ 2 := by
    simp [sq3,Fin.sum_univ_succ,add_assoc]
  have ht : sq3 x = sq3 (y ∘ p) := by
    rw [he,norm_eq,norm_eq]
    exact (Equiv.sum_comp p fun i => y i ^ 2).symm
  let s : V3 := fun i => (x i+y (p i))/2
  let h : V3 := fun i => (x i-y (p i))/2
  have a : s+h = x := by
    funext i
    have := hp i
    simp only [s,h,Pi.add_apply]
    omega
  have b : s-h = y ∘ p := by
    funext i
    have := hp i
    simp only [s,h,Pi.sub_apply,Function.comp_apply]
    omega
  have o : orth s h = 0 := by
    rw [← a,← b] at ht
    simp only [sq3,Pi.add_apply,Pi.sub_apply] at ht
    unfold orth
    linarith only [ht]
  have hr := aligned_path s h o (by rwa [a]) (by rwa [a])
  rw [a,b] at hr
  obtain ⟨d,hp,hb,hd,t,ht,hq⟩ := hr
  refine ⟨d,hp,hb,hd,t,ht,fun w hw hm => ?_⟩
  obtain ⟨P,hP,h1,h2⟩ := hq w hw hm
  have hmul : P.submatrix p.symm id * rot4 w = (P * rot4 w).submatrix p.symm id := by
    ext i j
    simp [Matrix.mul_apply]
  refine ⟨P.submatrix p.symm id,?_,?_⟩
  · ext i j
    refine Eq.trans ?_ (congrArg (fun A : Mat => A i j) hP)
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.submatrix_apply,id_eq]
    exact Equiv.sum_comp p.symm fun k => P k i * P k j
  · rw [hmul]
    constructor
    · ext i j
      refine Eq.trans ?_ (congrArg (fun A : Mat => A i j) h1)
      simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.submatrix_apply,id_eq]
      exact Equiv.sum_comp p.symm fun k => (P*rot4 w) k i * (P*rot4 w) k j
    · intro i
      simpa only [row, Matrix.submatrix_apply, id_eq, Function.comp_apply, Equiv.apply_symm_apply]
        using h2 (p.symm i)

end TernaryTransfer.Short

/-!
# Reversal and coprime composition of modular-root transitions

A transition records an actual integral endpoint, without taking the
quotient by signed permutations. The common root is an integer lift.
A primitive initial point suffices for the factorization direction.
All prime norms in the resulting path together have product at most
the radius of the sphere. Only Mathlib and local algebra lemmas are used.
-/

namespace TernaryTransfer.Short

/-- A quaternion of norm d taking x to y, representing the root t. -/
def Move (x y : V3) (d t : ℤ) : Prop :=
  ∃ q : Q4, sq4 q = d ∧ Kills d (shift x t) q ∧
    prod4 q (shift x t) = prod4 (shift y t) q

theorem scalar_cancel {d : ℤ} (hd : 0 < d) {q p : Q4} (h : d • q = d • p) : q = p := by
  funext i
  exact mul_left_cancel₀ hd.ne' (congrFun h i)

theorem cancel_right (a b q : Q4) (hq : 0 < sq4 q)
    (h : prod4 a q = prod4 b q) : a = b := by
  have e := congrArg (fun w => prod4 w (bar q)) h
  simp only [prod_assoc,prod_bar,prod_real] at e
  exact scalar_cancel hq e

theorem intertwine_iff (x y : V3) (t : ℤ) (q : Q4) (hq : 0 < sq4 q) :
    prod4 q (shift x t) = prod4 (shift y t) q ↔ Carries x y (sq4 q) (rot4 q) := by
  have he (i : Fin 3) : prod4 (prod4 q (shift x t)) (bar q) i.succ =
      -row (rot4 q) i (x 0) (x 1) (x 2) := by
    fin_cases i <;> simp [prod4,bar,shift,Matrix.cons_val,row,rot4,sq4] <;> ring
  have hf (i : Fin 3) : (sq4 q • shift y t) i.succ = -(sq4 q * y i) := by
    fin_cases i <;> simp [shift,Matrix.cons_val]
  constructor
  · intro h
    refine ⟨rotation_gram q,fun i => neg_injective ?_⟩
    rw [← he,← hf,h,prod_assoc,prod_bar,prod_real]
  · intro h
    apply cancel_right _ _ (bar q) (by rwa [norm_bar])
    rw [prod_assoc (shift y t),prod_bar,prod_real]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [prod4,bar,shift,Matrix.cons_val,sq4]
      ring
    · rw [he,hf,h.2]

theorem move_iff (x y : V3) (d t : ℤ) (hd : 0 < d) :
    Move x y d t ↔ ∃ q, sq4 q = d ∧ Kills d (shift x t) q ∧ Carries x y d (rot4 q) := by
  constructor
  · rintro ⟨q,rfl,hk,he⟩
    exact ⟨q,rfl,hk,(intertwine_iff _ _ _ _ hd).mp he⟩
  · rintro ⟨q,rfl,hk,he⟩
    exact ⟨q,rfl,hk,(intertwine_iff _ _ _ _ hd).mpr he⟩

theorem move_exists (x : V3) (d t : ℤ) (hd : 0 < d) (q : Q4)
    (hn : sq4 q = d) (hk : Kills d (shift x t) q) :
    ∃ y : V3, prod4 q (shift x t) = prod4 (shift y t) q := by
  choose y hy using rot_integral x t d q hk
  exact ⟨y,(intertwine_iff x y t q (hn.symm ▸ hd)).mpr
    ⟨rotation_gram q,by rwa [hn]⟩⟩

theorem mirror_mul (a b : Q4) : -bar (prod4 a b) = prod4 (bar b) (-bar a) ∧
    -bar (prod4 a b) = prod4 (-bar b) (bar a) := by
  constructor <;> funext i <;> fin_cases i <;> simp [prod4,bar,Matrix.cons_val] <;> ring

theorem mirror_shift (x : V3) (t : ℤ) : -bar (shift x t) = shift x (-t) := by
  funext i
  fin_cases i <;> simp [bar,shift,Matrix.cons_val]

theorem move_reverse (x y : V3) (d t : ℤ) (h : Move x y d t) : Move y x d (-t) := by
  obtain ⟨q,hn,⟨r,hr⟩,he⟩ := h
  have e : prod4 (bar q) (shift y (-t)) = prod4 (shift x (-t)) (bar q) := by
    rw [← mirror_shift y,← mirror_shift x,← (mirror_mul _ _).1,
      ← (mirror_mul _ _).2,he]
  refine ⟨bar q,(norm_bar _).trans hn,⟨-bar r,?_⟩,e⟩
  rw [e,← mirror_shift,← (mirror_mul _ _).2,hr,bar_scale,smul_neg]

theorem move_lift (x y : V3) (d t k : ℤ) (h : Move x y d t) :
    Move x y d (t+d*k) := by
  obtain ⟨q,hn,⟨r,hr⟩,he⟩ := h
  have left : prod4 q (shift x (t+d*k)) = prod4 q (shift x t) + d • k • q := by
    funext i
    fin_cases i <;> simp [prod4,shift,Matrix.cons_val] <;> ring
  have right : prod4 (shift y (t+d*k)) q = prod4 (shift y t) q + d • k • q := by
    funext i
    fin_cases i <;> simp [prod4,shift,Matrix.cons_val] <;> ring
  exact ⟨q,hn,⟨r+k • q,by rw [left,hr,smul_add]⟩,by rw [left,right,he]⟩

/-- At coprime norms the congruence survives composition. -/
theorem move_compose (x y z : V3) (d e t : ℤ) (hc : IsCoprime d e)
    (h : Move x y d t) (g : Move y z e t) : Move x z (d*e) t := by
  obtain ⟨q,hq,⟨u,hu⟩,ha⟩ := h
  obtain ⟨p,hp,⟨v,hv⟩,hb⟩ := g
  have mid : prod4 (prod4 p q) (shift x t) = prod4 (prod4 p (shift y t)) q := by
    rw [prod_assoc,ha,prod_assoc]
  refine ⟨prod4 p q,by rw [norm_prod,hp,hq,mul_comm],?_,by rw [mid,hb,prod_assoc]⟩
  have div (i) : d*e ∣ prod4 (prod4 p q) (shift x t) i := by
    apply hc.mul_dvd
    · rw [prod_assoc,hu,scale_prod]
      exact ⟨prod4 p u i,rfl⟩
    · rw [mid,hv,prod_scale]
      exact ⟨prod4 v q i,rfl⟩
  choose w hw using div
  exact ⟨w,funext hw⟩

/-- The input roots may be chosen independently at coprime factors. -/
theorem move_crt (x y z : V3) (d e s t : ℤ) (hc : IsCoprime d e)
    (h : Move x y d s) (g : Move y z e t) :
    ∃ u : ℤ, u ≡ s [ZMOD d] ∧ u ≡ t [ZMOD e] ∧ Move x z (d*e) u := by
  obtain ⟨a,b,hab⟩ := hc
  have lift : s+d*(a*(t-s)) = t+e*(b*(s-t)) := by
    linear_combination (t-s)*hab
  refine ⟨s+d*(a*(t-s)),?_,?_,move_compose x y z _ _ _ ⟨a,b,hab⟩
    (move_lift _ _ _ _ _ h) (lift.symm ▸ move_lift _ _ _ _ (b*(s-t)) g)⟩
  · exact Int.modEq_iff_dvd.mpr ⟨-(a*(t-s)),by ring⟩
  · rw [lift]
    exact Int.modEq_iff_dvd.mpr ⟨-(b*(s-t)),by ring⟩

theorem move_root (x z : V3) (d t : ℤ) (hd : 0 < d) (h : Move x z d t) :
    d ∣ sq4 (shift x t) := by
  obtain ⟨q,hq,⟨u,hu⟩,_⟩ := h
  have eq := congrArg sq4 hu
  rw [norm_prod,norm_scale,hq,sq,mul_assoc] at eq
  exact ⟨sq4 u,mul_left_cancel₀ hd.ne' eq⟩

/-- Splitting off an odd divisor requires no coprimality of the two factors. -/
theorem move_factor (x z : V3) (d e t : ℤ) (hx : Primitive x)
    (hd : 0 < d) (he : 0 < e) (ho : d%2 = 1) (h : Move x z (d*e) t) :
    ∃ y, Move x y d t ∧ Move y z e t := by
  have ha := dvd_trans (dvd_mul_right d e) (move_root _ _ _ _ (mul_pos hd he) h)
  obtain ⟨q,hk,hq,div⟩ := generator hd ho ha (primitive_shift x hx t)
  obtain ⟨y,hy⟩ := move_exists x _ _ hd q hq hk
  refine ⟨y,⟨q,hq,hk,hy⟩,?_⟩
  obtain ⟨w,hw,⟨u,hu⟩,hg⟩ := h
  obtain ⟨p,rfl⟩ := div w ⟨e • u,by rw [hu,mul_smul]⟩
  have mid : prod4 (prod4 p (shift y t)) q = prod4 (prod4 p q) (shift x t) := by
    rw [prod_assoc,← hy,prod_assoc]
  rw [norm_prod,hq,mul_comm d] at hw
  refine ⟨p,mul_right_cancel₀ hd.ne' hw,?_,cancel_right _ _ q (by omega) ?_⟩
  · have eq := congrArg (fun w => prod4 w (bar q)) (mid.trans hu)
    change prod4 (prod4 (prod4 p (shift y t)) q) (bar q) = prod4 ((d*e) • u) (bar q) at eq
    rw [prod_assoc,prod_bar,prod_real,hq,prod_scale,mul_smul] at eq
    exact ⟨prod4 u (bar q),scalar_cancel hd eq⟩
  · rw [mid,hg,prod_assoc (shift z t)]

theorem move_mul_iff (x z : V3) (d e t : ℤ) (hx : Primitive x)
    (hd : 0 < d) (he : 0 < e) (ho : d%2 = 1) (hc : IsCoprime d e) :
    Move x z (d*e) t ↔ ∃ y, Move x y d t ∧ Move y z e t := by
  refine ⟨move_factor _ _ _ _ _ hx hd he ho,?_⟩
  rintro ⟨y,h,g⟩
  exact move_compose _ _ _ _ _ _ hc h g

/-- Two coprime transitions can be interchanged, with the same initial
and final points and the same root assigned to each norm. -/
theorem move_commute (x y z : V3) (d e s t : ℤ) (hx : Primitive x)
    (hd : 0 < d) (he : 0 < e) (ho : e%2 = 1) (hc : IsCoprime d e)
    (h : Move x y d s) (g : Move y z e t) :
    ∃ w, Move x w e t ∧ Move w z d s := by
  obtain ⟨u,hs,ht,hu⟩ := move_crt _ _ _ _ _ _ _ hc h g
  rw [mul_comm d e] at hu
  obtain ⟨w,hw,hz⟩ := move_factor _ _ _ _ _ hx he hd ho hu
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp hs
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp ht
  exact ⟨w,by rw [show t = u+e*b by omega]; exact move_lift _ _ _ _ _ hw,
    by rw [show s = u+d*a by omega]; exact move_lift _ _ _ _ _ hz⟩

/-- Start with a unit, then use odd prime steps, keeping one integer
lift t throughout. The index is the product of the prime norms. -/
inductive PrimePath (x : V3) (t : ℤ) : V3 → ℕ → Prop
  | unit {y} : Move x y 1 t → PrimePath x t y 1
  | next {y z d p} : PrimePath x t y d → Nat.Prime p → p%2 = 1 →
      Move y z p t → PrimePath x t z (d*p)

theorem factor_primes (x z : V3) (hx : Primitive x) (d : ℕ) (t : ℤ)
    (hd : 0 < d) (ho : d%2 = 1) (h : Move x z d t) : PrimePath x t z d := by
  induction d using Nat.strong_induction_on generalizing z with
  | h d ih =>
    by_cases h1 : d = 1
    · subst d
      exact .unit (by simpa using h)
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd h1
    rw [hk,mul_comm] at hd ho h ⊢
    rw [Nat.cast_mul] at h
    have hk0 : 0 < k := Nat.pos_of_mul_pos_right hd
    have hlt : k < k*p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hk0
    have hp0 := hp.pos
    rw [Nat.mul_mod] at ho
    have odd : k%2 = 1 ∧ p%2 = 1 := by
      rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with a|a <;>
        rcases (show p%2 = 0 ∨ p%2 = 1 by omega) with b|b <;> rw [a,b] at ho <;> omega
    obtain ⟨y,hy,hz⟩ := move_factor _ _ _ _ _ hx (by omega) (by omega) (by omega) h
    exact .next (ih k (by rwa [hk,mul_comm]) y hk0 odd.1 hy) hp odd.2 hz

theorem carries_norm (x y : V3) (d : ℕ) (hd : 0 < d) (M : Mat) (h : Carries x y d M) :
    sq3 x = sq3 y := by
  have g := Denominator.norm_image d M h.1 (x 0) (x 1) (x 2)
  rw [h.2,h.2,h.2] at g
  apply mul_left_cancel₀ (pow_ne_zero 2 (show (d:ℤ) ≠ 0 by omega))
  unfold sq3
  linear_combination -g

theorem move_norm (x y : V3) (d : ℕ) (t : ℤ) (hd : 0 < d) (h : Move x y d t) :
    sq3 x = sq3 y := by
  obtain ⟨q,_,_,hc⟩ := (move_iff _ _ _ _ (by omega)).mp h
  exact carries_norm x y d hd _ hc

theorem prime_path_norm {x y : V3} {d : ℕ} {t : ℤ} (h : PrimePath x t y d) :
    sq3 x = sq3 y := by
  induction h with
  | unit h => exact move_norm _ _ 1 t (by decide) (by simpa using h)
  | next _ hp _ h ih => exact ih.trans (move_norm _ _ _ t hp.pos h)

/-- Cancel a common quaternion action, retaining the final cubic isometry. -/
theorem finish_frame (x z y : V3) (M U : Mat) (d : ℤ) (hd : 0 < d)
    (hu : U.transpose * U = 1) (hm : Carries x z d M)
    (hc : Carries x y d (U*M)) : Carries z y 1 U := by
  refine ⟨by simpa using hu,fun i => ?_⟩
  have e := hc.2 i
  have a := hm.2 0
  have b := hm.2 1
  have c := hm.2 2
  apply mul_left_cancel₀ hd.ne'
  simp [row,Matrix.mul_apply,Fin.sum_univ_succ] at e
  unfold row at a b c ⊢
  linear_combination e - U i 0*a - U i 1*b - U i 2*c

/-- Every point of a positive ternary sphere is reached from any primitive
seed by prime steps of total product at most the radius, with a common
root lift, followed by a signed permutation. -/
theorem prime_path_iff (x y : V3) (hx : Primitive x) (hn : 0 < sq3 x) :
    sq3 x = sq3 y ↔ ∃ (d : ℕ) (t : ℤ) (z : V3) (U : Mat),
      0 < d ∧ (d:ℤ)^2 ≤ sq3 x ∧ (d:ℤ) ∣ t^2 + sq3 x ∧
      PrimePath x t z d ∧ Carries z y 1 U := by
  constructor
  · intro he
    obtain ⟨d,hd,hb,ho,t,ht,hp⟩ := root_path x y hx hn he
    obtain ⟨q,hq,hk,_⟩ := of_root x hx d hd ho t ht
    obtain ⟨U,hu,hc⟩ := hp q hq hk
    have pos : 0 < (d:ℤ) := by omega
    obtain ⟨z,hz⟩ := move_exists _ _ _ pos q hq hk
    have move : Move x z d t.val := ⟨q,hq,hk,hz⟩
    have hh := (intertwine_iff _ _ _ _ (hq.symm ▸ pos)).mp hz
    rw [hq] at hh
    refine ⟨d,t.val,z,U,hd,hb,?_,factor_primes x z hx d _ hd ho move,
      finish_frame _ _ _ _ _ _ pos hu hh hc⟩
    simpa [sq4,shift,Matrix.cons_val,sq3,add_assoc] using move_root _ _ _ _ pos move
  · rintro ⟨d,t,z,U,_,_,_,h,hU⟩
    exact (prime_path_norm h).trans (carries_norm z y 1 (by decide) U (by simpa using hU))

end TernaryTransfer.Short

/-!
# A fourth-root cutoff with one final prime step

The small-prime orbit may be any subset of the sphere closed under
signed permutations and the indicated transitions. Every other point
is a signed permutation of a single large-prime neighbor of that set.
-/

namespace TernaryTransfer.Short

def Stable (R : ℤ) (S : V3 → Prop) :=
  (∀ x, S x → sq3 x = R) ∧
  (∀ x y U, S x → Carries x y 1 U → S y) ∧
  ∀ x y (p : ℕ) (t : ℤ), S x → p.Prime → p%2 = 1 → (p:ℤ)^4 ≤ R →
    Move x y p t → S y

def LargeNeighbor (R : ℤ) (S : V3 → Prop) (y : V3) :=
  ∃ (x z : V3) (p : ℕ) (t : ℤ) (U : Mat),
    S x ∧ p.Prime ∧ p%2 = 1 ∧ R < (p:ℤ)^4 ∧ (p:ℤ)^2 ≤ R ∧
      Move x z p t ∧ Carries z y 1 U

theorem stable_path {R : ℤ} {S : V3 → Prop} (hs : Stable R S)
    {x y : V3} {t : ℤ} {d : ℕ} (hx : S x) (path : PrimePath x t y d)
    (small : ∀ p : ℕ, p.Prime → p ∣ d → (p:ℤ)^4 ≤ R) : S y := by
  induction path with
  | unit h =>
    obtain ⟨q,_,_,hc⟩ := (move_iff _ _ _ _ (by decide)).mp h
    exact hs.2.1 _ _ _ hx hc
  | @next a b k p prev hp odd h ih =>
    exact hs.2.2 _ _ _ _ (ih fun r hr hrd => small r hr (hrd.trans (dvd_mul_right k p)))
      hp odd (small p hp (dvd_mul_left p k)) h

theorem fourth_bound (k p R : ℤ) (hk : 0 < k) (hp : 0 < p)
    (h : (k*p)^2 ≤ R) (big : R < p^4) : k^4 ≤ R ∧ p^2 ≤ R := by
  have hkp : k ≤ p := by
    by_contra! lt
    have ht := pow_le_pow_left₀ (by positivity : 0 ≤ p*p)
      (mul_le_mul_of_nonneg_right lt.le hp.le) 2
    nlinarith only [ht,h,big]
  have ha := pow_le_pow_left₀ (by positivity : 0 ≤ k*k)
    (mul_le_mul_of_nonneg_left hkp hk.le) 2
  have hb := pow_le_pow_left₀ hp.le (show p ≤ k*p by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) hp.le) 2
  exact ⟨by nlinarith only [ha,h], hb.trans h⟩

/-- The choice of a large prime divisor can always be put last. -/
theorem fourth_root_cover (R : ℤ) (hr : 0 < R) (S : V3 → Prop) (hs : Stable R S)
    (x : V3) (hx : Primitive x) (hxs : S x) (y : V3) (hy : sq3 y = R) :
    S y ∨ LargeNeighbor R S y := by
  have hn := hs.1 x hxs
  obtain ⟨d,hd,hb,ho,t,ht,hpath⟩ := root_path x y hx (by omega) (hn.trans hy.symm)
  rw [hn] at hb
  obtain ⟨q,hq,hk,_⟩ := of_root x hx d hd ho t ht
  obtain ⟨U,hu,hc⟩ := hpath q hq hk
  have pos : 0 < (d:ℤ) := by omega
  obtain ⟨w,hw⟩ := move_exists _ _ _ pos q hq hk
  have full : Move x w d t.val := ⟨q,hq,hk,hw⟩
  have hm := (intertwine_iff _ _ _ _ (hq.symm ▸ pos)).mp hw
  rw [hq] at hm
  have finish := finish_frame x w y _ _ _ pos hu hm hc
  by_cases small : ∀ p : ℕ, p.Prime → p ∣ d → (p:ℤ)^4 ≤ R
  · exact .inl (hs.2.1 _ _ _ (stable_path hs hxs (factor_primes _ _ hx d _ hd ho full) small) finish)
  push Not at small
  obtain ⟨p,hp,⟨k,hk'⟩,big⟩ := small
  generalize (t.val:ℤ) = a at full
  rw [hk',mul_comm p k] at hd ho hb full
  rw [Nat.cast_mul] at hb full
  have hk0 : 0 < k := Nat.pos_of_mul_pos_right hd
  have hp0 := hp.pos
  rw [Nat.mul_mod] at ho
  have odd : k%2 = 1 ∧ p%2 = 1 := by
    rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with a|a <;>
      rcases (show p%2 = 0 ∨ p%2 = 1 by omega) with b|b <;> rw [a,b] at ho <;> omega
  obtain ⟨bound,bp⟩ := fourth_bound _ _ _ (by omega) (by omega) hb big
  obtain ⟨z,hz,step⟩ := move_factor _ _ _ _ _ hx (by omega) (by omega) (by omega) full
  have sz : S z := by
    apply stable_path hs hxs (factor_primes _ _ hx k _ hk0 odd.1 hz)
    intro r _ hrd
    have le : (r:ℤ) ≤ k := by exact_mod_cast Nat.le_of_dvd hk0 hrd
    exact (pow_le_pow_left₀ (Int.natCast_nonneg _) le 4).trans bound
  exact .inr ⟨z,w,p,a,U,sz,hp,odd.2,big,bp,step,finish⟩

/-- For any target region only the small-prime set and one further
large-prime step need be tested. -/
theorem region_iff (R : ℤ) (hr : 0 < R) (S : V3 → Prop) (hs : Stable R S)
    (x : V3) (hx : Primitive x) (hxs : S x) (P : V3 → Prop) :
    (∃ y, sq3 y = R ∧ P y) ↔ (∃ y, S y ∧ P y) ∨ ∃ y, LargeNeighbor R S y ∧ P y := by
  constructor
  · rintro ⟨y,hy,hp⟩
    rcases fourth_root_cover R hr S hs x hx hxs y hy with inside | outside
    · exact .inl ⟨y,inside,hp⟩
    · exact .inr ⟨y,outside,hp⟩
  · rintro (⟨y,sy,py⟩ | ⟨y,⟨a,b,p,t,U,sa,hp,_,_,_,h,hu⟩,py⟩)
    · exact ⟨y,hs.1 _ sy,py⟩
    · have e := move_norm _ _ _ t hp.pos h
      have f := carries_norm b y 1 (by decide) U (by simpa using hu)
      exact ⟨y,(e.trans f).symm.trans (hs.1 _ sa),py⟩

/-- The smallest set containing the given seed and stable under the
cubic group and prime transitions with fourth power at most R. -/
inductive SmallOrbit (R : ℤ) (x : V3) : V3 → Prop
  | seed : SmallOrbit R x x
  | signed {a b U} : SmallOrbit R x a → Carries a b 1 U → SmallOrbit R x b
  | step {a b} {p : ℕ} {t : ℤ} : SmallOrbit R x a → p.Prime → p%2 = 1 →
      (p:ℤ)^4 ≤ R → Move a b p t → SmallOrbit R x b

theorem orbit_stable (x : V3) (R : ℤ) (hx : sq3 x = R) : Stable R (SmallOrbit R x) := by
  refine ⟨?_,fun _ _ _ h u => .signed h u,fun _ _ _ _ h a b c e => .step h a b c e⟩
  intro y h
  induction h with
  | seed => exact hx
  | @signed a b U _ hu ih =>
    exact (carries_norm a b 1 (by decide) U (by simpa using hu)).symm.trans ih
  | step _ hp _ _ h ih => exact (move_norm _ _ _ _ hp.pos h).symm.trans ih

theorem orbit_le (x : V3) (R : ℤ) (S : V3 → Prop) (hs : Stable R S) (hx : S x)
    (y : V3) (hy : SmallOrbit R x y) : S y := by
  induction hy with
  | seed => exact hx
  | signed _ hu ih => exact hs.2.1 _ _ _ ih hu
  | step _ hp ho hb h ih => exact hs.2.2 _ _ _ _ ih hp ho hb h

def CoveredByOrbit (x : V3) (R : ℤ) (P : V3 → Prop) :=
  (∃ y, SmallOrbit R x y ∧ P y) ∨ ∃ y, LargeNeighbor R (SmallOrbit R x) y ∧ P y

theorem orbit_iff (x : V3) (R : ℤ) (hr : 0 < R) (hx : Primitive x)
    (hn : sq3 x = R) (P : V3 → Prop) :
    (∃ y, sq3 y = R ∧ P y) ↔ CoveredByOrbit x R P :=
  region_iff R hr _ (orbit_stable x R hn) x hx .seed P

end TernaryTransfer.Short

/-!
# Sharpness at the boundary for infinitely many squared radii
-/

namespace TernaryTransfer.Short
open Matrix

theorem pull_rows {x y : V3} {d : ℤ} {M : Mat} (hd : 0 < d) (h : Carries x y d M) :
    ∀ i, row M.transpose i (y 0) (y 1) (y 2) = d * x i := by
  have hxy : M *ᵥ x = d • y :=
    funext fun i => by simpa [row,mulVec,dotProduct,Fin.sum_univ_succ,add_assoc] using h.2 i
  have hback : d • (M.transpose *ᵥ y) = d • (d • x) :=
    by rw [← mulVec_smul, ← hxy, mulVec_mulVec, h.1, smul_mulVec, one_mulVec, sq, mul_smul]
  exact fun i => by
    simpa [row, mulVec, dotProduct, Fin.sum_univ_succ, add_assoc] using
      (mul_left_cancel₀ hd.ne' (congrFun hback i) : (M.transpose *ᵥ y) i = d * x i)

theorem pull_content {x y : V3} {d : ℤ} {M : Mat} (hd : 0 < d) (h : Carries x y d M)
    {m : ℤ} (hm : ∀ i, m ∣ y i) (i : Fin 3) : m ∣ d * x i :=
  (pull_rows hd h i) ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right (hm 0) _) (dvd_mul_of_dvd_right (hm 1) _))
    (dvd_mul_of_dvd_right (hm 2) _)

theorem primitive_avoids {x : V3} (hx : Primitive x) {p : ℕ} (hp : p.Prime) :
    ¬∀ i, (p:ℤ) ∣ x i :=
  let ⟨a,b,c,e⟩ := hx
  fun h => (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one (e ▸
    dvd_add (dvd_add (dvd_mul_of_dvd_left (h 0) a) (dvd_mul_of_dvd_left (h 1) b))
      (dvd_mul_of_dvd_left (h 2) c)))

theorem strict_avoids {x z : V3} (hx : Primitive x) {p : ℕ} (hp : p.Prime)
    (h : SmallOrbit ((p:ℤ)^4 - 1) x z) : ¬∀ i, (p:ℤ) ∣ z i := by
  induction h with
  | seed => exact primitive_avoids hx hp
  | signed _ hc ih =>
    exact fun g => ih fun i => by simpa using pull_content (by decide) hc g i
  | @step a b q t _ hq _ hb hm ih =>
    have hne : p ≠ q := by rintro rfl; omega
    have hn : ¬ (p:ℤ) ∣ (q:ℤ) :=
      fun hd => hne (((Nat.dvd_prime hq).mp (Int.natCast_dvd_natCast.mp hd)).resolve_left hp.ne_one)
    obtain ⟨_,_,_,hc⟩ := (move_iff _ _ _ _ (by exact_mod_cast hq.pos)).mp hm
    exact fun g => ih fun i =>
      ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (pull_content (by exact_mod_cast hq.pos) hc g i)).resolve_left hn

/-- Only steps with prime norm strictly below p are allowed inside the orbit.
An optional last step may use any prime, followed by a signed permutation. -/
def BelowCut (p : ℕ) (x y : V3) : Prop :=
  SmallOrbit ((p:ℤ)^4 - 1) x y ∨
  ∃ (a b : V3) (q : ℕ) (t : ℤ) (U : Mat),
    SmallOrbit ((p:ℤ)^4 - 1) x a ∧ q.Prime ∧ Move a b q t ∧ Carries b y 1 U

/-- Primes below p and at most one final arbitrary prime do not suffice
to reach a target whose coordinates are all divisible by p squared. -/
theorem strict_cut_obstruction {p : ℕ} (hp : p.Prime) {x y : V3} (hx : Primitive x)
    (hy : ∀ i, (p:ℤ)^2 ∣ y i) : ¬BelowCut p x y := by
  rintro (h|⟨a,b,q,t,U,h,hq,hm,hc⟩)
  · exact strict_avoids hx hp h fun i => (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (hy i)
  · have hp2 : ∀ i, (p:ℤ)^2 ∣ b i :=
      fun i => by simpa using pull_content (by decide) hc hy i
    obtain ⟨_,_,_,hca⟩ := (move_iff _ _ _ _ (by exact_mod_cast hq.pos)).mp hm
    refine strict_avoids hx hp h fun i => ?_
    have hmul := pull_content (by exact_mod_cast hq.pos) hca hp2 i
    have e := Nat.prime_iff_prime_int.mp hp
    rcases e.dvd_or_dvd ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hmul) with hdiv|ok
    · have hpq := ((Nat.dvd_prime hq).mp (Int.natCast_dvd_natCast.mp hdiv)).resolve_left hp.ne_one
      exact (mul_dvd_mul_iff_left e.ne_zero).mp (by simpa only [sq,← hpq] using hmul)
    · exact ok

theorem avoid_leg {p a b : ℕ} (hp : p.Prime) (h : a^2+b^2=p) :
    ¬ p ∣ a := by
  intro hd
  have hb : p ∣ b :=
    hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_right (dvd_pow hd (by decide : 2 ≠ 0))).mpr (dvd_of_eq h.symm))
  have hp2 : p^2 ∣ p := (dvd_add (pow_dvd_pow_of_dvd hd 2) (pow_dvd_pow_of_dvd hb 2)).trans (dvd_of_eq h)
  exact hp.not_dvd_one ((mul_dvd_mul_iff_left hp.ne_zero).mp (by simpa [sq] using hp2))

/-- Real and imaginary parts of a fourth power in the Gaussian integers
give a primitive representation of the fourth power of every prime
congruent to one modulo four. -/
theorem primitive_seed_fourth {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) :
    ∃ x : V3, Primitive x ∧ sq3 x = (p:ℤ)^4 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,h⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  have ha := avoid_leg hp h
  have hb := avoid_leg hp ((add_comm _ _).trans h)
  let X : ℤ := (p:ℤ)^2 - 8 * (a:ℤ)^2 * (b:ℤ)^2
  let Y : ℤ := 4 * a * b * ((a:ℤ)^2 - (b:ℤ)^2)
  have hn : X^2 + Y^2 = (p:ℤ)^4 := by unfold X Y; rw [← h]; push_cast; ring
  have h2 : ¬ p ∣ 2 :=
    fun c => hp.ne_one (((Nat.dvd_prime Nat.prime_two).mp c).resolve_right (by omega))
  have h8 : ¬ p ∣ 8 := fun c => h2 (hp.dvd_of_dvd_pow (show p ∣ 2^3 from c))
  have hprod : ¬ p ∣ 8 * a^2 * b^2 :=
    fun c => ((hp.dvd_mul.mp ((hp.dvd_mul.mp c).resolve_right (fun d => hb (hp.dvd_of_dvd_pow d)))).elim
      h8 fun d => ha (hp.dvd_of_dvd_pow d))
  have notX : ¬(p:ℤ) ∣ X := by
    intro hr
    exact hprod (Int.natCast_dvd_natCast.mp (by simpa [X] using
      (Int.dvd_sub (dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)) hr)))
  have hcp : IsCoprime (p:ℤ) X := Int.isCoprime_iff_nat_coprime.mpr
    (by simpa using hp.coprime_iff_not_dvd.mpr (fun d => notX (Int.natCast_dvd.mpr d)))
  obtain ⟨u,v,hu⟩ := (hcp.symm.pow_right : IsCoprime X ((p:ℤ)^4))
  refine ⟨![X,Y,0],⟨u+v*X,v*Y,0,?_⟩,by simpa [sq3] using hn⟩
  change X * (u + v * X) + Y * (v * Y) + 0 * 0 = 1
  linear_combination hu + v * hn

/-- Every integral scalar frame sending a primitive seed into m times
the integer lattice has denominator divisible by m. -/
theorem denominator_content {x y : V3} (hx : Primitive x) {m : ℤ} (hy : ∀ i, m ∣ y i)
    {d : ℤ} {M : Mat} (hd : 0 < d) (h : Carries x y d M) : m ∣ d := by
  obtain ⟨a,b,c,e⟩ := hx
  have hh := pull_content hd h hy
  have f : d * x 0 * a + d * x 1 * b + d * x 2 * c = d := by linear_combination d * e
  exact (dvd_add (dvd_add (dvd_mul_of_dvd_left (hh 0) a) (dvd_mul_of_dvd_left (hh 1) b))
    (dvd_mul_of_dvd_left (hh 2) c)).trans (dvd_of_eq f)

/-- At squared radius p^4, the axial point can be reached using two
steps of norm p, with a common parameter, and a signed permutation. -/
theorem axial_pair {p : ℕ} (hp : p.Prime) (ho : p % 2 = 1)
    {x y : V3} (hx : Primitive x) (hn : sq3 x = (p:ℤ)^4)
    (he : sq3 y = (p:ℤ)^4) (hy : ∀ i, (p:ℤ)^2 ∣ y i) :
    ∃ (t : ℤ) (v z : V3) (U : Mat), Move x v p t ∧ Move v z p t ∧ Carries z y 1 U := by
  have pp : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  obtain ⟨d,hd,hb,hod,t,ht,hq⟩ := root_path x y hx (by rw [hn]; positivity) (hn.trans he.symm)
  obtain ⟨q,hqd,hkill,_⟩ := of_root x hx d hd hod t ht
  obtain ⟨U,hu,hc⟩ := hq q hqd hkill
  have pos : 0 < (d:ℤ) := by omega
  have low := Int.le_of_dvd pos (denominator_content hx hy pos hc)
  have eq : (d:ℤ) = (p:ℤ)^2 := le_antisymm
    (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (sq_nonneg _)
      (by simpa only [hn,← pow_mul] using hb)) low
  obtain ⟨z,hz⟩ := move_exists _ _ _ pos q hqd hkill
  have hm : Move x z d t.val := ⟨q,hqd,hkill,hz⟩
  have hrot := (intertwine_iff _ _ _ _ (hqd.symm ▸ pos)).mp hz
  obtain ⟨v,hv,hvz⟩ := move_factor x z p p t.val hx pp pp (by omega)
    (by simpa only [eq,sq] using hm)
  exact ⟨t.val,v,z,U,hv,hvz,finish_frame _ _ _ _ _ _ pos hu (hqd ▸ hrot) hc⟩

/-- A family witnessing sharpness of both the radius bound and
the fourth-root cutoff, with imprimitive targets. -/
def Extremal (p : ℕ) : Prop :=
  ∃ (x y : V3),
    Primitive x ∧ sq3 x = (p:ℤ)^4 ∧ sq3 y = (p:ℤ)^4 ∧
    y = ![(p:ℤ)^2,0,0] ∧
    (∃ M : Mat, Carries x y ((p:ℤ)^2) M) ∧
    (∀ (d : ℤ) (M : Mat), 0 < d → Carries x y d M → (p:ℤ)^2 ∣ d) ∧
    SmallOrbit ((p:ℤ)^4) x y ∧ ¬BelowCut p x y

theorem sharp_at_prime {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) : Extremal p := by
  obtain ⟨x,hx,hn⟩ := primitive_seed_fourth hp h1
  let y : V3 := ![(p:ℤ)^2,0,0]
  have he : sq3 y = (p:ℤ)^4 := by simp [sq3,y,← pow_mul]
  have hy : ∀ i, (p:ℤ)^2 ∣ y i := by intro i; fin_cases i <;> simp [y]
  have ho : p % 2 = 1 := by omega
  obtain ⟨t,v,z,U,hv,hz,hu⟩ := axial_pair hp ho hx hn he hy
  have pp : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  obtain ⟨d,M,hd,hb,_,hc,_⟩ := short_denominator x y (by rw [hn]; positivity) (hn.trans he.symm)
  have pos : 0 < (d:ℤ) := by omega
  have low := Int.le_of_dvd pos (denominator_content hx hy pos hc)
  have eq : (d:ℤ) = (p:ℤ)^2 := le_antisymm
    (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (sq_nonneg _)
      (by simpa only [hn,← pow_mul] using hb)) low
  exact ⟨x,y,hx,hn,he,rfl,⟨M,eq ▸ hc⟩,fun _ _ hd h => denominator_content hx hy hd h,
    .signed (.step (.step .seed hp ho le_rfl hv) hp ho le_rfl hz) hu,
    strict_cut_obstruction hp hx hy⟩

theorem unbounded_sharp (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p % 4 = 1 ∧ Extremal p := by
  obtain ⟨p,hp,gt,h1⟩ := Nat.exists_prime_gt_modEq_one B (by decide : 4 ≠ 0)
  exact ⟨p,hp,gt,h1,sharp_at_prime hp h1⟩

end TernaryTransfer.Short
