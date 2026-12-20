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

def Reduced (d : ℕ) (M : Mat) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ d → ∃ i j, ¬ (p:ℤ) ∣ M i j

end TernaryTransfer.Denominator

namespace TernaryTransfer.Short

open Denominator

abbrev Q4 := Fin 4 → ℤ

def sq4 (q : Q4) := (q 0)^2 + (q 1)^2 + (q 2)^2 + (q 3)^2

def prod4 (x y : Q4) : Q4 :=
  ![x 0*y 0-x 1*y 1-x 2*y 2-x 3*y 3,
    x 0*y 1+x 1*y 0+x 2*y 3-x 3*y 2,
    x 0*y 2+x 2*y 0+x 3*y 1-x 1*y 3,
    x 0*y 3+x 3*y 0+x 1*y 2-x 2*y 1]

def Kills (d : ℤ) (A q : Q4) := ∃ z : Q4, prod4 q A = d • z

abbrev V3 := Fin 3 → ℤ

def sq3 (x : V3) := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

def Carries (x y : V3) (d : ℤ) (M : Mat) : Prop :=
  M.transpose * M = d^2 • (1 : Mat) ∧ ∀ i, row M i (x 0) (x 1) (x 2) = d*y i

def Primitive (x : V3) := ∃ a b c : ℤ, x 0*a + x 1*b + x 2*c = 1

def shift (x : V3) (t : ℤ) : Q4 := ![t,-x 0,-x 1,-x 2]

def Move (x y : V3) (d t : ℤ) : Prop :=
  ∃ q : Q4, sq4 q = d ∧ Kills d (shift x t) q ∧
    prod4 q (shift x t) = prod4 (shift y t) q

inductive PrimePath (x : V3) (t : ℤ) : V3 → ℕ → Prop
  | unit {y} : Move x y 1 t → PrimePath x t y 1
  | next {y z d p} : PrimePath x t y d → Nat.Prime p → p%2 = 1 →
      Move y z p t → PrimePath x t z (d*p)

def Stable (R : ℤ) (S : V3 → Prop) :=
  (∀ x, S x → sq3 x = R) ∧
  (∀ x y U, S x → Carries x y 1 U → S y) ∧
  ∀ x y (p : ℕ) (t : ℤ), S x → p.Prime → p%2 = 1 → (p:ℤ)^4 ≤ R →
    Move x y p t → S y

def LargeNeighbor (R : ℤ) (S : V3 → Prop) (y : V3) :=
  ∃ (x z : V3) (p : ℕ) (t : ℤ) (U : Mat),
    S x ∧ p.Prime ∧ p%2 = 1 ∧ R < (p:ℤ)^4 ∧ (p:ℤ)^2 ≤ R ∧
      Move x z p t ∧ Carries z y 1 U

inductive SmallOrbit (R : ℤ) (x : V3) : V3 → Prop
  | seed : SmallOrbit R x x
  | signed {a b U} : SmallOrbit R x a → Carries a b 1 U → SmallOrbit R x b
  | step {a b} {p : ℕ} {t : ℤ} : SmallOrbit R x a → p.Prime → p%2 = 1 →
      (p:ℤ)^4 ≤ R → Move a b p t → SmallOrbit R x b

def CoveredByOrbit (x : V3) (R : ℤ) (P : V3 → Prop) :=
  (∃ y, SmallOrbit R x y ∧ P y) ∨ ∃ y, LargeNeighbor R (SmallOrbit R x) y ∧ P y

theorem short_denominator (x y : V3) (hn : 0 < sq3 x) (he : sq3 x = sq3 y) :
    ∃ (d : ℕ) (M : Mat), 0 < d ∧ (d:ℤ)^2 ≤ sq3 x ∧ Reduced d M ∧
      Carries x y d M ∧ d%2 = 1 ∧ ∃ t : ZMod d, t^2 = -(sq3 x : ZMod d) := by
  sorry

theorem exact_iff (x : V3) (hx : Primitive x) (d : ℕ) (hp : 0 < d) :
    (∃ M : Mat, Reduced d M ∧ M.transpose * M = (d:ℤ)^2 • (1 : Mat) ∧
      ∀ i, (d:ℤ) ∣ row M i (x 0) (x 1) (x 2)) ↔
      d%2 = 1 ∧ ∃ t : ZMod d, t^2 = -(sq3 x : ZMod d) := by
  sorry

theorem move_factor (x z : V3) (d e t : ℤ) (hx : Primitive x)
    (hd : 0 < d) (he : 0 < e) (ho : d%2 = 1) (h : Move x z (d*e) t) :
    ∃ y, Move x y d t ∧ Move y z e t := by
  sorry

theorem move_commute (x y z : V3) (d e s t : ℤ) (hx : Primitive x)
    (hd : 0 < d) (he : 0 < e) (ho : e%2 = 1) (hc : IsCoprime d e)
    (h : Move x y d s) (g : Move y z e t) :
    ∃ w, Move x w e t ∧ Move w z d s := by
  sorry

theorem prime_path_iff (x y : V3) (hx : Primitive x) (hn : 0 < sq3 x) :
    sq3 x = sq3 y ↔ ∃ (d : ℕ) (t : ℤ) (z : V3) (U : Mat),
      0 < d ∧ (d:ℤ)^2 ≤ sq3 x ∧ (d:ℤ) ∣ t^2 + sq3 x ∧
      PrimePath x t z d ∧ Carries z y 1 U := by
  sorry

theorem fourth_root_cover (R : ℤ) (hr : 0 < R) (S : V3 → Prop) (hs : Stable R S)
    (x : V3) (hx : Primitive x) (hxs : S x) (y : V3) (hy : sq3 y = R) :
    S y ∨ LargeNeighbor R S y := by
  sorry

theorem region_iff (R : ℤ) (hr : 0 < R) (S : V3 → Prop) (hs : Stable R S)
    (x : V3) (hx : Primitive x) (hxs : S x) (P : V3 → Prop) :
    (∃ y, sq3 y = R ∧ P y) ↔ (∃ y, S y ∧ P y) ∨ ∃ y, LargeNeighbor R S y ∧ P y := by
  sorry

theorem orbit_iff (x : V3) (R : ℤ) (hr : 0 < R) (hx : Primitive x)
    (hn : sq3 x = R) (P : V3 → Prop) :
    (∃ y, sq3 y = R ∧ P y) ↔ CoveredByOrbit x R P := by
  sorry

end TernaryTransfer.Short

namespace TernaryTransfer.Short

def BelowCut (p : ℕ) (x y : V3) : Prop :=
  SmallOrbit ((p:ℤ)^4 - 1) x y ∨
  ∃ (a b : V3) (q : ℕ) (t : ℤ) (U : Mat),
    SmallOrbit ((p:ℤ)^4 - 1) x a ∧ q.Prime ∧ Move a b q t ∧ Carries b y 1 U

def Extremal (p : ℕ) : Prop :=
  ∃ (x y : V3),
    Primitive x ∧ sq3 x = (p:ℤ)^4 ∧ sq3 y = (p:ℤ)^4 ∧
    y = ![(p:ℤ)^2,0,0] ∧
    (∃ M : Mat, Carries x y ((p:ℤ)^2) M) ∧
    (∀ (d : ℤ) (M : Mat), 0 < d → Carries x y d M → (p:ℤ)^2 ∣ d) ∧
    SmallOrbit ((p:ℤ)^4) x y ∧ ¬BelowCut p x y

theorem strict_cut_obstruction {p : ℕ} (hp : p.Prime) {x y : V3} (hx : Primitive x)
    (hy : ∀ i, (p:ℤ)^2 ∣ y i) : ¬BelowCut p x y := by
  sorry

theorem axial_pair {p : ℕ} (hp : p.Prime) (ho : p % 2 = 1)
    {x y : V3} (hx : Primitive x) (hn : sq3 x = (p:ℤ)^4)
    (he : sq3 y = (p:ℤ)^4) (hy : ∀ i, (p:ℤ)^2 ∣ y i) :
    ∃ (t : ℤ) (v z : V3) (U : Mat), Move x v p t ∧ Move v z p t ∧ Carries z y 1 U := by
  sorry

theorem sharp_at_prime {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) : Extremal p := by
  sorry

theorem unbounded_sharp (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p % 4 = 1 ∧ Extremal p := by
  sorry

end TernaryTransfer.Short
