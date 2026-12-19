import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder

namespace Mitra

variable {inp out ops : Type*} [Fintype inp] [DecidableEq inp]
  [Fintype out] [Fintype ops]

/-- A projection pulled back to another projection intertwines each Kraus operator. -/
theorem projection_pullback_intertwines (K : ops → Matrix out inp ℂ)
    (hK : (∑ j, (K j)ᴴ * K j) = 1)
    {F : Matrix out out ℂ} {P : Matrix inp inp ℂ}
    (hF : F.IsHermitian) (hF2 : F * F = F)
    (hP : P.IsHermitian) (hP2 : P * P = P)
    (hKP : (∑ j, (K j)ᴴ * F * K j) = P) :
    ∀ j, F * K j = K j * P := by
  let D (j : ops) := F * K j - K j * P
  have hexpand (j : ops) :
      (D j)ᴴ * D j =
        ((K j)ᴴ * F * K j) - ((K j)ᴴ * F * K j) * P -
        P * ((K j)ᴴ * F * K j) + P * ((K j)ᴴ * K j) * P := by
    dsimp [D]
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hF.eq, hP.eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F F, hF2]
    abel
  have hsum : (∑ j, (D j)ᴴ * D j) = 0 := by
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Matrix.sum_mul,
      ← Matrix.mul_sum]
    rw [hKP, hK, mul_one, hP2]
    abel
  have hnonneg (j : ops) : 0 ≤ (D j)ᴴ * D j :=
    (posSemidef_conjTranspose_mul_self (D j)).nonneg
  have hzero := (Fintype.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
  intro j
  apply sub_eq_zero.mp
  exact conjTranspose_mul_self_eq_zero.mp (congrFun hzero j)

omit [DecidableEq inp] in
private theorem commute_pullback_of_intertwines
    {F G : Matrix out out ℂ} {P : Matrix inp inp ℂ} {K : Matrix out inp ℂ}
    (hF : F.IsHermitian) (hP : P.IsHermitian)
    (hFG : Commute F G) (hK : F * K = K * P) :
    Commute P (Kᴴ * G * K) := by
  have hK' : P * Kᴴ = Kᴴ * F := by
    simpa only [conjTranspose_mul, hF.eq, hP.eq] using
      (congrArg Matrix.conjTranspose hK).symm
  show P * (Kᴴ * G * K) = (Kᴴ * G * K) * P
  calc
    P * (Kᴴ * G * K) = (P * Kᴴ) * (G * K) := by simp only [Matrix.mul_assoc]
    _ = Kᴴ * ((F * G) * K) := by rw [hK']; simp only [Matrix.mul_assoc]
    _ = Kᴴ * (G * (F * K)) := by rw [hFG.eq, Matrix.mul_assoc G]
    _ = (Kᴴ * G * K) * P := by rw [hK]; simp only [Matrix.mul_assoc]

/-- If a channel preserves a projection on the left output and an effect on the right,
the projection commutes with the effect on the input. -/
theorem broadcast_projections_commute (K : ops → Matrix (inp × inp) inp ℂ)
    (hK : (∑ j, (K j)ᴴ * K j) = 1)
    {P Q : Matrix inp inp ℂ} (hP : P.IsHermitian) (hP2 : P * P = P)
    (hleft : (∑ j, (K j)ᴴ * (P ⊗ₖ (1 : Matrix inp inp ℂ)) * K j) = P)
    (hright : (∑ j, (K j)ᴴ * ((1 : Matrix inp inp ℂ) ⊗ₖ Q) * K j) = Q) :
    Commute P Q := by
  let F := P ⊗ₖ (1 : Matrix inp inp ℂ)
  let G := (1 : Matrix inp inp ℂ) ⊗ₖ Q
  have hF : F.IsHermitian := by
    change Fᴴ = F
    dsimp [F]
    rw [conjTranspose_kronecker, hP.eq, conjTranspose_one]
  have hF2 : F * F = F := by
    dsimp [F]
    rw [← mul_kronecker_mul, hP2, Matrix.mul_one]
  have hFG : Commute F G := by
    show F * G = G * F
    dsimp [F, G]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
  have hIntertwine := projection_pullback_intertwines K hK hF hF2 hP hP2 hleft
  rw [← hright]
  exact Commute.sum_right Finset.univ _ P fun j _ =>
    commute_pullback_of_intertwines hF hP hFG (hIntertwine j)

/-- If a finite instrument preserves a projection, each branch effect commutes with it. -/
theorem instrument_branch_commutes {outcome : Type*} [Fintype outcome]
    (K : outcome → ops → Matrix inp inp ℂ)
    (hK : (∑ x, ∑ j, (K x j)ᴴ * K x j) = 1)
    {Q : Matrix inp inp ℂ} (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (hfix : (∑ x, ∑ j, (K x j)ᴴ * Q * K x j) = Q) (x : outcome) :
    Commute Q (∑ j, (K x j)ᴴ * K x j) := by
  let flatK (p : outcome × ops) := K p.1 p.2
  have hflatK : (∑ p, (flatK p)ᴴ * flatK p) = 1 := by
    rw [Fintype.sum_prod_type]
    exact hK
  have hflatfix : (∑ p, (flatK p)ᴴ * Q * flatK p) = Q := by
    rw [Fintype.sum_prod_type]
    exact hfix
  have hIntertwine := projection_pullback_intertwines flatK hflatK hQ hQ2 hQ hQ2 hflatfix
  exact Commute.sum_right Finset.univ _ Q fun j _ => by
    simpa only [Matrix.mul_one] using
      commute_pullback_of_intertwines hQ hQ (Commute.one_right Q) (hIntertwine (x, j))

end Mitra
