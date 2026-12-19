import Mathlib

open Matrix
open scoped ComplexOrder Matrix

namespace Mitra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem projection_posSemidef {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hP2 : P * P = P) :
    P.PosSemidef := by
  simpa only [hP.eq, hP2] using posSemidef_conjTranspose_mul_self P

theorem complementary_projection_posSemidef {P : Matrix ι ι ℂ} (hP : P.IsHermitian)
    (hP2 : P * P = P) : (1 - P).PosSemidef := by
  apply projection_posSemidef (hP := ?_) (hP2 := ?_)
  · simp [Matrix.IsHermitian, hP.eq]
  · simp only [sub_mul, mul_sub, one_mul, mul_one, hP2]
    abel

theorem exists_noncommuting_projections (p q : ι) (hpq : p ≠ q) :
    ∃ P Q : Matrix ι ι ℂ, P.IsHermitian ∧ P * P = P ∧ Q.IsHermitian ∧ Q * Q = Q ∧
      ¬ Commute P Q := by
  let u : ι → ℂ := Pi.single p 1
  let v : ι → ℂ := Pi.single q 1
  let w := u + v
  let P := Matrix.diagonal u
  let Q := (1 / 2 : ℂ) • vecMulVec w (star w)
  have hw : star w ⬝ᵥ w = 2 := by
    simp [w, u, v, star_add, dotProduct_add, hpq, Ne.symm hpq]
    norm_num
  have hP : P.IsHermitian := by
    unfold P u
    rw [IsHermitian, diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : i = p <;> simp [hi]
  have hP2 : P * P = P := by
    rw [show P = diagonal u from rfl, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i = p <;> simp [u, hi]
  have hQ : Q.IsHermitian := by
    simp [Q, IsHermitian, conjTranspose_smul, conjTranspose_vecMulVec]
  have hQ2 : Q * Q = Q := by
    simp only [Q, smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec, hw, smul_smul]
    rw [vecMulVec_smul, smul_smul]
    norm_num
  refine ⟨P, Q, hP, hP2, hQ, hQ2, ?_⟩
  intro hc
  have h := congrArg (fun A : Matrix ι ι ℂ => A p q) hc.eq
  change (diagonal u * Q) p q = (Q * diagonal u) p q at h
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Q, w, u, v, hpq,
    Ne.symm hpq, Matrix.vecMulVec_apply] at h

noncomputable def sharpBinary (P : Matrix ι ι ℂ) : Fin 2 → Matrix ι ι ℂ :=
  ![P, 1 - P]

noncomputable def flatBinary : Fin 2 → Matrix ι ι ℂ :=
  fun _ => (1 / 2 : ℝ) • (1 : Matrix ι ι ℂ)

theorem sharpBinary_isPOVM {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hP2 : P * P = P) :
    (∀ i, (sharpBinary P i).PosSemidef) ∧ (∑ i, sharpBinary P i) = 1 := by
  constructor
  · intro i
    fin_cases i
    · exact projection_posSemidef hP hP2
    · exact complementary_projection_posSemidef hP hP2
  · rw [Fin.sum_univ_two]
    change P + (1 - P) = 1
    abel

omit [Fintype ι] in
theorem flatBinary_isPOVM :
    (∀ i, (flatBinary (ι := ι) i).PosSemidef) ∧ (∑ i, flatBinary (ι := ι) i) = 1 := by
  constructor
  · intro i
    exact (Matrix.PosSemidef.one : (1 : Matrix ι ι ℂ).PosSemidef).smul (by norm_num : (0 : ℝ) ≤ 1/2)
  · rw [Fin.sum_univ_two]
    change (1 / 2 : ℝ) • (1 : Matrix ι ι ℂ) + (1 / 2 : ℝ) • (1 : Matrix ι ι ℂ) = 1
    rw [← add_smul]
    norm_num

end Mitra
