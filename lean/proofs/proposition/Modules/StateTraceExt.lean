import Mathlib

open Matrix
open scoped ComplexOrder Matrix

namespace Mitra

variable {ι α κ : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem trace_outer_mul (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    (vecMulVec x (star x) * A).trace = star x ⬝ᵥ (A *ᵥ x) := by
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm x, ← dotProduct_mulVec]

theorem matrix_eq_of_trace_states {A B : Matrix ι ι ℂ}
    (h : ∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef → ρ.trace = 1 →
      (ρ * A).trace = (ρ * B).trace) :
    A = B := by
  have hq (x : ι → ℂ) : star x ⬝ᵥ (A *ᵥ x) = star x ⬝ᵥ (B *ᵥ x) := by
    by_cases hx : x = 0
    · simp [hx]
    have hpos : 0 < star x ⬝ᵥ x := dotProduct_star_self_pos_iff.mpr hx
    let r : ℝ := (star x ⬝ᵥ x).re
    have hr : 0 < r := (RCLike.pos_iff.mp hpos).1
    have he : ((r : ℝ) : ℂ) = star x ⬝ᵥ x := by
      apply Complex.ext
      · simp [r]
      · simpa using (RCLike.pos_iff.mp hpos).2.symm
    let ρ := (r⁻¹ : ℝ) • vecMulVec x (star x)
    have hρ : ρ.PosSemidef := (posSemidef_vecMulVec_self_star x).smul (inv_nonneg.mpr hr.le)
    have htr : ρ.trace = 1 := by
      rw [show ρ = _ from rfl, trace_smul, trace_vecMulVec, dotProduct_comm x, ← he]
      change ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1
      exact_mod_cast inv_mul_cancel₀ hr.ne'
    have hp := h ρ hρ htr
    change (((r⁻¹ : ℝ) • vecMulVec x (star x)) * A).trace =
      (((r⁻¹ : ℝ) • vecMulVec x (star x)) * B).trace at hp
    simp only [smul_mul_assoc, trace_smul, trace_outer_mul] at hp
    apply mul_left_cancel₀ (a := ((r⁻¹ : ℝ) : ℂ)) _ hp
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hr.ne')
  apply (Matrix.toEuclideanLin (n := ι) (m := ι) (𝕜 := ℂ)).injective
  apply (ext_inner_map _ _).1
  intro x
  have e (M : Matrix ι ι ℂ) :
      inner ℂ (Matrix.toEuclideanLin M x) x =
        star (star (WithLp.ofLp x) ⬝ᵥ (M *ᵥ WithLp.ofLp x)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change WithLp.ofLp x ⬝ᵥ star (M *ᵥ WithLp.ofLp x) = _
    rw [dotProduct_comm (WithLp.ofLp x), star_dotProduct]
  rw [e, e, hq]

variable [Fintype α]

omit [DecidableEq ι] in
theorem kraus_expectation_pullback (K : κ → Matrix α ι ℂ) [Fintype κ]
    (ρ : Matrix ι ι ℂ) (T : Matrix α α ℂ) :
    ((∑ j, K j * ρ * (K j)ᴴ) * T).trace =
      (ρ * (∑ j, (K j)ᴴ * T * K j)).trace := by
  rw [Finset.sum_mul, Finset.mul_sum, trace_sum, trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_assoc (K j * ρ) _ _, Matrix.mul_assoc (K j) _ _, trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem kraus_pullback_eq_of_trace_states (K : κ → Matrix α ι ℂ) [Fintype κ]
    (T : Matrix α α ℂ) (P : Matrix ι ι ℂ)
    (h : ∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef → ρ.trace = 1 →
      ((∑ j, K j * ρ * (K j)ᴴ) * T).trace = (ρ * P).trace) :
    (∑ j, (K j)ᴴ * T * K j) = P := by
  apply matrix_eq_of_trace_states
  intro ρ hρ htr
  rw [← kraus_expectation_pullback]
  exact h ρ hρ htr

end Mitra
