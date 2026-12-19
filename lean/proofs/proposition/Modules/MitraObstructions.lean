import MitraLayers

open Matrix
open scoped Matrix Kronecker ComplexOrder

namespace Mitra

variable {d : ℕ}

noncomputable def halfOffset {α : Type*} [DecidableEq α] (P : Matrix α α ℂ) :
    Matrix α α ℂ := (1 / 2 : ℂ) • P + (1 / 4 : ℂ) • 1

theorem first_mix_sharp_flat (P : Op d) :
    mix 2 (1 / 2) (sharpBinary P) (flatBinary (ι := Fin d)) 0 = halfOffset P := by
  unfold mix flatBinary halfOffset
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  change (↑(1 / 2 : ℝ) : ℂ) • P + _ = _
  norm_num

theorem first_mix_flat_sharp (P : Op d) :
    mix 2 (1 / 2) (flatBinary (ι := Fin d)) (sharpBinary P) 0 = halfOffset P := by
  unfold mix flatBinary halfOffset
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, add_comm]
  change (1 - (↑(1 / 2 : ℝ) : ℂ)) • P + _ = _
  norm_num

private theorem halfOffset_left (P : Op d) :
    halfOffset P ⊗ₖ (1 : Op d) = halfOffset (P ⊗ₖ (1 : Op d)) := by
  simp [halfOffset, add_kronecker, smul_kronecker]

private theorem halfOffset_right (P : Op d) :
    (1 : Op d) ⊗ₖ halfOffset P = halfOffset ((1 : Op d) ⊗ₖ P) := by
  simp [halfOffset, kronecker_add, kronecker_smul]

private theorem cancel_halfOffset_eq {α : Type*} [DecidableEq α] {F P : Matrix α α ℂ}
    (h : halfOffset F = halfOffset P) : F = P := by
  unfold halfOffset at h
  exact (smul_right_injective _ (show (1 / 2 : ℂ) ≠ 0 by norm_num)) (add_right_cancel h)

theorem pullback_of_halfOffset {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ]
    (K : κ → Matrix α (Fin d) ℂ) (hK : (∑ j, (K j)ᴴ * K j) = 1)
    (F : Matrix α α ℂ) (P : Op d)
    (h : (∑ j, (K j)ᴴ * halfOffset F * K j) = halfOffset P) :
    (∑ j, (K j)ᴴ * F * K j) = P := by
  apply cancel_halfOffset_eq
  simpa only [halfOffset, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Finset.sum_add_distrib, ← Finset.smul_sum, hK] using h

theorem no_one_side_middle {P Q : Op d} (hP : P.IsHermitian) (hP2 : P * P = P)
    (hn : ¬ Commute P Q) :
    ¬ OneSideBroadcastable 2 2 (mix 2 (1/2) (sharpBinary P) flatBinary)
      (mix 2 (1/2) flatBinary (sharpBinary Q)) := by
  rintro ⟨Λ, ⟨k, K, hK, hΛ⟩, hA, hB⟩
  have hleft : (∑ j, (K j)ᴴ * halfOffset (P ⊗ₖ (1 : Op d)) * K j) = halfOffset P := by
    apply kraus_pullback_eq_of_trace_states
    intro ρ hρ htr
    have e := hA 0 ρ ⟨hρ, htr⟩
    rw [first_mix_sharp_flat, halfOffset_left, hΛ] at e
    exact e
  have hright : (∑ j, (K j)ᴴ * halfOffset ((1 : Op d) ⊗ₖ Q) * K j) = halfOffset Q := by
    apply kraus_pullback_eq_of_trace_states
    intro ρ hρ htr
    have e := hB 0 ρ ⟨hρ, htr⟩
    rw [first_mix_flat_sharp, halfOffset_right, hΛ] at e
    exact e
  apply hn
  exact broadcast_projections_commute K hK hP hP2
    (pullback_of_halfOffset K hK _ P hleft) (pullback_of_halfOffset K hK _ Q hright)

private theorem factors_commute_of_halfOffset_commutes {P Q : Op d}
    (h : Commute Q (halfOffset P)) : Commute Q P := by
  have e := h.eq
  simp only [halfOffset, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one] at e
  exact (smul_right_injective _ (show (1 / 2 : ℂ) ≠ 0 by norm_num)) (add_right_cancel e)

theorem commute_of_instrument_affine {A B : Fin 2 → Op d}
    {P Q : Op d} (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (hA : A 0 = halfOffset P) (hB : B 0 = halfOffset Q)
    (h : MeasuresWithoutDisturbing 2 2 A B) : Commute Q P := by
  obtain ⟨k, K, hK, htrace⟩ := h
  let L (p : Fin 2 × Fin k) := K p.1 p.2
  have hfix : (∑ x, ∑ j, (K x j)ᴴ * Q * K x j) = Q := by
    have hflatK : (∑ p, (L p)ᴴ * L p) = 1 := by
      simpa only [Fintype.sum_prod_type, L] using hK
    have e : (∑ p, (L p)ᴴ * halfOffset Q * L p) = halfOffset Q := by
      apply kraus_pullback_eq_of_trace_states
      intro ρ hρ htr
      have t := (htrace ρ ⟨hρ, htr⟩).2 0
      rw [hB] at t
      simpa only [Fintype.sum_prod_type, L] using t
    have e' := pullback_of_halfOffset L hflatK Q Q e
    simpa only [Fintype.sum_prod_type, L] using e'
  have hbranch : (∑ j, (K 0 j)ᴴ * K 0 j) = A 0 := by
    have e : (∑ j, (K 0 j)ᴴ * (1 : Op d) * K 0 j) = A 0 := by
      apply kraus_pullback_eq_of_trace_states
      intro ρ hρ htr
      simpa only [mul_one] using (htrace ρ ⟨hρ, htr⟩).1 0
    simpa only [mul_one] using e
  apply factors_commute_of_halfOffset_commutes
  have hf := instrument_branch_commutes K hK hQ hQ2 hfix 0
  rwa [hbranch, hA] at hf

end Mitra
