import BinaryWitness
import MitraEndpoints

open scoped Matrix

namespace Mitra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sharp binary measurement and the flat binary measurement share a basis of real diagonal
effects whenever the sharp effect is Hermitian. -/
theorem exists_common_diagonal_for_sharp_flat (P : Matrix ι ι ℂ) (hP : P.IsHermitian) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∃ a b : Fin 2 → ι → ℝ,
        (∀ x, sharpBinary P x =
          MitraEndpoints.conj U (Matrix.diagonal (fun i => (a x i : ℂ)))) ∧
        (∀ x, flatBinary x =
          MitraEndpoints.conj U (Matrix.diagonal (fun i => (b x i : ℂ)))) := by
  let U : Matrix ι ι ℂ := hP.eigenvectorUnitary
  have hU : Uᴴ * U = 1 :=
    Unitary.star_mul_self_of_mem hP.eigenvectorUnitary.property
  have hU' : U * Uᴴ = 1 :=
    Unitary.mul_star_self_of_mem hP.eigenvectorUnitary.property
  have hone : MitraEndpoints.conj U 1 = 1 := MitraEndpoints.conj_one hU'
  have hspectral : P =
      MitraEndpoints.conj U (Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ))) := by
    have hcoe : (RCLike.ofReal ∘ hP.eigenvalues : ι → ℂ) =
        fun i => (hP.eigenvalues i : ℂ) := by
      funext i
      rw [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    have h := hP.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, hcoe] at h
    exact h
  have hcomplement :
      Matrix.diagonal (fun i => ((1 - hP.eigenvalues i : ℝ) : ℂ)) =
        1 - Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  refine ⟨U, hU, hU', ![hP.eigenvalues, fun i => 1 - hP.eigenvalues i],
    fun _ _ => 1 / 2, ?_, ?_⟩
  · intro x
    fin_cases x
    · exact hspectral
    · change 1 - P = MitraEndpoints.conj U
        (Matrix.diagonal (fun i => ((1 - hP.eigenvalues i : ℝ) : ℂ)))
      rw [hcomplement]
      calc
        1 - P = MitraEndpoints.conj U 1 -
            MitraEndpoints.conj U (Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ))) := by
          rw [hone, ← hspectral]
        _ = _ := by simp only [MitraEndpoints.conj, mul_sub, sub_mul]
  · intro x
    change (1 / 2 : ℝ) • (1 : Matrix ι ι ℂ) =
      MitraEndpoints.conj U (Matrix.diagonal (fun _ => ((1 / 2 : ℝ) : ℂ)))
    have hdiag : Matrix.diagonal (fun _ : ι => ((1 / 2 : ℝ) : ℂ)) =
        (1 / 2 : ℝ) • (1 : Matrix ι ι ℂ) := by
      ext i j
      rw [Matrix.smul_apply]
      by_cases hij : i = j <;>
        simp [Matrix.one_apply, hij, Algebra.smul_def]
    rw [hdiag]
    calc
      _ = (1 / 2 : ℝ) • MitraEndpoints.conj U 1 := by rw [hone]
      _ = _ := by simp only [MitraEndpoints.conj, smul_mul_assoc, mul_smul_comm]

end Mitra
