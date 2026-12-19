import Mathlib

open scoped Matrix Kronecker BigOperators ComplexOrder

namespace MitraEndpoints

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conjugation in a chosen orthonormal basis. -/
def conj (U X : Matrix ι ι ℂ) : Matrix ι ι ℂ := U * X * Uᴴ

lemma conj_one {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) :
    conj U 1 = 1 := by
  simpa [conj] using hU

private lemma sum_conj_single (U : Matrix ι ι ℂ) (a : ι → ℂ) :
    (∑ i, conj U (Matrix.single i i (a i))) = conj U (Matrix.diagonal a) := by
  rw [← Matrix.sum_single_eq_diagonal]
  simp [conj, Finset.mul_sum, Finset.sum_mul]

omit [DecidableEq ι] in
private lemma trace_kraus {κ ο : Type*} [Fintype κ] [Fintype ο]
    (K : κ → Matrix ο ι ℂ) (ρ : Matrix ι ι ℂ) (B : Matrix ο ο ℂ) :
    Matrix.trace ((∑ i, K i * ρ * (K i)ᴴ) * B) =
      Matrix.trace (ρ * (∑ i, (K i)ᴴ * B * K i)) := by
  rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    Matrix.trace (K i * ρ * (K i)ᴴ * B) =
        Matrix.trace (K i * (ρ * ((K i)ᴴ * B))) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

private def copy (i : ι) : Matrix (ι × ι) ι ℂ := Matrix.single (i, i) i 1

/-- The Kraus matrices for measuring a basis and preparing two copies of the observed basis state. -/
def broadcastKraus (U : Matrix ι ι ℂ) (i : ι) :
    Matrix (ι × ι) ι ℂ :=
  (U ⊗ₖ U) * copy i * Uᴴ

private lemma copy_sandwich (i : ι) (X Y : Matrix ι ι ℂ) :
    (copy i)ᴴ * (X ⊗ₖ Y) * copy i = Matrix.single i i (X i i * Y i i) := by
  simp [copy]

private lemma broadcast_adjoint_kronecker (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1)
    (i : ι) (X Y : Matrix ι ι ℂ) :
    (broadcastKraus U i)ᴴ * (conj U X ⊗ₖ conj U Y) * broadcastKraus U i =
      conj U (Matrix.single i i (X i i * Y i i)) := by
  let W : Matrix (ι × ι) (ι × ι) ℂ := U ⊗ₖ U
  have hW : Wᴴ * W = 1 := by
    change (U ⊗ₖ U)ᴴ * (U ⊗ₖ U) = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU,
      Matrix.one_kronecker_one]
  have hXY : conj U X ⊗ₖ conj U Y = conj W (X ⊗ₖ Y) := by
    simp only [conj, W, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [hXY]
  simp only [broadcastKraus, ← show W = U ⊗ₖ U from rfl, conj,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = U * ((copy i)ᴴ * ((Wᴴ * W) * (X ⊗ₖ Y) * (Wᴴ * W)) * copy i) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    _ = U * Matrix.single i i (X i i * Y i i) * Uᴴ := by
      rw [hW, one_mul, mul_one, copy_sandwich]

/-- Completeness of the finite list of broadcasting Kraus matrices. -/
theorem broadcast_kraus_complete {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) :
    (∑ i, (broadcastKraus U i)ᴴ * broadcastKraus U i) = 1 := by
  have h (i : ι) : (broadcastKraus U i)ᴴ * broadcastKraus U i =
      conj U (Matrix.single i i (1 : ℂ)) := by
    simpa [conj_one hU', Matrix.one_kronecker_one] using
      broadcast_adjoint_kronecker U hU i (1 : Matrix ι ι ℂ) 1
  simp only [h, sum_conj_single, Matrix.diagonal_one, conj_one hU']

/-- Every observable diagonal in the copying basis is preserved on the left output. -/
theorem broadcast_trace_left {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (a : ι → ℂ) (ρ : Matrix ι ι ℂ) :
    Matrix.trace ((∑ i, broadcastKraus U i * ρ * (broadcastKraus U i)ᴴ) *
      (conj U (Matrix.diagonal a) ⊗ₖ (1 : Matrix ι ι ℂ))) =
        Matrix.trace (ρ * conj U (Matrix.diagonal a)) := by
  rw [trace_kraus]
  have h (i : ι) :
      (broadcastKraus U i)ᴴ * (conj U (Matrix.diagonal a) ⊗ₖ (1 : Matrix ι ι ℂ)) *
        broadcastKraus U i = conj U (Matrix.single i i (a i)) := by
    simpa [conj_one hU'] using broadcast_adjoint_kronecker U hU i
      (Matrix.diagonal a) (1 : Matrix ι ι ℂ)
  simp only [h, sum_conj_single]

/-- Every observable diagonal in the copying basis is preserved on the right output. -/
theorem broadcast_trace_right {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (a : ι → ℂ) (ρ : Matrix ι ι ℂ) :
    Matrix.trace ((∑ i, broadcastKraus U i * ρ * (broadcastKraus U i)ᴴ) *
      ((1 : Matrix ι ι ℂ) ⊗ₖ conj U (Matrix.diagonal a))) =
        Matrix.trace (ρ * conj U (Matrix.diagonal a)) := by
  rw [trace_kraus]
  have h (i : ι) :
      (broadcastKraus U i)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ conj U (Matrix.diagonal a)) *
        broadcastKraus U i = conj U (Matrix.single i i (a i)) := by
    simpa [conj_one hU'] using broadcast_adjoint_kronecker U hU i
      (1 : Matrix ι ι ℂ) (Matrix.diagonal a)
  simp only [h, sum_conj_single]

private theorem conj_mul {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (X Y : Matrix ι ι ℂ) :
    conj U X * conj U Y = conj U (X * Y) := by
  unfold conj
  calc
    _ = U * X * (Uᴴ * U) * Y * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, mul_one, Matrix.mul_assoc U]

omit [DecidableEq ι] in
private theorem conj_adjoint (U X : Matrix ι ι ℂ) : (conj U X)ᴴ = conj U Xᴴ := by
  simp [conj, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The instrument reads a diagonal measurement outcome and dephases in the same basis. -/
noncomputable def measureKraus (U : Matrix ι ι ℂ) (a : ℝ) (i : ι) : Matrix ι ι ℂ :=
  ((Real.sqrt a : ℝ) : ℂ) • conj U (Matrix.single i i 1)

private theorem measure_sandwich {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1)
    (a : ℝ) (ha : 0 ≤ a) (i : ι) (X : Matrix ι ι ℂ) :
    (measureKraus U a i)ᴴ * conj U X * measureKraus U a i =
      conj U (Matrix.single i i ((a : ℂ) * X i i)) := by
  simp only [measureKraus, Matrix.conjTranspose_smul, conj_adjoint,
    Matrix.conjTranspose_single, star_one, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, conj_mul hU,
    Matrix.single_mul_mul_single, one_mul, mul_one]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha]
  unfold conj
  calc
    _ = U * ((a : ℂ) • Matrix.single i i (X i i)) * Uᴴ := by
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [Matrix.smul_single, smul_eq_mul]

private theorem sum_measure_sandwich {κ : Type*} [Fintype κ] {U : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1)
    (a : κ → ι → ℝ) (ha : ∀ x i, 0 ≤ a x i) (htotal : ∀ i, ∑ x, a x i = 1)
    (X : Matrix ι ι ℂ) :
    (∑ x, ∑ i, (measureKraus U (a x i) i)ᴴ * conj U X * measureKraus U (a x i) i) =
      conj U (Matrix.diagonal (fun i => X i i)) := by
  simp_rw [measure_sandwich hU _ (ha _ _)]
  rw [Finset.sum_comm, ← sum_conj_single]
  apply Finset.sum_congr rfl
  intro i _
  have hinner :
      (∑ x, Matrix.single i i ((a x i : ℂ) * X i i)) = Matrix.single i i (X i i) := by
    ext j k
    by_cases hj : i = j <;> by_cases hk : i = k <;>
      simp [Matrix.sum_apply, Matrix.single_apply, hj, hk, ← Finset.sum_mul,
        ← Complex.ofReal_sum, htotal]
  simp only [conj, ← Finset.sum_mul, ← Finset.mul_sum, hinner]

/-- The instrument is trace preserving after forgetting the outcome. -/
theorem measure_kraus_complete {κ : Type*} [Fintype κ] {U : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (a : κ → ι → ℝ) (ha : ∀ x i, 0 ≤ a x i) (htotal : ∀ i, ∑ x, a x i = 1) :
    (∑ x, ∑ i, (measureKraus U (a x i) i)ᴴ * measureKraus U (a x i) i) = 1 := by
  simpa [conj_one hU', Matrix.diagonal_one] using
    sum_measure_sandwich hU a ha htotal (1 : Matrix ι ι ℂ)

/-- The probability of one branch is the probability of the corresponding effect. -/
theorem measure_branch_trace {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ρ : Matrix ι ι ℂ) :
    Matrix.trace (∑ i, measureKraus U (a i) i * ρ * (measureKraus U (a i) i)ᴴ) =
      Matrix.trace (ρ * conj U (Matrix.diagonal (fun i => (a i : ℂ)))) := by
  have h (i : ι) : (measureKraus U (a i) i)ᴴ * measureKraus U (a i) i =
      conj U (Matrix.single i i (a i : ℂ)) := by
    simpa [conj_one hU'] using
      measure_sandwich hU (a i) (ha i) i (1 : Matrix ι ι ℂ)
  simpa only [mul_one, one_mul, h, sum_conj_single] using
    trace_kraus (fun i => measureKraus U (a i) i) ρ (1 : Matrix ι ι ℂ)

/-- The instrument without its outcome preserves every observable diagonal in the basis. -/
theorem measure_preserves_trace {κ : Type*} [Fintype κ] {U : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1) (a : κ → ι → ℝ) (ha : ∀ x i, 0 ≤ a x i)
    (htotal : ∀ i, ∑ x, a x i = 1) (b : ι → ℂ) (ρ : Matrix ι ι ℂ) :
    Matrix.trace ((∑ x, ∑ i, measureKraus U (a x i) i * ρ * (measureKraus U (a x i) i)ᴴ) *
      conj U (Matrix.diagonal b)) = Matrix.trace (ρ * conj U (Matrix.diagonal b)) := by
  rw [Finset.sum_mul, Matrix.trace_sum]
  simp_rw [trace_kraus]
  rw [← Matrix.trace_sum, ← Finset.mul_sum, sum_measure_sandwich hU a ha htotal]
  simp

/-- A positive diagonal POVM in a unitary basis gives normalized real branch probabilities. -/
theorem probabilities_of_conj_diagonal {κ : Type*} [Fintype κ] {U : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1) (a : κ → ι → ℝ)
    (hpos : ∀ x, (conj U (Matrix.diagonal (fun i => (a x i : ℂ)))).PosSemidef)
    (hsum : ∑ x, conj U (Matrix.diagonal (fun i => (a x i : ℂ))) = 1) :
    (∀ x i, 0 ≤ a x i) ∧ (∀ i, ∑ x, a x i = 1) := by
  have recover (M : Matrix ι ι ℂ) : Uᴴ * conj U M * U = M := by
    calc
      _ = (Uᴴ * U) * M * (Uᴴ * U) := by simp only [conj, Matrix.mul_assoc]
      _ = _ := by simp [hU]
  constructor
  · intro x i
    have hp := (hpos x).conjTranspose_mul_mul_same U
    rw [recover] at hp
    have hi := Complex.nonneg_iff.mp (hp.diag_nonneg (i := i))
    simpa using hi.1
  · intro i
    have h := congrArg (fun M : Matrix ι ι ℂ => Uᴴ * M * U) hsum
    simp only [Finset.mul_sum, Finset.sum_mul, recover, mul_one, hU] at h
    have hi := congrArg (fun M : Matrix ι ι ℂ => M i i) h
    simp only [Matrix.sum_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      ← Complex.ofReal_sum] at hi
    exact_mod_cast hi

end MitraEndpoints
