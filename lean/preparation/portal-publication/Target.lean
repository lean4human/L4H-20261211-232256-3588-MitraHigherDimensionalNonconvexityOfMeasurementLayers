import Mathlib

open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 < d →
    let Op := Matrix (Fin d) (Fin d) ℂ
    let Output := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
    let IsPOVM := fun (m : ℕ) (A : Fin m → Op) =>
      (∀ x, (A x).PosSemidef) ∧ (∑ x, A x) = (1 : Op)
    let IsState := fun (ρ : Op) =>
      ρ.PosSemidef ∧ Matrix.trace ρ = 1
    let IsBroadcastChannel := fun (Λ : Op → Output) =>
      ∃ (k : ℕ) (K : Fin k → Matrix (Fin d × Fin d) (Fin d) ℂ),
        (∑ j, (K j)ᴴ * K j) = (1 : Op) ∧
        ∀ ρ, Λ ρ = ∑ j, K j * ρ * (K j)ᴴ
    let PreservesLeft := fun (Λ : Op → Output) (E : Op) =>
      ∀ ρ, IsState ρ →
        Matrix.trace (Λ ρ * (E ⊗ₖ (1 : Op))) = Matrix.trace (ρ * E)
    let PreservesRight := fun (Λ : Op → Output) (E : Op) =>
      ∀ ρ, IsState ρ →
        Matrix.trace (Λ ρ * ((1 : Op) ⊗ₖ E)) = Matrix.trace (ρ * E)
    let Broadcastable := fun (m n : ℕ) (A : Fin m → Op) (B : Fin n → Op) =>
      ∃ Λ : Op → Output, IsBroadcastChannel Λ ∧
        (∀ x, PreservesLeft Λ (A x) ∧ PreservesRight Λ (A x)) ∧
        (∀ y, PreservesLeft Λ (B y) ∧ PreservesRight Λ (B y))
    let OneSideBroadcastable :=
      fun (m n : ℕ) (A : Fin m → Op) (B : Fin n → Op) =>
        ∃ Λ : Op → Output, IsBroadcastChannel Λ ∧
          (∀ x, PreservesLeft Λ (A x)) ∧ (∀ y, PreservesRight Λ (B y))
    let MeasuresWithoutDisturbing :=
      fun (m n : ℕ) (A : Fin m → Op) (B : Fin n → Op) =>
        ∃ (k : ℕ) (K : Fin m → Fin k → Op),
          let branch := fun (x : Fin m) (ρ : Op) => ∑ j, K x j * ρ * (K x j)ᴴ
          (∑ x, ∑ j, (K x j)ᴴ * K x j) = (1 : Op) ∧
            ∀ ρ, IsState ρ →
              (∀ x, Matrix.trace (branch x ρ) = Matrix.trace (ρ * A x)) ∧
              (∀ y, Matrix.trace ((∑ x, branch x ρ) * B y) = Matrix.trace (ρ * B y))
    let MutuallyNondisturbing := fun (m n : ℕ) (A : Fin m → Op) (B : Fin n → Op) =>
      MeasuresWithoutDisturbing m n A B ∧ MeasuresWithoutDisturbing n m B A
    let Nondisturbing := fun (m n : ℕ) (A : Fin m → Op) (B : Fin n → Op) =>
      MeasuresWithoutDisturbing m n A B ∨ MeasuresWithoutDisturbing n m B A
    let mix := fun (m : ℕ) (t : ℝ) (A₁ A₂ : Fin m → Op) (x : Fin m) =>
      (t : ℂ) • A₁ x + (1 - (t : ℂ)) • A₂ x
    let Nonconvex :=
      fun (layer : (m n : ℕ) → (Fin m → Op) → (Fin n → Op) → Prop) =>
        ∃ (m n : ℕ) (A₁ A₂ : Fin m → Op) (B₁ B₂ : Fin n → Op) (t : ℝ),
          0 < m ∧ 0 < n ∧ 0 < t ∧ t < 1 ∧
            IsPOVM m A₁ ∧ IsPOVM m A₂ ∧ IsPOVM n B₁ ∧ IsPOVM n B₂ ∧
            layer m n A₁ B₁ ∧ layer m n A₂ B₂ ∧
            ¬ layer m n (mix m t A₁ A₂) (mix n t B₁ B₂)
    Nonconvex Broadcastable ∧ Nonconvex OneSideBroadcastable ∧
      Nonconvex MutuallyNondisturbing ∧ Nonconvex Nondisturbing
