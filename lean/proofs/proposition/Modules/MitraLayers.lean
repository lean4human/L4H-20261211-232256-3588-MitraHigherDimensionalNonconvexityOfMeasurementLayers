import StateTraceExt
import MitraMidpoint
import MitraEndpoints
import BinaryWitness

open Matrix
open scoped Matrix Kronecker ComplexOrder

namespace Mitra

variable {d : ℕ}
abbrev Op (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Output (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

def IsPOVM (m : ℕ) (A : Fin m → Op d) : Prop :=
  (∀ x, (A x).PosSemidef) ∧ (∑ x, A x) = 1

def IsState (ρ : Op d) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

def IsBroadcastChannel (Λ : Op d → Output d) : Prop :=
  ∃ (k : ℕ) (K : Fin k → Matrix (Fin d × Fin d) (Fin d) ℂ),
    (∑ j, (K j)ᴴ * K j) = 1 ∧ ∀ ρ, Λ ρ = ∑ j, K j * ρ * (K j)ᴴ

def PreservesLeft (Λ : Op d → Output d) (E : Op d) : Prop :=
  ∀ ρ, IsState ρ →
    (Λ ρ * (E ⊗ₖ (1 : Op d))).trace = (ρ * E).trace

def PreservesRight (Λ : Op d → Output d) (E : Op d) : Prop :=
  ∀ ρ, IsState ρ →
    (Λ ρ * ((1 : Op d) ⊗ₖ E)).trace = (ρ * E).trace

def Broadcastable (m n : ℕ) (A : Fin m → Op d) (B : Fin n → Op d) : Prop :=
  ∃ Λ : Op d → Output d, IsBroadcastChannel Λ ∧
    (∀ x, PreservesLeft Λ (A x) ∧ PreservesRight Λ (A x)) ∧
    (∀ y, PreservesLeft Λ (B y) ∧ PreservesRight Λ (B y))

def OneSideBroadcastable (m n : ℕ) (A : Fin m → Op d) (B : Fin n → Op d) : Prop :=
  ∃ Λ : Op d → Output d, IsBroadcastChannel Λ ∧
    (∀ x, PreservesLeft Λ (A x)) ∧ (∀ y, PreservesRight Λ (B y))

def MeasuresWithoutDisturbing (m n : ℕ) (A : Fin m → Op d) (B : Fin n → Op d) : Prop :=
  ∃ (k : ℕ) (K : Fin m → Fin k → Op d),
    let branch := fun (x : Fin m) (ρ : Op d) => ∑ j, K x j * ρ * (K x j)ᴴ
    (∑ x, ∑ j, (K x j)ᴴ * K x j) = 1 ∧
      ∀ ρ, IsState ρ →
        (∀ x, (branch x ρ).trace = (ρ * A x).trace) ∧
        (∀ y, ((∑ x, branch x ρ) * B y).trace = (ρ * B y).trace)

def MutuallyNondisturbing (m n : ℕ) (A : Fin m → Op d) (B : Fin n → Op d) : Prop :=
  MeasuresWithoutDisturbing m n A B ∧ MeasuresWithoutDisturbing n m B A

def Nondisturbing (m n : ℕ) (A : Fin m → Op d) (B : Fin n → Op d) : Prop :=
  MeasuresWithoutDisturbing m n A B ∨ MeasuresWithoutDisturbing n m B A

noncomputable def mix (m : ℕ) (t : ℝ) (A₁ A₂ : Fin m → Op d) (x : Fin m) : Op d :=
  (t : ℂ) • A₁ x + (1 - (t : ℂ)) • A₂ x

def Nonconvex (layer : (m n : ℕ) → (Fin m → Op d) → (Fin n → Op d) → Prop) : Prop :=
  ∃ (m n : ℕ) (A₁ A₂ : Fin m → Op d) (B₁ B₂ : Fin n → Op d) (t : ℝ),
    0 < m ∧ 0 < n ∧ 0 < t ∧ t < 1 ∧
      IsPOVM m A₁ ∧ IsPOVM m A₂ ∧ IsPOVM n B₁ ∧ IsPOVM n B₂ ∧
      layer m n A₁ B₁ ∧ layer m n A₂ B₂ ∧
      ¬ layer m n (mix m t A₁ A₂) (mix n t B₁ B₂)

theorem broadcastable_one_side {m n : ℕ} {A : Fin m → Op d} {B : Fin n → Op d}
    (h : Broadcastable m n A B) : OneSideBroadcastable m n A B := by
  obtain ⟨Λ, hΛ, hA, hB⟩ := h
  exact ⟨Λ, hΛ, fun x => (hA x).1, fun y => (hB y).2⟩

open MitraEndpoints in
theorem broadcast_of_common_diagonal {m n : ℕ} {A : Fin m → Op d} {B : Fin n → Op d}
    {U : Op d} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (a : Fin m → Fin d → ℝ) (b : Fin n → Fin d → ℝ)
    (hA : ∀ x, A x = conj U (diagonal (fun i => (a x i : ℂ))))
    (hB : ∀ y, B y = conj U (diagonal (fun i => (b y i : ℂ)))) :
    Broadcastable m n A B := by
  let Λ (ρ : Op d) := ∑ i, broadcastKraus U i * ρ * (broadcastKraus U i)ᴴ
  refine ⟨Λ, ⟨d, broadcastKraus U, broadcast_kraus_complete hU hU', fun _ => rfl⟩, ?_, ?_⟩
  · intro x
    rw [hA x]
    exact ⟨fun ρ _ => broadcast_trace_left hU hU' _ ρ, fun ρ _ => broadcast_trace_right hU hU' _ ρ⟩
  · intro y
    rw [hB y]
    exact ⟨fun ρ _ => broadcast_trace_left hU hU' _ ρ, fun ρ _ => broadcast_trace_right hU hU' _ ρ⟩

open MitraEndpoints in
theorem measure_of_common_diagonal {m n : ℕ} {A : Fin m → Op d} {B : Fin n → Op d}
    {U : Op d} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (hPOVM : IsPOVM m A)
    (a : Fin m → Fin d → ℝ) (b : Fin n → Fin d → ℝ)
    (hA : ∀ x, A x = conj U (diagonal (fun i => (a x i : ℂ))))
    (hB : ∀ y, B y = conj U (diagonal (fun i => (b y i : ℂ)))) :
    MeasuresWithoutDisturbing m n A B := by
  obtain ⟨ha, htotal⟩ := probabilities_of_conj_diagonal hU a
    (fun x => hA x ▸ hPOVM.1 x) (by simpa only [← hA] using hPOVM.2)
  refine ⟨d, fun x i => measureKraus U (a x i) i,
    measure_kraus_complete hU hU' a ha htotal, fun ρ _ => ⟨?_, ?_⟩⟩
  · intro x
    rw [hA x]
    exact measure_branch_trace hU hU' (a x) (ha x) ρ
  · intro y
    rw [hB y]
    exact measure_preserves_trace hU a ha htotal (fun i => (b y i : ℂ)) ρ

end Mitra
