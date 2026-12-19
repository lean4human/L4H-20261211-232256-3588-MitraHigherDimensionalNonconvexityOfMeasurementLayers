import Target
import MitraObstructions
import MitraDiagonalBinary

open Matrix Mitra
open scoped Matrix Kronecker ComplexOrder

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd
  change Nonconvex (Broadcastable (d := d)) ∧ Nonconvex (OneSideBroadcastable (d := d)) ∧
    Nonconvex (MutuallyNondisturbing (d := d)) ∧ Nonconvex (Nondisturbing (d := d))
  let p : Fin d := ⟨0, by omega⟩
  let q : Fin d := ⟨1, by omega⟩
  have hpq : p ≠ q := fun e => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val e)
  obtain ⟨P, Q, hP, hP2, hQ, hQ2, hn⟩ := exists_noncommuting_projections p q hpq
  obtain ⟨U, hU, hU', a, b, hA1, hB1⟩ := exists_common_diagonal_for_sharp_flat P hP
  obtain ⟨V, hV, hV', c, e, hB2, hA2⟩ := exists_common_diagonal_for_sharp_flat Q hQ
  have hAp : IsPOVM 2 (sharpBinary P) := sharpBinary_isPOVM hP hP2
  have hBq : IsPOVM 2 (sharpBinary Q) := sharpBinary_isPOVM hQ hQ2
  have hpovm : IsPOVM 2 (flatBinary (ι := Fin d)) := flatBinary_isPOVM
  have hbr1 := broadcast_of_common_diagonal hU hU' a b hA1 hB1
  have hbr2 := broadcast_of_common_diagonal hV hV' e c hA2 hB2
  have hnm1 : MutuallyNondisturbing 2 2 (sharpBinary P) flatBinary :=
    ⟨measure_of_common_diagonal hU hU' hAp a b hA1 hB1,
     measure_of_common_diagonal hU hU' hpovm b a hB1 hA1⟩
  have hnm2 : MutuallyNondisturbing 2 2 flatBinary (sharpBinary Q) :=
    ⟨measure_of_common_diagonal hV hV' hpovm e c hA2 hB2,
     measure_of_common_diagonal hV hV' hBq c e hB2 hA2⟩
  let A := mix 2 (1/2) (sharpBinary P) (flatBinary (ι := Fin d))
  let B := mix 2 (1/2) (flatBinary (ι := Fin d)) (sharpBinary Q)
  have hno : ¬ OneSideBroadcastable 2 2 A B := no_one_side_middle hP hP2 hn
  have hmedAB : ¬ MeasuresWithoutDisturbing 2 2 A B := by
    intro h
    exact hn (commute_of_instrument_affine hQ hQ2 (first_mix_sharp_flat P)
      (first_mix_flat_sharp Q) h).symm
  have hmedBA : ¬ MeasuresWithoutDisturbing 2 2 B A := by
    intro h
    exact hn (commute_of_instrument_affine hP hP2 (first_mix_flat_sharp Q)
      (first_mix_sharp_flat P) h)
  have hcommon (layer : (m n : ℕ) → (Fin m → Op d) → (Fin n → Op d) → Prop)
      (h1 : layer 2 2 (sharpBinary P) flatBinary) (h2 : layer 2 2 flatBinary (sharpBinary Q))
      (h3 : ¬ layer 2 2 A B) : Nonconvex layer := by
    exact ⟨2, 2, sharpBinary P, flatBinary, flatBinary, sharpBinary Q, 1/2,
      by norm_num, by norm_num, by norm_num, by norm_num, hAp, hpovm, hpovm, hBq, h1, h2, h3⟩
  exact ⟨hcommon _ hbr1 hbr2 (fun h => hno (broadcastable_one_side h)),
    hcommon _ (broadcastable_one_side hbr1) (broadcastable_one_side hbr2) hno,
    hcommon _ hnm1 hnm2 (fun h => hmedAB h.1),
    hcommon _ (Or.inl hnm1.1) (Or.inl hnm2.1) (fun h => h.elim hmedAB hmedBA)⟩
