import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3.R1.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3.R1.H2.R2
-- Credit: @danfoinfo-sketch
-- H3 := ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1_H2_R2.H3 := by
  intro a ha
  have he : Even (2 ^ a) := (Nat.even_pow' (by omega)).2 even_two
  have ho : Odd (2 ^ a + 1) := he.add_one
  refine ⟨Nat.factorization_eq_zero_of_not_dvd ?_, ho⟩
  intro h
  have h1 := Nat.odd_iff.mp ho
  omega

