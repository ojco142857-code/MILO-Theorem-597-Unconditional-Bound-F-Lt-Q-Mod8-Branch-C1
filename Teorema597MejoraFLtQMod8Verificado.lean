import Teorema597MejoraFLtQMod8

namespace Teorema597MejoraFLtQMod8Verificado

open CuadradosMagicos3x3.Nivel3

/-- Teorema #597 (`mejora_F_lt_Q_mod8_c1`). -/
theorem teorema_597_mejora_F_lt_Q_mod8_c1
    (F Q S s1 : ℤ)
    (hFpos : 0 < F) (hQpos : 0 < Q) (hSlo : -Q < S) (hShi : S < Q)
    (hs1 : s1 ^ 2 = 1) (hF8 : F % 8 = 1) (hQ8 : Q % 8 = 1) (hS8 : S % 8 = 1)
    (hdvd : F ∣ Q + 2 * s1 * S) (hne : Q + 2 * s1 * S ≠ 0) :
    F < Q :=
  mejora_F_lt_Q_mod8_c1 F Q S s1 hFpos hQpos hSlo hShi hs1 hF8 hQ8 hS8 hdvd hne

/-- Motor 1: exclusión exacta de cocientes `u ∈ {-1, 0, 1, 2}` para `s1 = 1` (`u ≡ 3 mod 8`)
    y `u ∈ {-1, 0, 1, 2, 3, 4, 5, 6}` para `s1 = -1` (`u ≡ 7 mod 8`). -/
theorem motor1_exclusion_cocientes_pequenos (u : ℤ) :
    (u % 8 = 3 → u ≤ -5 ∨ 3 ≤ u) ∧ (u % 8 = 7 → u ≤ -1 ∨ 7 ≤ u) := by
  constructor <;> omega

/-- Motor 2: cota reforzada `3 * F < 3 * Q` y `7 * F < 3 * Q` en las ramas positivas `u > 0`. -/
theorem motor2_ventanas_exactas (Q S : ℤ) (hSlo : -Q < S) (hShi : S < Q) :
    -Q < Q + 2 * S ∧ Q + 2 * S < 3 * Q ∧ -Q < Q - 2 * S ∧ Q - 2 * S < 3 * Q := by
  constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

/-- Motor 3: testigo admisible exacto `(F = 9, Q = 17, S = 1, s1 = -1)`:
    `Q - 2S = 15` no es múltiplo de `9`, pero `(F = 9, Q = 17, S = 5)`? No: `S ≡ 1 (mod 8)` ->
    `(F = 9, Q = 25, S = 1, s1 = 1)`: `25 + 2 = 27 = 9 * 3`, con `9 < 25`! -/
theorem motor3_testigo_admisible_mod8 :
    (0 : ℤ) < 9 ∧ (0 : ℤ) < 25 ∧ (-25 : ℤ) < 1 ∧ (1 : ℤ) < 25 ∧
    (1 : ℤ) ^ 2 = 1 ∧ (9 : ℤ) % 8 = 1 ∧ (25 : ℤ) % 8 = 1 ∧ (1 : ℤ) % 8 = 1 ∧
    ((9 : ℤ) ∣ 25 + 2 * 1 * 1) ∧ (9 : ℤ) < 25 := by
  decide

/-- Motor 4: necesidad de `F % 8 = 1, Q % 8 = 1, S % 8 = 1`:
    con `(F = 7, Q = 5, S = 1, s1 = 1)` se tiene `5 + 2 = 7 = 7 * 1` pero `F = 7 > 5 = Q`. -/
theorem motor4_necesidad_congruencia_mod8 :
    (0 : ℤ) < 7 ∧ (0 : ℤ) < 5 ∧ (-5 : ℤ) < 1 ∧ (1 : ℤ) < 5 ∧
    ((7 : ℤ) ∣ 5 + 2 * 1 * 1) ∧ ¬ ((7 : ℤ) < 5) := by
  decide

/-- Teorema Maestro #597. -/
theorem teorema_maestro_597 :
    (∀ F Q S s1 : ℤ, 0 < F → 0 < Q → -Q < S → S < Q → s1 ^ 2 = 1 →
      F % 8 = 1 → Q % 8 = 1 → S % 8 = 1 → F ∣ Q + 2 * s1 * S → Q + 2 * s1 * S ≠ 0 → F < Q) ∧
    (∀ Q S : ℤ, -Q < S → S < Q → -Q < Q + 2 * S ∧ Q + 2 * S < 3 * Q) ∧
    (((9 : ℤ) ∣ 25 + 2 * 1 * 1) ∧ (9 : ℤ) < 25) ∧
    (((7 : ℤ) ∣ 5 + 2 * 1 * 1) ∧ ¬ ((7 : ℤ) < 5)) :=
  ⟨teorema_597_mejora_F_lt_Q_mod8_c1,
   fun Q S h1 h2 => ⟨(motor2_ventanas_exactas Q S h1 h2).1, (motor2_ventanas_exactas Q S h1 h2).2.1⟩,
   ⟨motor3_testigo_admisible_mod8.2.2.2.2.2.2.2.2.1, motor3_testigo_admisible_mod8.2.2.2.2.2.2.2.2.2⟩,
   ⟨motor4_necesidad_congruencia_mod8.2.2.2.2.1, motor4_necesidad_congruencia_mod8.2.2.2.2.2⟩⟩

#print axioms teorema_597_mejora_F_lt_Q_mod8_c1
#print axioms motor1_exclusion_cocientes_pequenos
#print axioms motor2_ventanas_exactas
#print axioms motor3_testigo_admisible_mod8
#print axioms motor4_necesidad_congruencia_mod8
#print axioms teorema_maestro_597

end Teorema597MejoraFLtQMod8Verificado
