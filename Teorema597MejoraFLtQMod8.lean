import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Teorema #597 de MILO (`mejora_F_lt_Q_mod8_c1`)
Extracto puro de `FORMAL_N3/AuditoriaSeccion8_11.lean` (líneas 11–56).
-/

namespace CuadradosMagicos3x3.Nivel3

/-- Teorema #597 de MILO (`mejora_F_lt_Q_mod8_c1`): mejora incondicional `F < Q` módulo `8`
    para `F ∣ (Q + 2 * s1 * S)`, válido para ambos signos de `S ∈ (-Q, Q)`. -/
theorem mejora_F_lt_Q_mod8_c1
    (F Q S s1 : ℤ)
    (hFpos : 0 < F)
    (hQpos : 0 < Q)
    (hSlo : -Q < S)
    (hShi : S < Q)
    (hs1 : s1 ^ 2 = 1)
    (hF8 : F % 8 = 1)
    (hQ8 : Q % 8 = 1)
    (hS8 : S % 8 = 1)
    (hdvd : F ∣ Q + 2 * s1 * S)
    (hne : Q + 2 * s1 * S ≠ 0) :
    F < Q := by
  have hs1_cases : s1 = 1 ∨ s1 = -1 := by
    have : (s1 - 1) * (s1 + 1) = 0 := by linarith [hs1]
    rcases mul_eq_zero.mp this with h1 | h2 <;> omega
  rcases hdvd with ⟨u, hu⟩
  rcases hs1_cases with rfl | rfl
  · have hmod : (F * u) % 8 = 3 := by omega
    have hu8 : u % 8 = 3 := by
      have h1 : (F * u) % 8 = ((F % 8) * (u % 8)) % 8 := Int.mul_emod F u 8
      rw [hF8, one_mul, Int.emod_emod] at h1
      omega
    rcases lt_or_gt_of_ne (show u ≠ 0 by intro h0; rw [h0, mul_zero] at hu; exact hne hu) with hneg | hpos
    · have hle : u ≤ -1 := by omega
      have h1 : F * 1 ≤ F * (-u) := mul_le_mul_of_nonneg_left (by omega) (le_of_lt hFpos)
      have h2 : F * (-u) = -(F * u) := by ring
      linarith only [h1, h2, hu, hSlo]
    · have hge : 3 ≤ u := by omega
      have h1 : F * 3 ≤ F * u := mul_le_mul_of_nonneg_left hge (le_of_lt hFpos)
      linarith only [h1, hu, hShi]
  · have hmod : (F * u) % 8 = 7 := by omega
    have hu8 : u % 8 = 7 := by
      have h1 : (F * u) % 8 = ((F % 8) * (u % 8)) % 8 := Int.mul_emod F u 8
      rw [hF8, one_mul, Int.emod_emod] at h1
      omega
    rcases lt_or_gt_of_ne (show u ≠ 0 by intro h0; rw [h0, mul_zero] at hu; exact hne hu) with hneg | hpos
    · have hle : u ≤ -1 := by omega
      have h1 : F * 1 ≤ F * (-u) := mul_le_mul_of_nonneg_left (by omega) (le_of_lt hFpos)
      have h2 : F * (-u) = -(F * u) := by ring
      linarith only [h1, h2, hu, hShi]
    · have hge : 7 ≤ u := by omega
      have h1 : F * 7 ≤ F * u := mul_le_mul_of_nonneg_left hge (le_of_lt hFpos)
      linarith only [h1, hu, hSlo, hQpos]

end CuadradosMagicos3x3.Nivel3
