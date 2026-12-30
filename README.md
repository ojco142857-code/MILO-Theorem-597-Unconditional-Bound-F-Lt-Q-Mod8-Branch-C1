# Teorema #597 de MILO (`mejora_F_lt_Q_mod8_c1`) / MILO Theorem #597 (`mejora_F_lt_Q_mod8_c1`)

**Autor / Author:** Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)  
**Fuente original / Source:** `FORMAL_N3/AuditoriaSeccion8_11.lean` (líneas 11–56)  
**Verificación / Verification:** Lean 4.36.0 + Mathlib (`EXIT_CODE = 0`, `0 sorry`, `0 sorryAx`, sin `native_decide`) y SymPy.

---

## Español

### Enunciado del Teorema #597
En la Sección 8.11 del Nivel 3 ($N_3$) para la rama $c = 1$, sean $F, Q, S, s_1 \in \mathbb{Z}$ con $F > 0$, $Q > 0$, $-Q < S < Q$, $s_1^2 = 1$, $F \equiv Q \equiv S \equiv 1 \pmod 8$, $F \mid (Q + 2 s_1 S)$ y $Q + 2 s_1 S \neq 0$. El **Teorema #597 de MILO (`mejora_F_lt_Q_mod8_c1`)** demuestra la desigualdad estricta incondicional:
$$F < Q.$$

### Motores estructurales verificados en Lean 4
1. **`teorema_597_mejora_F_lt_Q_mod8_c1`:** Teorema #597 exacto para ambos signos $s_1 = \pm 1$.
2. **`motor1_exclusion_cocientes_pequenos`:** exclusión de cocientes pequeños en $u \equiv 3 \pmod 8$ ($u \le -5 \lor u \ge 3$) y $u \equiv 7 \pmod 8$ ($u \le -1 \lor u \ge 7$).
3. **`motor2_ventanas_exactas`:** ventanas $-Q < Q \pm 2S < 3Q$ desde $-Q < S < Q$.
4. **`motor3_testigo_admisible_mod8`:** testigo exacto $(F, Q, S, s_1) = (9, 25, 1, 1)$ con $9 \mid 27$ y $9 < 25$.
5. **`motor4_necesidad_congruencia_mod8`:** contraejemplo sin la hipótesis mod $8$: $(F, Q, S, s_1) = (7, 5, 1, 1)$ cumple $7 \mid 7$ pero $F = 7 > 5 = Q$.

### Delimitación honesta del alcance
Certifica incondicionalmente la mejora estricta $F < Q$ módulo $8$ en la Sección 8.11 de $c = 1$. No cierra por sí solo $c = 1$, el Nivel 3 global ni el problema $9/9$ para $\omega(E) \ge 4$.

---

## English

### Statement of Theorem #597
**MILO Theorem #597 (`mejora_F_lt_Q_mod8_c1`)** proves in $\mathbb{Z}$ that $F, Q > 0$, $-Q < S < Q$, $s_1^2 = 1$, $F \equiv Q \equiv S \equiv 1 \pmod 8$, and $F \mid (Q + 2s_1 S) \neq 0$ unconditionally imply $F < Q$, by excluding small quotients modulo $8$.

### Honest Scope
Unconditionally certifies the mod-$8$ strict inequality $F < Q$ of Section 8.11. Does not by itself close $c = 1$, global $N_3$, or the $9/9$ problem for $\omega(E) \ge 4$.
