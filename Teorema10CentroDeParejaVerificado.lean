import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Teorema10CentroDePareja

namespace Milo

/-!
# Verificación estructural del Teorema #10 (`Milo.centro_de_pareja`)

Motores certificados:
1. `centro_de_pareja_iff`: equivalencia exacta bajo semisumas `x + y = 2a`, `x - y = 2b`.
2. `paridad_automatica_pareja`: existencia entera automática de `(a, b)` desde `x^2 + y^2 = 2e`.
3. `paso_progresion_pareja`: identidad exacta del paso aritmético `x^2 - e = e - y^2 = 2ab`
   y no trivialidad `a ≠ 0 ∧ b ≠ 0` bajo `x ≠ y ∧ x ≠ -y`.
4. `obstruccion_primo_3mod4_pareja`: todo primo `p ≡ 3 (mod 4)` que divide a `e = a^2 + b^2`
   divide a `a, b, x, y` y su cuadrado `p^2` divide a `e`.
5. `inyectividad_representacion_pareja`: parejas positivas ordenadas distintas producen
   representaciones `(a, b)` con `a > b > 0` distintas.
6. `testigos_AB1_y_necesidad_10`: testigos exactos (AB1 `c = 425`, `c = 221`, mínimo `c = 5`)
   y necesidad de las hipótesis.
7. `teorema_10_maestro`: síntesis unificada.
-/

/-- Motor 1a: Equivalencia exacta de `x^2 + y^2 = 2e` con `e = a^2 + b^2` bajo semisumas. -/
theorem centro_de_pareja_iff (x y a b e : ℤ)
    (ha : x + y = 2 * a) (hb : x - y = 2 * b) :
    x ^ 2 + y ^ 2 = 2 * e ↔ e = a ^ 2 + b ^ 2 := by
  constructor
  · exact centro_de_pareja x y a b e ha hb
  · intro he
    have hx : x = a + b := by linarith
    have hy : y = a - b := by linarith
    rw [hx, hy, he]
    ring

/-- Motor 1b: Toda pareja entera `x^2 + y^2 = 2e` fuerza misma paridad y existencia de semisumas `(a, b)`. -/
theorem paridad_automatica_pareja (x y e : ℤ)
    (he : x ^ 2 + y ^ 2 = 2 * e) :
    ∃ a b : ℤ, x + y = 2 * a ∧ x - y = 2 * b ∧ e = a ^ 2 + b ^ 2 := by
  have hpar : (2 : ℤ) ∣ x + y := by
    have hsq : (2 : ℤ) ∣ (x + y) ^ 2 := by
      refine ⟨e + x * y, ?_⟩
      linarith [show (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * x * y by ring]
    have h2 : ((x + y : ℤ) : ZMod 2) ^ 2 = 0 := by
      have h0 : (((x + y) ^ 2 : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hsq
      simpa using h0
    have h0' : ((x + y : ℤ) : ZMod 2) = 0 := by
      have hfin : ∀ z : ZMod 2, z ^ 2 = 0 → z = 0 := by decide
      exact hfin ((x + y : ℤ) : ZMod 2) h2
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0'
  obtain ⟨a, ha⟩ := hpar
  refine ⟨a, a - y, ha, by linarith, ?_⟩
  exact centro_de_pareja x y a (a - y) e ha (by linarith) he

/-- Motor 2: Identidad del paso de progresión aritmética `x^2 - e = e - y^2 = 2ab` y no trivialidad. -/
theorem paso_progresion_pareja (x y a b e : ℤ)
    (ha : x + y = 2 * a) (hb : x - y = 2 * b)
    (he : x ^ 2 + y ^ 2 = 2 * e) :
    x ^ 2 - e = 2 * a * b ∧ e - y ^ 2 = 2 * a * b ∧
      ((x ≠ y ∧ x ≠ -y) → a ≠ 0 ∧ b ≠ 0) := by
  have heq := centro_de_pareja x y a b e ha hb he
  have hx : x = a + b := by linarith
  have hy : y = a - b := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hx, heq]; ring
  · rw [hy, heq]; ring
  · rintro ⟨hxy, hxny⟩
    constructor
    · intro h0; exact hxny (by linarith)
    · intro h0; exact hxy (by linarith)

/-- Motor 3: Obstrucción por primos `p ≡ 3 (mod 4)`: si `p ∣ e`, entonces `p ∣ a, b, x, y` y `p^2 ∣ e`. -/
theorem obstruccion_primo_3mod4_pareja {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (x y a b e : ℤ)
    (ha : x + y = 2 * a) (hb : x - y = 2 * b)
    (he : x ^ 2 + y ^ 2 = 2 * e)
    (hpe : (p : ℤ) ∣ e) :
    (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ^ 2 ∣ e := by
  have heq := centro_de_pareja x y a b e ha hb he
  have hsum : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
    have h0 : ((a ^ 2 + b ^ 2 : ℤ) : ZMod p) = 0 := by
      rw [← heq]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd e p).mpr hpe
    simpa using h0
  have hab : (a : ZMod p) ^ 2 = -((b : ZMod p) ^ 2) := by
    calc (a : ZMod p) ^ 2 = ((a : ZMod p) ^ 2 + (b : ZMod p) ^ 2) - (b : ZMod p) ^ 2 := by ring
      _ = -((b : ZMod p) ^ 2) := by rw [hsum, zero_sub]
  have ha0 : (a : ZMod p) = 0 := by
    by_contra hne
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq hne hab) hp
  have hb0 : (b : ZMod p) = 0 := by
    by_contra hne
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hne hab) hp
  have hpa : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
  have hpb : (p : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0
  have hx : x = a + b := by linarith
  have hy : y = a - b := by linarith
  refine ⟨hpa, hpb, ?_, ?_, ?_⟩
  · rw [hx]; exact dvd_add hpa hpb
  · rw [hy]; exact dvd_sub hpa hpb
  · obtain ⟨u, rfl⟩ := hpa
    obtain ⟨v, rfl⟩ := hpb
    refine ⟨u ^ 2 + v ^ 2, ?_⟩
    rw [heq]; ring

/-- Motor 4: Las parejas positivas ordenadas `x > y > 0` inducen representaciones `(a, b)`
    con `a > b > 0` de manera inyectiva. -/
theorem inyectividad_representacion_pareja (x1 y1 a1 b1 x2 y2 a2 b2 : ℤ)
    (h1a : x1 + y1 = 2 * a1) (h1b : x1 - y1 = 2 * b1)
    (h2a : x2 + y2 = 2 * a2) (h2b : x2 - y2 = 2 * b2) :
    ((y1 > 0 ∧ x1 > y1) → a1 > b1 ∧ b1 > 0) ∧
    ((a1 = a2 ∧ b1 = b2) → x1 = x2 ∧ y1 = y2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hy, hxy⟩; constructor <;> linarith
  · rintro ⟨ha, hb⟩; constructor <;> linarith

/-- Motor 5: Testigos exactos (AB1 `c = 425`, `c = 221`, mínimo `c = 5`) y necesidad de hipótesis. -/
theorem testigos_AB1_y_necesidad_10 :
    -- AB1 antidiagonal (565, 205), c = 425
    ((565 : ℤ) ^ 2 + 205 ^ 2 = 2 * 425 ^ 2 ∧ (425 : ℤ) ^ 2 = 385 ^ 2 + 180 ^ 2 ∧
      (565 : ℤ) ^ 2 - 425 ^ 2 = 2 * 385 * 180) ∧
    -- AB1 columna central (527, 289), c = 425
    ((527 : ℤ) ^ 2 + 289 ^ 2 = 2 * 425 ^ 2 ∧ (425 : ℤ) ^ 2 = 408 ^ 2 + 119 ^ 2 ∧
      (527 : ℤ) ^ 2 - 425 ^ 2 = 2 * 408 * 119) ∧
    -- Centro 221: pareja (289, 119)
    ((289 : ℤ) ^ 2 + 119 ^ 2 = 2 * 221 ^ 2 ∧ (221 : ℤ) ^ 2 = 204 ^ 2 + 85 ^ 2) ∧
    -- Testigo mínimo (7, 1), c = 5
    ((7 : ℤ) ^ 2 + 1 ^ 2 = 2 * 5 ^ 2 ∧ (5 : ℤ) ^ 2 = 4 ^ 2 + 3 ^ 2) ∧
    -- Necesidad: si falla x^2 + y^2 = 2e, la conclusión e = a^2 + b^2 puede fallar
    ((5 : ℤ) + 1 = 2 * 3 ∧ (5 : ℤ) - 1 = 2 * 2 ∧ (5 : ℤ) ^ 2 + 1 ^ 2 ≠ 2 * 12 ∧ (12 : ℤ) ≠ 3 ^ 2 + 2 ^ 2) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Teorema Maestro unificado del paquete del Teorema #10 (`Milo.centro_de_pareja`). -/
theorem teorema_10_maestro (x y a b e : ℤ)
    (ha : x + y = 2 * a) (hb : x - y = 2 * b)
    (he : x ^ 2 + y ^ 2 = 2 * e) :
    e = a ^ 2 + b ^ 2 ∧ x ^ 2 - e = 2 * a * b ∧ e - y ^ 2 = 2 * a * b ∧
      ((y > 0 ∧ x > y) → a > b ∧ b > 0) := by
  have h1 := centro_de_pareja x y a b e ha hb he
  have h2 := paso_progresion_pareja x y a b e ha hb he
  have h3 := (inyectividad_representacion_pareja x y a b x y a b ha hb ha hb).1
  exact ⟨h1, h2.1, h2.2.1, h3⟩

#print axioms centro_de_pareja
#print axioms centro_de_pareja_iff
#print axioms paridad_automatica_pareja
#print axioms paso_progresion_pareja
#print axioms obstruccion_primo_3mod4_pareja
#print axioms inyectividad_representacion_pareja
#print axioms testigos_AB1_y_necesidad_10
#print axioms teorema_10_maestro

end Milo
