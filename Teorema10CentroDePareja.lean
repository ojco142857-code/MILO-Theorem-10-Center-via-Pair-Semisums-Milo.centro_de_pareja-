import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Milo

/-- Teorema #10 del Índice Maestro de MILO (`FORMAL/CentroYCobertura.lean`, L17–L23):
    Una pareja completa representa el centro como suma de los cuadrados de las semisumas. -/
theorem centro_de_pareja (x y a b e : ℤ)
    (ha : x + y = 2 * a) (hb : x - y = 2 * b)
    (he : x ^ 2 + y ^ 2 = 2 * e) : e = a ^ 2 + b ^ 2 := by
  have h : (x + y) ^ 2 + (x - y) ^ 2 = 2 * (x ^ 2 + y ^ 2) := by
    ring
  rw [ha, hb, he] at h
  nlinarith only [h]

#print axioms centro_de_pareja

end Milo
