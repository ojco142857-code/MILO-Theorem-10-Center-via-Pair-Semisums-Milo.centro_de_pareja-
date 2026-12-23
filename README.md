# Teorema #10 de MILO — Representación del Centro por Semisumas de una Pareja Completa (`Milo.centro_de_pareja`)

**Autor / Author:** Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)  
**Fecha / Date:** 2026-12-22  
**Referencia en el Índice Maestro de MILO:** Teorema `#10` (`Milo.centro_de_pareja`, sección `N1--N2 / Base`, archivo fuente `FORMAL/CentroYCobertura.lean`, líneas 17–23).

---

## Resumen científico (Español)

En el problema abierto de los cuadrados mágicos $3 \times 3$ de nueve cuadrados perfectos estrictamente positivos, distintos y primitivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, ocho sumas mágicas iguales a $3E$), cada una de las cuatro líneas centrales (fila central, columna central, diagonal principal y antidiagonal) impone sobre su par de casillas opuestas $(x^2, y^2)$ la ecuación de simetría central
$$x^2 + y^2 = 2 E.$$
El **Teorema `#10` de MILO** (`Milo.centro_de_pareja`) formaliza el puente algebraico fundacional que transforma toda pareja completa $(x, y)$ en una representación exacta del centro $E$ como suma de dos cuadrados enteros mediante sus semisumas $a = (x+y)/2$ y $b = (x-y)/2$:
$$x + y = 2 a,\quad x - y = 2 b,\quad x^2 + y^2 = 2 E \implies E = a^2 + b^2.$$

Este paquete autocontenido certifica en **Lean 4.36.0 + Mathlib** y en **SymPy 1.14.0** tanto el extracto fiel del Teorema `#10` como sus cinco motores estructurales:
1. **Biyección y existencia automática de semisumas** (`centro_de_pareja_iff`, `paridad_automatica_pareja`): la igualdad $x^2 + y^2 = 2 E$ fuerza la misma paridad en $x$ e $y$ y equivale a $E = a^2 + b^2$ con $x = a+b$, $y = a-b$.
2. **Paso aritmético exacto y no trivialidad** (`paso_progresion_pareja`): toda pareja completa forma una progresión aritmética de tres cuadrados $(y^2, E, x^2)$ de diferencia exacta $d = x^2 - E = E - y^2 = 2 a b$, con $a, b \neq 0$ cuando $x \neq \pm y$.
3. **Obstrucción por primos inertes $p \equiv 3 \pmod 4$** (`obstruccion_primo_3mod4_pareja`): si $p \equiv 3 \pmod 4$ es primo y $p \mid E$, entonces $p \mid a, b, x, y$ y $p^2 \mid E$ (mecanismo base del descenso en $N_1$ y $N_2$).
4. **Inyectividad de representaciones** (`inyectividad_representacion_pareja`): parejas ordenadas distintas $x > y > 0$ producen representaciones distintas $E = a^2 + b^2$ con $a > b > 0$, explicando por qué $7/9$, $8/9$ y $9/9$ requieren al menos $2$, $3$ y $4$ representaciones no triviales distintas de $E = c^2$.
5. **Testigos exactos (AB1 $c = 425$, $c = 221$, $c = 5$) y necesidad de hipótesis** (`testigos_AB1_y_necesidad_10`).

### Delimitación honesta del alcance
El Teorema `#10` y sus motores cierran incondicionalmente la reducción de cada pareja opuesta $x^2 + y^2 = 2 E$ a representaciones $E = a^2 + b^2$, su paso aritmético $2ab$ y el filtro de primos $p \equiv 3 \pmod 4$. Por sí solo no cierra el problema global de $N_3$ ni el problema abierto $9/9$ para centros con $\omega(E) \ge 4$ factores primos congruentes con $1 \pmod 4$.

---

## Scientific Summary (English)

In the open problem of $3 \times 3$ magic squares of nine distinct, primitive, strictly positive integer squares ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, all eight magic sums equal to $3E$), each of the four central lines enforces the central-symmetry equation $x^2 + y^2 = 2 E$ on its opposite pair $(x^2, y^2)$. **Theorem `#10` of MILO** (`Milo.centro_de_pareja`) proves the foundational algebraic reduction turning every complete opposite pair into a sum-of-two-squares representation of the center via its half-sum $a = (x+y)/2$ and half-difference $b = (x-y)/2$:
$$x + y = 2 a,\quad x - y = 2 b,\quad x^2 + y^2 = 2 E \implies E = a^2 + b^2.$$

This self-contained package formally verifies in **Lean 4.36.0 + Mathlib** (zero `sorry`, zero `sorryAx`, no `native_decide`, standard axioms only) and in **SymPy 1.14.0** both the pure theorem and five structural engines: exact equivalence and automatic parity existence (`centro_de_pareja_iff`, `paridad_automatica_pareja`), arithmetic progression step $2ab$ (`paso_progresion_pareja`), $p \equiv 3 \pmod 4$ prime obstruction (`obstruccion_primo_3mod4_pareja`), injectivity of ordered positive pairs into distinct representations $a > b > 0$ (`inyectividad_representacion_pareja`), and exact witnesses including the $7/9$ AB1 square ($c = 425$, $E = 180\,625$) plus hypothesis-necessity counterexamples (`testigos_AB1_y_necesidad_10`).

---

## Contenido del paquete (12 archivos exactos)

| # | Archivo | Descripción |
|---:|---|---|
| 1 | `Articulo_Cientifico_Teorema_10.pdf` | Artículo científico autocontenido (A4, márgenes 2.5 cm, 0 desbordamientos). |
| 2 | `Articulo_Cientifico_Teorema_10.tex` | Fuente LaTeX del artículo científico. |
| 3 | `Demostracion_Completa_Teorema_10.pdf` | Demostración paso a paso completa y autocontenida (A4, márgenes 2.5 cm). |
| 4 | `Demostracion_Completa_Teorema_10.tex` | Fuente LaTeX de la demostración completa. |
| 5 | `README.md` | Documentación científica bilingüe (Español / English). |
| 6 | `Teorema10CentroDePareja.lean` | Extracto puro en Lean 4.36.0 del Teorema `#10` (`Milo.centro_de_pareja`). |
| 7 | `Teorema10CentroDeParejaVerificado.lean` | Objetivo Lake con los 5 motores estructurales y `teorema_10_maestro`. |
| 8 | `VERIFICACION_FINAL_LEAN.txt` | Resumen de certificación formal y auditoría de axiomas. |
| 9 | `verificacion_lean_registro.txt` | Registro completo de salida de Lean 4.36.0 (`EXIT_CODE = 0`). |
| 10 | `lakefile.lean` | Configuración Lake para Lean 4.36.0 + Mathlib. |
| 11 | `lake-manifest.json` | Manifiesto exacto de dependencias (`"name": "Teorema10CentroDePareja"`). |
| 12 | `lean-toolchain` | Versión fijada del compilador (`leanprover/lean4:v4.36.0`). |

## Reproducción local

```bash
lake build
```
