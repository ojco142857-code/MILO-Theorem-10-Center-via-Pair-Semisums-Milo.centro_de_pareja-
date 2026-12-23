import Lake
open Lake DSL

package «Teorema10CentroDePareja» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema10CentroDePareja» where
  roots := #[`Teorema10CentroDePareja, `Teorema10CentroDeParejaVerificado]
