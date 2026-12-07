/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.SplitAlongHypersurface

/-!
# SGA 4 XV 3.2, 3.3: algebras that split along a hypersurface

Let `B` be a noetherian normal domain, and `t` an element of its radical such that `B/t` is a domain. Let `E` be a finite normal
domain over `B`, of degree `n`, étale in codimension one. Suppose that there are `n` different maps `E → B/t`, and that
`E` is étale over `B` near the hypersurface `t = 0`, outside a part of depth two. Then `E` is étale over `B`.

SGA proves this with the completion of `B` and the "local Lefschetz theory" of SGA 2 X. Here is a shorter proof. Let `C` be the completion
of `B` for the powers of `t`. Each map `E → B/t` lifts to a map `E → C`: where `E` is étale there is exactly one lift, and the
rest does not matter, since `B/t` has depth two there. So we get `n` different maps `E → C`. The trace of `E` is their sum, and the trace
form of `E` is perfect, since `E` is étale in codimension one. It follows that `C ⊗ E = C^n`.

There is no hypothesis "excellent".
-/

namespace SGA.SGA4.ExposeXV

/-- XV 3.2: see `SplitAlongHypersurface.etale_of_split_along_normal`, with the differences from SGA. -/
alias etale_of_split_along_normal := SplitAlongHypersurface.etale_of_split_along_normal

/-- A form of XV 3.3: see `SplitAlongHypersurface.etale_of_split_along`, with the differences from SGA. -/
alias etale_of_split_along := SplitAlongHypersurface.etale_of_split_along

end SGA.SGA4.ExposeXV
