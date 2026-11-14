import Vive.Analysis.Difference

open Vive.Analysis.Difference

-- Retreating an unsigned cursor preserves spare room only when it cannot wrap.
private def measured : Facts := ({} : Facts).add ⟨.word 0,.extent 1,0⟩
private def tailRead : Transfer := ⟨some [.word 0], .retreat (.word 0) (.word 0) 3⟩
example : ((tailRead.apply measured).bound (.word 0) (.extent 1)) = none := by decide
example : ((tailRead.apply (measured.add ⟨.zero,.word 0,3⟩)).bound (.word 0) (.extent 1)) = some 3 := by decide
