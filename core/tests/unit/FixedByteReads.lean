import Vive.Core.Optimize.FixedByteFacts

open Vive.Core.FixedBytes

-- A strict lower bound on the success edge is one larger than its literal.
example : (Vive.Core.IR.Cmp.lt.edge true).flip.lowerBound 8 = 9 := by decide
-- The complement of index ≤ 8 has the same lower bound.
example : (Vive.Core.IR.Cmp.le.edge false).lowerBound 8 = 9 := by decide
-- Joining two paths keeps only the weaker guaranteed extent.
example : (intersect { minimum := 9 } { minimum := 3 }).minimum = 3 := by decide
