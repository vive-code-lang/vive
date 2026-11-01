import Vive.Values.Optimize.FixedByteFacts

open Vive.Values.FixedBytes

-- A strict lower bound on the success edge is one larger than its literal.
example : threshold .lt true true 8 = 9 := by decide
-- The complement of index ≤ 8 has the same lower bound.
example : threshold .le false false 8 = 9 := by decide
-- Joining two paths keeps only the weaker guaranteed extent.
example : (intersect { minimum := 9 } { minimum := 3 }).minimum = 3 := by decide
