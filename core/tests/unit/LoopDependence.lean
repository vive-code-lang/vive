import Vive.Core.Optimize.Loops.Affine.Solver

open Vive.Core.Loops.Affine

/-- A producer writes the even bytes. A later consumer reads the odd bytes.
    The rational relaxation admits a reversal with a 1.5-iteration distance.
    Moving the read by one byte instead creates a true distance-two dependence. -/
private def aliases (offset : Nat) : System :=
  conflictSystem .fusion {}
    ⟨0,{column := 2},1,true⟩ ⟨0,{column := 2, offset},1,false⟩

#guard (proveEmpty (aliases 3) 10).isOk
#guard !(proveEmpty (aliases 4) 10).isOk
#guard proveEmpty (aliases 3) 10 0 matches .error (.budget ..)

/-- Eliminating x first costs two pairs. With one pair left to spend,
    discard the one-sided z bound and combine y ≥ 1 with y ≤ 0. -/
private def sparse : System := [
  ⟨0,[1]⟩, ⟨0,[2]⟩, ⟨0,[-1]⟩,
  ⟨-1,[0,1]⟩, ⟨0,[0,-1]⟩, ⟨0,[0,0,1]⟩]

#guard (proveEmpty sparse 3 1).isOk
