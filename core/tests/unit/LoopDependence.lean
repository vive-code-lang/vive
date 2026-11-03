import Vive.Core.Optimize.Loops.Affine.Schedule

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
