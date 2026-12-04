-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Replay.Rounds
import Vive.Compiler.Correspondence.Lexical.Termination.Replay.Calls

/-! Inspect a pure lexical invocation. Every visited local call
    re-enters its declared body. The two search parameters control
    call nesting and successive visits to each loop. A successful
    verdict is independent of those parameters. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
namespace Replay
open Borrowed (Actuals)
private abbrev Children (p : Borrowed.Program) :=
  (key : String) → (args : Actuals) → Option (Decision (direct p) (start p key args))

private def solve {p : Borrowed.Program} (child : Children p) (fuel : Nat) :
    {α : Type} → {c : Code Activation α} → Inspectable c → Option (Decision (direct p) c)
  | _,_,.blocked => none
  | _,.done v,.done => some ⟨.result v,.refl⟩
  | _,.request env req args _,.request tail => do
    match sent : enter p env req args with
    | none => none
    | some (key,xs) =>
      let call ← child key xs
      let rest ← call.after (fun a => solve child fuel (tail a))
      return Decision.from (.cons (.request ⟨key,xs,sent,rfl⟩) .refl) rest
  | _,_,.seq x rest => do
    let result ← solve child fuel x
    result.after (fun a => solve child fuel (rest a))
  | _,.loop _ x,.loop same next =>
    letI := same
    rounds (fun y => solve child fuel (next y)) fuel x

def run (p : Borrowed.Program) (fuel : Nat) : Nat → Children p
  | 0 => fun _ _ => none
  | d+1 => fun k xs => solve (run p fuel d) fuel (inspect p k xs)

end Replay

end Termination

end Vive.Compiler.Correspondence.Lexical
