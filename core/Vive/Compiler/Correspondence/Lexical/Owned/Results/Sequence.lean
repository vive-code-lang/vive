-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Protocol

/-!
# A result proof shared by successive match phases

A piece transports a profile for the original input positions to
each exit that continues with the next piece. A single proof for
the next phase then applies to every such visit, independent of
the preceding calls and outcome choices.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

namespace Pieces

open Exact.Joins (follow sequence named)

private def transfer (xs : List Atom) : List Marked.Binding := xs.map (fun x => ⟨0,x⟩)

private theorem carried (xs : List Atom) : Exact.nextBindings (transfer xs) = xs := by
  simp [Exact.nextBindings,transfer,Function.comp_def]

private def normalize (width : Nat) : Protocol → Protocol
  | .again bs => .again (transfer (named width bs))
  | .call target bs next => .call target bs (fun b => normalize width (next b))
  | .test t next => .test t (fun b => normalize width (next b))
  | .enter .. => .unsupported "requires a direct match before a join"
  | other => other

variable {sigs : Contracts} {rules : Rules}

private theorem next (here : Safe sigs rules name (some profile) now (normalize width first))
    (rest : Safe sigs rules name (some profile) (.initial profile) later) :
    Safe sigs rules name turn now (follow width later first) := by
  induction first generalizing now with
  | free => exact .free
  | unsupported | enter => exact .unsupported
  | returns => cases here with | returns valid => exact .returns valid
  | call _ _ _ ih => cases here with | call good follow_ => exact .call good (fun b h => ih b (follow_ b h))
  | test _ _ ih => cases here with | test follow_ => exact .test (fun b h => ih b (follow_ b h))
  | again =>
    cases here with
    | again move =>
      rw [carried] at move
      exact .enter move rest

abbrev Check (sigs : Contracts) (rules : Rules) (name : String) :=
  (loop : Option (Profile Place)) → (k : Knowledge) → (p : Protocol) → Core.Result (PLift (Safe sigs rules name loop k p))

def validate (check : Check sigs rules name) (width : Nat) (profile : Profile Place) (turn : Option (Profile Place))
    (now : Knowledge) : (parts : List Protocol) → Core.Result (PLift (Safe sigs rules name turn now (sequence width parts)))
  | [] => .error "missing final piece"
  | [last] => check turn now last
  | head :: child :: tail => do
    let ⟨first⟩ ← check (some profile) now (normalize width head)
    let ⟨rest⟩ ← validate check width profile (some profile) (.initial profile) (child :: tail)
    return ⟨next first rest⟩

end Pieces

end Vive.Compiler.Correspondence.Lexical.Owned.Results
