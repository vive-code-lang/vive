-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Blocks
import Vive.C.Storage.Parser.Control

/-! Resolve fallthrough and explicit control transfers of a structured
C worker. The lexical environment accompanies each normalized step;
executing a declaration introduces its fresh automatic lifetime. -/
namespace Vive.C.Service.Body.Parser
open Mapped.Body (Variable Vars)
open Scalar (Tokens)
open Storage.Control (Line)

private def compileLine (locals : Nat) (row : Line Block) (next : String) : String × Block :=
  let code := match row.op with
    | .native code => code
    | .finish dst => Block.mk [] (.structured ⟨[],dst⟩)
    | .fallthrough body => Block.mk [] (.structured ⟨body,.label next⟩)
  let before := if locals == 0 then code.before else .scope row.visible row.fresh :: code.before
  (row.label,{code with before})

private def blocks (locals : Nat) : List (Line Block) → List (String × Block)
  | [] => []
  | line :: rest =>
    compileLine locals line ((rest.head?.map (·.label)).getD "%end") :: blocks locals rest

def readControl (name : String) (params vars : Vars) (ts : Tokens) (read : Parse Block) : Option (Proc × Nat) := do
  let tree ← Storage.Parser.control read ts
  let (n,lines) ← Storage.Control.lower tree
  let fixed := (params++vars).map Variable.name
  guard (decide fixed.Nodup && lines.all (fun l => l.visible.all (fun v => !fixed.contains v.name)))
  let body := blocks n lines
  guard (decide (body.map Prod.fst).Nodup)
  let first ← body.head?
  return (⟨name,params,vars,first.1,body,Scalar.WordHelper.references ts⟩,n)

end Vive.C.Service.Body.Parser
