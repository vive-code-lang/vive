-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Parallel.Site
import Vive.Source.Call
import Vive.Std.GrantSyntax

/-! Resolve explicit grants against a joined worker's actual cut.
    Unmentioned protocol classes retain their inferred destinations. -/
namespace Vive.Core.Parallel
namespace Grant
open Vive.Std.GrantSyntax (sideName)

def requested (q : CheckedProc) (pc : Nat) :=
  ((q.decl.body[pc]?.bind (·.content.call?.toOption.join)).map (·.binding.grants)).getD []

def allocation (q : CheckedProc) (site : Site) (left right : Proc) :=
  q.decl.body[site.gate]!.grantCut.getD (left.capabilities.entry.forkCut right.capabilities.entry)

/-- Endpoints belong to the arm naming them. Publication and
    transaction markers select a side of the whole partition. -/
def accepts (left : Bool) (arm : IR.Grants) (cut : IR.GrantCut) : String → Bool
  | "@tx" => arm.ends.tx && (cut.ends.tx == left)
  | "@rx" => arm.ends.rx && (cut.ends.rx == left)
  | word => word == "@pub:" ++ sideName cut.publication || word == "@txn:" ++ sideName cut.transaction

def checkArm (left : Bool) (arm : IR.Grants) (cut : IR.GrantCut) (words : List String) : Result Unit :=
  match words.find? (!accepts left arm cut ·) with
  | some name => .error s!"parallel grant '{name}' disagrees with worker signatures"
  | none => .ok ()

def checkPair (imports : List Vive.Std.Library) (left right : IR.Grants) (cut : IR.GrantCut)
    (ls rs : List String) : Result Unit := do
  discard <| Vive.Std.Primitives.grantCut? imports (ls ++ rs)
  checkArm true left cut ls
  checkArm false right cut rs

/-- The generated right call has two sites, one after each left exit. -/
def check (p : Checked) (q : CheckedProc) (site : Site) : Result Unit := do
  let ls := requested q site.leftPC
  let yes := requested q site.rightYes
  let no := requested q site.rightNo
  if ls.isEmpty && yes.isEmpty && no.isEmpty then return ()
  let l ← p.procedure site.left.name
  let r ← p.procedure site.right.name
  let cut := allocation q site l.decl r.decl
  let claims := checkPair q.decl.imports l.decl.capabilities.entry r.decl.capabilities.entry cut ls
  claims yes
  if no != yes then claims no

end Grant
end Vive.Core.Parallel
