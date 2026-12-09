-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Prefix.Shape

/-! Infer labels and local roles from the scalar continuation,
    then check the path rather than relying on label numbering. -/
namespace Vive.C.Views.Prefix
open Lanes (word number)
open Scalar (Place Expr)

private def layout (w : Worker) (p : Plan) (src tmp : Place) : Option Fields := do
  return ⟨← view? w.vars p.window.source true,← word? w.vars p.window.cursor,← word? w.vars p.state,
    ← number? w.vars src,← number? w.vars tmp⟩

def propose (w : Worker) (p : Plan) : Option Path := do
  let .branch _ go stop ← w.fetch p.fallback | none
  let .assign result _ done ← w.fetch stop | none
  let .jump load ← w.fetch go | none
  let .byte check take ← w.fetch load | none
  let .load src := take.action | none
  let (special,regular) ← match w.fetch take.success with
    | some (.branch _ yes no) => pure (yes,no)
    | _ => pure ("",take.success)
  let after_ := match w.fetch special with | some (.assign _ _ next) => next | _ => ""
  let .assign tmp _ maskAt ← w.fetch regular | none
  let .assign _ _ join_ ← w.fetch maskAt | none
  let finish := match w.fetch join_ with | some (.jump next) => next | _ => join_
  let .byte _ put ← w.fetch finish | none
  let .assign _ _ back ← w.fetch put.success | none
  return ⟨← layout w p src tmp,src,tmp,go,load,stop,take.failure.getD "",⟨special,after_,regular,join_⟩,finish,take,put,check,maskAt,back,result,done⟩

def Plan.firstJumps (p : Plan) (w : Worker) := (propose w p).any fun k => k.branch.join_ == k.finish

structure Shape (w : Worker) (p : Plan) extends Path, Seen w p toPath where
  proposed : propose w p = some toPath

def inspect (w : Worker) (p : Plan) : Option (Shape w p) := do
  let ⟨k,found⟩ ← (propose w p).attach
  if yes : Seen w p k then return ⟨k,yes,found⟩
  none

end Vive.C.Views.Prefix
