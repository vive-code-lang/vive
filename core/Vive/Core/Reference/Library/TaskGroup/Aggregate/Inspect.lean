-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Aggregate.Drain
import Vive.Core.Reference.Library.TaskGroup.Client

/-! Read candidate constants, loop heads and call slots
    from the checked procedure. The path proofs independently
    validate each constant at its actual use. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

structure Methods (src : Program) (p : Checked) extends Client Preserving.Linked src p where
  signal : TokenMethod p .request
  query : TokenMethod p .requested

def methods? (src : Program) (p : Checked) (q : CheckedProc) : Option (Methods src p) := do
  let calls := Dialogue.callees p q
  let find := fun name => (calls.find? (·.1 == name)).map Prod.snd
  let signal ← tokenMethod? p (←find "cancel_request") .request
  let query ← tokenMethod? p (←find "cancel_requested") .requested
  return ⟨←client? Preserving.certify? src p q,signal,query⟩

structure Sites where
  layout : Layout
  submit : Nat
  declined : Nat
  query : Nat
  take_ : Nat
  heads : List Head

private def callSite? (q : CheckedProc) (proc : String) :=
  (List.range q.code.size).find? fun i =>
    match q.code[i]! with | .step (.call name ..) .. => name == proc | _ => false

def sites? (q : CheckedProc) (f : Methods src p) : Option Sites := do
  let i ← callSite? q f.submit.name
  let .step (.call _ _ [token,jobs,_,table] _) _ n := q.code[i]! | none
  let j ← callSite? q f.query.method.name
  let .step (.call _ _ [_,flag] _) .. := q.code[j]! | none
  let layout := Layout.mk (3+q.decl.locals.length) token jobs table flag
  let k ← (List.range q.code.size).find? (fun pos => q.code[pos]! matches .step (.take ..) ..)
  let candidates := (List.range q.code.size).filterMap fun pc => match q.code[pc]! with
    | .step (.cmp .lt (.reg index) (.reg len)) .. => some (Head.mk layout pc index len)
    | _ => none
  return ⟨layout,i,n,j,k,candidates⟩

def config? (f : Methods src p) (q : CheckedProc) (s : Sites) : Option Config := do
  let code := q.code.toList
  let count ← code.findSome? fun ins => match ins with
    | .step (.init _ (.lit size)) .. => some size
    | _ => none
  let position ← code.findSome? fun ins => match ins with
    | .step (.cmp .eq (.reg i) (.lit v)) .. => if i != 1 then some v else none
    | _ => none
  let (selector,y) :: (stop,_) :: _ := code.filterMap (fun ins => match ins with
    | .step (.cmp .eq (.reg 1) (.lit v)) next _ => some (v,next)
    | _ => none) | none
  let .step (.set _ (.lit value)) .. := q.code[y]! | none
  let .step (.set _ (.lit offset)) .. := q.code[s.declined]! | none
  let penalty ← code.findSome? fun ins => match ins with
    | .step (.bin .mul _ (.lit v) _) .. => some v
    | _ => none
  return ⟨count,position,selector,value,stop,offset,penalty,f.linked.task.bad⟩

end Vive.Core.Reference.Library.TaskGroup.Aggregate
