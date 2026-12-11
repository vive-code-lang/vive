-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Display
import Vive.Core.Reference.Library.Collection.Derive.Domain
import Vive.Core.Reference.Library.Collection.Derive.Step

/-! Compute a closed candidate on an acyclic path of the named
    graph. The result mentions public input fields, decisions and
    releases. Local registers and callee names disappear. -/
namespace Vive.Core.Reference.Library.Collection

namespace Derive
private abbrev Facts := List (Question × Bool)
private structure Path extends Step where
  tests : Facts

private def follow (d : Tree α) (f : α → Result (Tree β)) : Result (Tree β) :=
  match d with
  | .leaf x => f x
  | .branch test l r => do return .branch test (← follow l f) (← follow r f)

private abbrev Invoke := CheckedProc → Frame → List Action → Facts → Result (Tree Path)
private def fail (proc : CheckedProc) (pc : Nat) (reason : String) : Result α :=
  .error s!"{proc.decl.sourceName}[{pc}]: {reason}"

private def walk (p : Checked) (invoke : Invoke) (proc : CheckedProc) :
    Nat → Nat → Frame → List Action → Facts → Result (Tree Path)
  | 0,pc,_,_,_ => fail proc pc "cyclic path"
  | fuel+1,pc,f,trace,tests =>
    let next := walk p invoke proc fuel
    match proc.code[pc]? with
    | none => fail proc pc "missing instruction"
    | some .fault => fail proc pc "fault edge"
    | some (.ret ok) => .ok (.leaf ⟨⟨ok,f,trace⟩,tests⟩)
    | some (.jump dst) => next dst f trace tests
    | some (.step op yes no) => do
      if let .call name _ slots [] := op then
        let sub ← p.procedure name
        let d ← invoke sub (f.gather slots) trace tests
        return ← follow d fun x => next (if x.ok then yes else no) (f.restore slots x.out) x.trace x.tests
      let step (x : Step) := next (if x.ok then yes else no) x.out (trace++x.trace)
      let some t := analyze p op f trace tests | fail proc pc s!"unsupported {op.describe}"
      match t with
      | .next x => step x tests
      | .choose q left right => return .branch q (← step left ((q,true)::tests)) (← step right ((q,false)::tests))

private def invoke (p : Checked) : Nat → Invoke
  | 0,q,_,_,_ => fail q 0 "recursive call"
  | n+1,q,f,trace,tests =>
    if q.decl.nativeLeaf.isSome || q.decl.isMethod then fail q 0 "external declaration"
    else walk p (invoke p n) q q.code.size 0 (f.enter q.decl.locals.length) trace tests

private def fields (f : Frame) (n : Nat) := (List.range n).map (fun i => f.slot i)
def candidate (p : Checked) (proc : CheckedProc) (args : Fields) : Result Contract := do
  let all ← invoke p p.procs.length proc (frame args) [] []
  return ⟨args,all.bind fun x => .leaf ⟨x.ok,fields x.out args.length,x.trace⟩⟩
theorem shape (h : candidate p proc args=.ok c) :
    c.input=args ∧ ∀ r, (c.answer r).fields.length=args.length := by
  unfold candidate at h
  obtain ⟨t,_,v⟩ := Result.bind_ok h
  cases v
  refine ⟨rfl,fun r => ?_⟩
  simp [Contract.answer,Adapter.Diagram.eval_bind,Adapter.Diagram.eval,fields]

end Derive

end Vive.Core.Reference.Library.Collection
