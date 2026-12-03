-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Reader
import Vive.Core.Reference.Library.Transfer.Cursor

/-! Traverse a caller between provider boundaries. Each
    boundary exposes the prepared operands, then resumes
    with symbolic templates justified by that response.
    This supports tagged payloads whose shape is learned
    from an earlier callback. -/
namespace Vive.Core.Reference.Library.Dialogue

namespace Stages
open Provider (Execution Oracle)
variable {q : CheckedProc} {oracle : Oracle σ}

structure Point where
  pc : Nat
  slots : Cells

def first (q : CheckedProc) (s : Cells) : Point := ⟨0,s.enter q.decl.locals.length⟩
def Point.frame (i : Point) (q : CheckedProc) := site q i.pc i.slots
abbrev Runs (point : Point) (p : Checked) (q : CheckedProc) (oracle : Oracle σ) (e : Env) :=
  Execution p e.policy oracle (point.frame q e) [] e.mem

theorem entered (clear : VacantLocals q q.decl.locals.length) :
    (first q s).frame q e = Machine.frame q (e.slots s) := by
  change Machine.Frame.mk q 0 ((world e).slots (s.enter q.decl.locals.length)) = _
  rw [(world e).enter _ clear]
  rfl

structure Call (p : Checked) (q : CheckedProc) (point : Point) (symbol : String) (input : Cells) where
  pc : Nat
  pre : Transfer.Cursor world p q (point.frame q) 0 pc
  name : String
  callee : CheckedProc
  found : Machine.findProc p name = .ok callee
  native : callee.decl.nativeLeaf = some (.external symbol)
  positions : List Nat
  args : pre.out.gather positions = input
  types : List Ty
  yes : Nat
  no : Nat
  here : q.code[pc]? = some (.step (.call name types positions []) yes no)

private def at? (p : Checked) (q : CheckedProc) (point : Point) (symbol : String) (input : Cells) (pc : Nat) :
    Option (Call p q point symbol input) := do
  match site : q.code[pc]? with
  | some (.step (.call name ts pos []) y n) =>
    match found : Machine.findProc p name with
    | .error _ => none
    | .ok callee =>
      match spec : callee.decl.nativeLeaf with
      | some (.external desc) =>
        if nat : desc = symbol then
          let pre ← Transfer.Cursor.from? (localReader p) q point.pc point.slots pc 0
          if size : pre.out.gather pos = input then
            return ⟨pc,pre,name,callee,found,by rw [spec,nat],pos,size,ts,y,n,site⟩
          none
        else none
      | _ => none
  | _ => none

def call? (p : Checked) (q : CheckedProc) (point : Point) (symbol : String) (input : Cells) :=
  (List.range q.code.size).findSome? (at? p q point symbol input)

variable {point : Point} {e : Env} {input : Cells}

def Call.next (c : Call p q point symbol input) (tag : Bool) (outputs : Cells) : Point :=
  ⟨if tag then c.yes else c.no,Adapter.Template.restore (shifted c.pre.out) c.positions outputs⟩

def bind (e : Env) (out : Reference.Effect) := e.bind out.slots out.mem

theorem Call.responds (c : Call p q point symbol input) (actual : Runs point p q oracle e h stop m k) :
    ∃ out mid, oracle (.external symbol) (e.slots input) e.mem h out mid ∧
      ∀ cells, cells.size = input.size → Prefix ((bind e out).slots cells) out.slots →
        Runs (c.next out.ok cells) p q oracle (bind e out) mid stop m k := by
  have found := (c.pre.runs e).mp actual
  obtain ⟨ret,memory,mid,resp,tail⟩ :=
    (Execution.invoked c.here (prepared e c.pre.out c.positions) c.found).mp found
  rw [Provider.Invocation,c.native,c.args] at resp
  obtain ⟨out,sent,rfl,rfl⟩ := resp
  refine ⟨out,mid,sent,fun cells size prefix_ => ?_⟩
  have count : cells.size = c.positions.length := by
    simpa [Adapter.Template.gather] using size.trans (congrArg Array.size c.args).symm
  have eq := (world (bind e out)).restore_slots (shifted c.pre.out) cells c.positions
    (fun i hi => prefix_.read i (by simpa [Env.slots,Adapter.Env.slots,count] using hi))
  change Execution p e.policy oracle ⟨q,_,(world (bind e out)).slots _⟩ [] out.mem mid stop m k
  simp only [Call.next]
  rw [eq,show (world (bind e out)).slots (shifted c.pre.out) = e.slots c.pre.out from e.shifted _]
  exact tail

def Finish (p : Checked) (q : CheckedProc) (point : Point) (tag : Bool) (slots : Cells) :=
  ∀ {σ : Type} {oracle : Oracle σ} {e h stop m k}, Runs point p q oracle e h stop m k →
    ∃ out, stop = .returned tag out ∧ Prefix (e.slots slots) out ∧ m = e.mem ∧ k = h

def finish? (p : Checked) (q : CheckedProc) (point : Point) (tag : Bool) (slots : Cells) :
    Option (PLift (Finish p q point tag slots)) := do
  let res ← (localReader p).from? q point.pc point.slots 0
  if h : res.ok = tag ∧ res.out.toList.take slots.size = slots.toList then
    some ⟨by
      intro σ oracle e host stop mem k ran
      obtain ⟨out,exec,items⟩ := res.returns e
      obtain ⟨rfl,rfl,rfl⟩ := (Execution.ordinary_iff exec).mp ran
      exact ⟨out,by rw [h.1],(world e).truncate h.2 items,rfl,rfl⟩⟩
  else none

end Stages

end Vive.Core.Reference.Library.Dialogue
