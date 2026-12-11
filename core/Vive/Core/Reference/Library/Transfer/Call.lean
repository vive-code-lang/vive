-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Reader
import Vive.Core.Reference.Library.Transfer.Segment
import Vive.Core.Reference.Provider.Invocation

/-! Follow a local segment to its selected external symbol.
    The invocation uses exactly the prepared arguments. Its
    continuation accepts any symbolic frame agreeing with
    the prior slots and the visible prefix of the reply. -/
namespace Vive.Core.Reference.Library.Transfer

open Adapter (Env Template World Reader site)
open Provider (Execution Oracle)
variable {I W V : Type} {e : World I W V} {oracle : Oracle σ}

structure Point (W V : Type) where
  pc : Nat
  slots : Template W V

def Point.first (q : CheckedProc) (s : Template W V) : Point W V := ⟨0,s.enter q.decl.locals.length⟩
def Point.at (pt : Point W V) (q : CheckedProc) (env : Env W V) : Machine.Frame := ⟨q,pt.pc,env.slots pt.slots⟩

structure Call (e : World I W V) (p : Checked) (q : CheckedProc) (point : Point W V) (symbol : String) (input : Template W V) where
  pc : Nat
  pre : Adapter.Segment e p q (site e q point.pc point.slots) 0 pc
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

/-- An ordinary segment cannot cross a native call. Follow it directly
    to the request, checking the target and the actual argument vector there. -/
@[nospecialize] def call? [DecidableEq W] [DecidableEq V] (r : Reader e p) (q : CheckedProc)
    (point : Point W V) (symbol : String) (input : Template W V) : Option (Call e p q point symbol input) :=
  let request := Adapter.Reader.Boundary.test fun pc cells _ _ _ path =>
    match here : q.code[pc]? with
    | some (.step (.call name ts pos []) y n) =>
      match found : Machine.findProc p name with
      | .error _ => none
      | .ok callee =>
        match leaf : callee.decl.nativeLeaf with
        | some (.external desc) =>
          if agreed : desc = symbol ∧ cells.gather pos = input then
            some ⟨pc,path.segment,name,callee,found,by rw [leaf,agreed.1],pos,agreed.2,ts,y,n,here⟩
          else none
        | _ => none
    | _ => none
  r.follow r.summarize? request (q.code.size+1) false (.here point.pc point.slots)

def Call.resume (c : Call e p q pt symbol input) (ok : Bool) (before ret : Template W V) : Point W V :=
  ⟨if ok then c.yes else c.no,before.restore c.positions ret⟩

theorem Call.replies (c : Call e p q pt symbol input)
    (ran : Execution p (e x).policy oracle (pt.at q (e x)) [] ((e x).memory 0) h stop mem k) :
    ∃ out mid, oracle (.external symbol) ((e x).slots input) ((e x).memory c.pre.final) h out mid ∧
      ∀ (target : Env W V) before cells, target.slots before = (e x).slots c.pre.out →
        cells.size = input.size → Prefix (target.slots cells) out.slots →
        Execution p (e x).policy oracle ((c.resume out.ok before cells).at q target) [] out.mem mid stop mem k := by
  have found := (c.pre.runs x).mp ran
  have args := (Adapter.Binding.whole e c.pre.out c.positions).prepare x
  obtain ⟨ret,memory,mid,resp,tail⟩ := (Execution.invoked c.here args c.found).mp found
  simp only [Provider.Invocation,c.native,Adapter.Binding.whole,c.args] at resp
  obtain ⟨out,sent,rfl,rfl⟩ := resp
  refine ⟨out,mid,sent,fun target before cells initial size prefix_ => ?_⟩
  have count : cells.size = c.positions.length := by
    simpa [Template.gather] using size.trans (congrArg Array.size c.args).symm
  have eq := target.restore_slots before cells c.positions
    (fun i hi => prefix_.read i (by simpa [Env.slots,count] using hi))
  simp only [resume,Point.at,eq,initial]
  exact tail

end Vive.Core.Reference.Library.Transfer
