-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Iteration.Discard.Body

/-! Compose the selected scan and finish calls at a single loop
    boundary. Each successful scan consumes a distinct pair and
    advances past the probed slots. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Iteration.Discard
open Adapter
open Inspect (Sample Frame)
variable {q : Mode}

private abbrev next (q : Mode) := Task.next q.kind
private def advanced (q : Mode) (s : Bool) := if s then Inspect.out s (next q) else Inspect.input (next q)
private theorem physical (x : Sample s) : (env q s x).slots (advanced q s)= (next q).output x.cur := by
  cases s
  · change (Inspect.env (next q) x).slots (Inspect.input (next q)) = _
    rw [Inspect.inputs]
    have e : x.cur.head=none := x.head
    simp only [next,Task.args,Task.output,Iteration.output,x.cur.rest_none e,e]
    rfl
  · exact Inspect.outputs x (next q) (next q)

private def pull (c : CheckedEffect p proc (next q)) (s : Bool) :
    Summary (env q s) p (entry (env q s) proc (Inspect.input (next q))) 0 :=
  ⟨s,advanced q s,0,c.cost,false,fun x => by
    have run := c.runs x.cur x.valid x.policy x.mem
    change Returns _ _ _ (Machine.frame proc _) _ x.cur.head.isSome _ _ at run
    rw [x.has,←Inspect.inputs x (next q) (next q),←physical (q:=q) x] at run
    exact run,by intro h; contradiction⟩

private theorem dropMap (x : Sample s) (f : Frame) (h : f.object? i=some Inspect.map) :
    runOp policy ((env q s x).slots f) x.mem (.drop i) =
      .ok ⟨true,(env q s x).slots (f.set! i .vacant),x.cur.table.disposed x.mem⟩ := by
  have src : liveAt ((env q s x).slots f) i = .ok x.cur.table.owner := (env q s x).held h
  simp only [runOp,src,Table.release_owner,Env.put,Env.value,bind,Except.bind,pure,Except.pure]

private def release (q : Mode) (s : Bool) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env q s) op f m) :=
  match op,m with
  | .drop i,0 => if h : f.object? i=some Inspect.map then
      some ⟨true,f.set! i .vacant,1,fun x => dropMap x f h⟩ else none
  | _,_ => none

private def reader [DecidableEq Instr] (p : Checked) (q : Mode) (s : Bool) : Reader (env q s) p :=
  let r := Inspect.reader p (next q) s
  { r with
    primitive op f m := release q s op f m <|> r.primitive op f m
    worker proc f m := do
      if h : f = Inspect.input (next q) ∧ m=0 then
        let c ← Inspect.certify? p proc (next q)
        return h.1 ▸ h.2 ▸ pull c s
      none }
private def check [DecidableEq Instr] (p : Checked) (q : Mode) : Flow.Check (scheme q) p :=
  ⟨[false,true],by intro s; cases s <;> decide,reader p q,sound q⟩

private def run (v : VacantLocals proc q.locals) (c : Flow.Proof (scheme q).invariant p proc) :
    Implementation q.spec p proc where
  cost := ⟨c.rate,c.rate⟩
  executes r := by
    change Returns p r.policy (c.rate+c.rate*units r.cur) (Machine.frame proc (q.args r.cur))
      r.mem true (q.output r.cur) (q.final r.cur r.mem)
    rw [Machine.frame,entry_vacant_locals v,Nat.add_comm,←Nat.mul_succ]
    have proof := c.runs ⟨_,Sample.of r.cur r.ready r.policy r.mem⟩
    rcases q with (_ | _) | _ <;> exact proof

def Mode.certify? [DecidableEq Instr] (q : Mode) (p : Checked) (proc : CheckedProc) : Option (Implementation q.spec p proc) :=
  if h : VacantLocals proc q.locals then ((check p q).certify? proc).map (run h) else none

abbrev Certificate (p : Checked) (proc : CheckedProc) (k : Kind) := Implementation (Mode.dispose k).spec p proc
def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (k : Kind) := (Mode.dispose k).certify? p proc
theorem Certificate.disposes (c : Certificate p proc k) (v : cur.Ready) :
    Returns p policy (c.cost.bound (units cur)) (Machine.frame proc #[some (cur.value k)]) m true #[none] (cur.table.disposed m) :=
  c.executes ⟨cur,v,policy,m⟩
end Iteration.Discard

end Vive.Core.Reference.Library.WordMap
