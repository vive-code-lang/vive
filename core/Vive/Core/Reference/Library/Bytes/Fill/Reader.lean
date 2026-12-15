-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Fill.Worker
import Vive.Core.Reference.Library.Bytes.Fill.Model
import Vive.Core.Reference.Library.Bytes.Access.Model
import Vive.Core.Reference.CallCustody

/-! Follow the selected byte window. In the outside case its preflight
    fails at the call site, before the machine can enter the worker. -/
namespace Vive.Core.Reference.Library.Bytes.Fill
open Adapter

inductive Key where | start | count | given deriving DecidableEq
private def num (k : Key) : Symbol Key Bool := .word (.ref k)
private def env (x : Input k) : Env Key Bool where
  scalar | .start => x.val.first | .count => x.val.count | .given => x.val.value
  object child := .byteView (if child then x.val.child else x.val.view)
  memory n := if n=0 then x.val.mem else x.val.after
  policy := x.val.policy
  units := x.val.count.toNat

private def pair : Pattern Key Bool :=
  let args := #[.object true,num .given]
  ⟨args,true,args,1⟩
private theorem transfer (x : Input .ready) : pair.eval (env x) = Worker.spec (selected x) := by
  have fit : x.val.value≤255 := of_decide_eq_true (value x)
  unfold Worker.spec Worker.args selected
  dsimp only
  rw [Access.narrow fit]
  rfl

private def loan (s : Template Key Bool) (args : List Nat) (w : CallWindow) :=
  w.stride=1 ∧ s.object? args[w.position]! = some false ∧
    s.number? w.start=some (.ref .start) ∧ s.number? w.count=some (.ref .count)
private instance : Decidable (loan s args w) := by unfold loan; infer_instance

private theorem project (x : Input k) (h : loan s args w) :
    prepareCall ((env x).slots s) args [w] = .ok (if x.val.fits then
      some ((env x).slots ((s.gather args).set! w.position (.object true)),[(w.position,x.val.view)]) else none) := by
  obtain ⟨unit,held,a,b⟩ := h
  have src : readByteView ((env x).slots s) args[w.position]! = .ok x.val.view := by
    rw [readByteView,(env x).held held];rfl
  have first : readArg ((env x).slots s) w.start = .ok x.val.first := (env x).arg a
  have count : readArg ((env x).slots s) w.count = .ok x.val.count := (env x).arg b
  rw [prepare_single src first count,unit,Request.window]
  split
  · rw [Env.put,Env.args];rfl
  · rfl

private def base (p : Checked) (k : Route) : Reader (env (k:=k)) p where
  compare op a b := match op,a,b with
    | .le,.ref .given,.lit 255 => some ⟨decide (k≠.wide),value⟩
    | _,_,_ => none

private theorem refused (hit : proc.code[pc]?=some (.step (.call name types args ws) yes no))
    (bad : prepareCall s args ws=.ok none)
    (rest : Returns p policy n ⟨proc,no,s⟩ m tag out final) :
    Returns p policy (1+n) ⟨proc,pc,s⟩ m tag out final := by
  apply rest.before
  rw [Nat.add_comm,Machine.exec,CallCustody.refusal_keeps_caller p policy ⟨proc,pc,s⟩ [] m hit bad]
  rfl

private def miss? (p : Checked) : Summarize (env (k:=.outside)) p := fun proc s m => do
  let pc ← proc.code.findIdx? (· matches .step (.call _ _ _ [_]) ..)
  let r := base p .outside
  let pre ← r.prelude? proc pc s m
  match hit : proc.code[pc]? with
  | some (.step (.call _ _ args [w]) _ no) =>
    if h : loan pre.out args w then
      let post ← r.from? proc no pre.out pre.final
      return ⟨post.ok,post.out,post.final,pre.cost.call post.cost,false,fun x => by
        have bad := project x h
        rw [if_neg (outside x)] at bad
        dsimp only
        rw [Cost.call_bound,Nat.add_assoc]
        exact pre.leads x (refused hit bad (post.returns x)),by intro bad; contradiction⟩
    else none
  | _ => none

private def reader (p : Checked) : (k : Route) → Reader (env (k:=k)) p
  | .wide => base p .wide
  | .outside => { base p .outside with worker := miss? p }
  | .ready => { base p .ready with
      worker := pair.worker selected transfer (Worker.read? p)
      window? := fun s args ws => match ws with
        | [w] => if h : loan s args w then
            some (.single false true (fun x => x.val.view) (fun _ => rfl) (fun x => by rw [project x h,if_pos (inside x)]))
          else none
        | _ => none }

private def pattern (k : Route) : Pattern Key Bool :=
  let args := #[.object false,num .start,num .count,num .given]
  ⟨args,decide (k=.ready),args,if k=.ready then 1 else 0⟩
private def cases (p : Checked) : Cases Request.spec Route Key Bool p where
  all := [.ready,.wide,.outside]
  covers k := by cases k <;> decide
  classify := Request.route
  world _ := env
  pattern := pattern
  meaning k d := by unfold Request.spec; rw [d.property]; cases k <;> rfl
  reader := reader p

def read? (p : Checked) (proc : CheckedProc) : Option (Implementation Request.spec p proc) := do
  let [view,a,b,c] := proc.decl.args | none
  guard (view.live && view.ty == .mutbytes && [a,b,c].all (fun x => x.live && (x.ty matches .word | .integer (.fixed _ ⟨false,.u64⟩))))
  (cases p).certify? proc

end Vive.Core.Reference.Library.Bytes.Fill
