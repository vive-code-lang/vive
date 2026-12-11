-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Scheduled.Method
import Vive.C.Sync.Joined.Cursor

/-! Recognize one call to a checked method after an arbitrary pure prefix. The response returns to the actual caller continuation with its public slots restored. Its single atomic note becomes the next event in the actor’s journal. -/
namespace Vive.C.Sync.Joined

open Core.Reference
open Library
open Scheduled (Method method? Note Initialized)
open Runtime (Installed driver Profiles)
variable {p : Core.Checked} {q : Core.CheckedProc} {lib : Installed text}
variable {c : Command} {pt : Point} {s : State}

structure Visit (p : Core.Checked) (q : Core.CheckedProc) (pt : Point) (cmd : Command) where
  method : Method p cmd.role
  args : List Nat
  types : List Core.Ty
  yes : Nat
  no : Nat
  loc : q.code[(walk p q pt).pc]? = some (.step (.call method.name types args []) yes no)
  gathered : (walk p q pt).slots.gather args = cmd.inputs
  fresh : Fresh cmd (walk p q pt).slots

def visit? (p : Core.Checked) (q : Core.CheckedProc) (pt : Point) (cmd : Command) : Option (Visit p q pt cmd) :=
  let t := walk p q pt
  match loc : q.code[t.pc]? with
  | some (.step (.call name ts args []) y n) => do
    let m ← method? p cmd.role name
    if ok : m.name = name ∧ t.slots.gather args = cmd.inputs ∧ Fresh cmd t.slots then
      return ⟨m,args,ts,y,n,by rw [ok.1]; exact loc,ok.2.1,ok.2.2⟩
    else none
  | _ => none

def Visit.next (v : Visit p q pt c) (tag : Bool) : Point :=
  ⟨if tag then v.yes else v.no,(walk p q pt).slots.restore v.args (c.outputs tag)⟩

theorem Visit.replies (v : Visit p q pt c) (profile : Profiles p)
    (ran : run (driver lib e) p q pt s log tag slots) :
    ∃ value xs, Initialized c.role value ∧ log = c.note s value :: xs ∧
      run (driver lib e) p q (v.next (c.tag value)) (s.after c value) xs tag slots := by
  have at_ := walked ran
  let t := walk p q pt
  have loc : prepareCall ((env s).slots t.slots) v.args [] = .ok (some ((env s).slots c.inputs,[])) := by
    have ok := (Adapter.Binding.whole env t.slots v.args).prepare s
    change prepareCall _ _ _ = .ok (some ((env s).slots (t.slots.gather v.args),[])) at ok
    rwa [v.gathered] at ok
  obtain ⟨xs,ys,b,vals,rfl,body,tail⟩ := at_.invoked v.loc loc v.method.found v.method.plain
  rw [initial s] at body
  obtain ⟨r,valid,rfl,rfl,got⟩ := v.method.result profile body
  refine ⟨r,_,valid,rfl,?_⟩
  let after_ := env (s.after c r)
  have width : v.args.length = (c.inputs).size := by simpa [Adapter.Template.gather] using congrArg Array.size v.gathered
  have filled := after_.restore_slots t.slots (c.outputs (c.tag r)) v.args (returned := vals) (by
    intro i lt
    rw [← result s valid] at got
    apply got.read
    simpa [Adapter.Env.slots,c.size,width] using lt)
  rw [v.fresh.same] at filled
  simp only [run,Visit.next,Transfer.Point.at,policy]
  rw [filled]
  exact tail

end Vive.C.Sync.Joined
