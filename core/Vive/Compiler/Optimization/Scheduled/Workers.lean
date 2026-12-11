-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Linked
import Vive.Compiler.Optimization.Scheduled.Plan
import Vive.Compiler.Optimization.Banks.Dispatch

/-! Check every worker that can receive an actual frame. The
public operational comparison requires scheduler dispatch in both
selected graphs. -/
namespace Vive.Compiler.Optimization.Scheduled
open Core Reference

structure Worker (p q : Checked) (names : Names) (name : String) where
  before : CheckedProc
  after : CheckedProc
  source : p.findProc? name = some before
  target : q.findProc? name = some after
  local_ : before.decl.nativeLeaf = none
  body : Body p names before after

theorem Worker.member (w : Worker p q names n) : w.before ∈ p.procs :=
  List.mem_of_find?_eq_some (show p.procs.find? (·.decl.name == n) = some w.before by simpa using w.source)

def read (p q : Checked) (names : Names) (name : String) : Option (Worker p q names name) :=
  match l : p.findProc? name,r : q.findProc? name with
  | some a,some b =>
    if leaf : a.decl.nativeLeaf = none then
      (checkBody p names a b).map fun h => ⟨a,b,l,r,leaf,h.down⟩
    else none
  | _,_ => none

def Linked (p q : Checked) (names : Names) : Prop :=
  ∀ m ∈ names.entries, ∃ w : Worker p q names m.1, w.before.decl.args.length = m.2

structure Certificate (p q : Checked) (name : String) (replay := false) where
  original : Banks.scheduled p
  prepared : Banks.scheduled q
  names : Names
  mode : names.replay = replay
  supported : Required p name names
  worker : Worker p q names name
  linked : Linked p q names

private def selectWith (p q : Checked) (name : String) (sched : Banks.scheduled p ∧ Banks.scheduled q)
    (names : Names) (need : Required p name names) : Option (Certificate p q name names.replay) := do
  let worker ← read p q names name
  -- The entry can also receive calls. Reuse its body proof while still
  -- checking its incoming arity against each listed signature.
  let lookup := fun n =>
    if same : name = n then some (same ▸ worker) else read p q names n
  if h : ∀ m ∈ names.entries, (lookup m.1).map (·.before.decl.args.length) = some m.2 then
    return ⟨sched.1,sched.2,names,rfl,need,worker,by
      intro m member
      obtain ⟨w,_,arity⟩ := Option.map_eq_some'.mp (h m member)
      exact ⟨w,arity⟩⟩
  none

def select (p q : Checked) (name : String) (replay := false) : Option (Certificate p q name replay) :=
  if sched : Banks.scheduled p ∧ Banks.scheduled q then
    let entries := q.procs.map fun c => (c.decl.name,c.decl.args.length)
    selectWith p q name sched ⟨entries,false,replay⟩ (fun h => by cases h) <|> do
      let proof ← (Interleaving.Hosted.certify p.declarations p name).toOption
      selectWith p q name sched ⟨entries,true,replay⟩ fun _ => ⟨proof⟩
  else none

end Vive.Compiler.Optimization.Scheduled
