-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Lane.State
import Vive.Core.Reference.Library.Dialogue.Worker
import Vive.Core.Reference.Provider.Calls.Arena

/-! A task callback consumes its input on either exit and returns
    exactly one payload. Isolation and frame certificates discharge
    the assumptions about its actual invocation and result slots. -/
namespace Vive.Core.Reference.Library.TaskGroup.Lane

open FrameOccupancy.Composition (Inputs)
open Dialogue (Method)
open Provider.Calls (avoidsArenas)
variable {f : Method p dst}

def route (d : Proc) :=
  ∀ ok, d.args[0]?.any (fun a => !d.liveOnExit ok a) ∧
    d.args[if ok then 1 else 2]?.any (d.liveOnExit ok) ∧
    d.args[if ok then 2 else 1]?.any (fun a => !d.liveOnExit ok a)

instance : Decidable (route d) := by unfold route; infer_instance

structure Worker (source : Program) (f : Method p dst) extends Dialogue.Worker source f where
  clean : avoidsArenas p isolated.restrictions
  exits : route f.proc.decl

def worker? (source : Program) (f : Method p dst) : Option (Worker source f) := do
  let body ← Dialogue.worker? source f
  if h : avoidsArenas p body.isolated.restrictions ∧ route f.proc.decl then some ⟨body,h.1,h.2⟩ else none

def suitable (f : Method p dst) (job : Value) := Inputs p.records f.proc.decl (workArgs job)

def computes (f : Method p dst) : Callback := fun policy job m ok v mem =>
  ∃ fuel, Returns p policy fuel (Machine.frame f.proc (workArgs job)) m ok (worked ok v) mem

private theorem three {xs : Slots} (enough : 3 ≤ xs.size) (fst : xs[0]! = a) (snd : xs[1]! = b) (thd : xs[2]! = c) :
    Prefix #[a,b,c] xs := by
  have h0 : 0 < xs.size := by omega
  have h1 : 1 < xs.size := by omega
  have h2 : 2 < xs.size := by omega
  simp only [getElem!_pos xs 0 h0,getElem!_pos xs 1 h1,getElem!_pos xs 2 h2] at fst snd thd
  apply List.ext_getElem?
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl|rfl|rfl|last
  · simp [List.getElem?_take,h0,fst]
  · simp [List.getElem?_take,h1,snd]
  · simp [List.getElem?_take,h2,thd]
  · simp [List.getElem?_take,show ¬ i < 3 by omega,List.getElem?_eq_none (show [a,b,c].length ≤ i from last)]

theorem Worker.effect (w : Worker source f) (valid : suitable f job)
    (run : dst.invoke p policy oracle (workArgs job) m h stop mem k) :
    ∃ ok v, ReturnsAs stop ok (worked ok v) ∧ computes f policy job m ok v mem ∧ mem.arenas = m.arenas ∧ k = h := by
  rw [f.invocation] at run
  obtain ⟨ok,slots,rfl,result⟩ := w.toWorker.returns valid run
  obtain ⟨rfl,fuel,ran⟩ := w.toWorker.pure_iff.mp run
  obtain ⟨first,full,empty⟩ := w.exits ok
  obtain ⟨v,got⟩ := Dialogue.slot result full
  have used := Dialogue.vacant result first
  have spare := Dialogue.vacant result empty
  have enough : 3 ≤ slots.size := by
    have len := valid.arity
    change 3 = f.proc.decl.args.length at len
    rw [result.size]
    simp [Proc.slots,←len]
  have out : Prefix (worked ok v) slots := by
    cases ok
    · exact three enough used spare got
    · exact three enough used got spare
  exact ⟨ok,v,⟨_,rfl,out⟩,⟨fuel,slots,ran,out⟩,(w.isolated.arenas f.selected w.clean ran).1,rfl⟩

end Vive.Core.Reference.Library.TaskGroup.Lane
