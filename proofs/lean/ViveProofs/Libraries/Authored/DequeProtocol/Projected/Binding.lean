-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeProtocol.Projected.Order
import ViveProofs.Libraries.Authored.DequeProtocol.Reply

/-! Recognize the search, both of its refusal paths and every selected
    worker. Client calls must establish the transitions specified here. -/
namespace ViveProofs.Libraries.Authored.DequeProtocol.Projected
open Vive.Core Reference Library Collection IndexedSort

inductive Disposal (p : Checked)
  | drop
  | call (worker : Target p) (fallible : Bool)

def Disposal.instr : Disposal p → Instr
  | .drop => .step (.drop 5) 8 8
  | .call w fallible => .step (.call w.name [] [1,5] []) 8 (if fallible then 3 else 8)

def Disposal.inspect (p : Checked) (q : CheckedProc) : Option (Disposal p) := do
  match (q.code[7]? : Option Instr) with
  | some (.step (.drop _) ..) => return .drop
  | some (.step (.call ..) _ no) => return .call (←target p q 7) (no == 3)
  | _ => none

def Disposal.settled (pol : RunPolicy) (key : Value) (s t : State) (ok : Bool) : Disposal p → Prop
  | .drop => ok=true ∧ t=⟨s.policy,Reference.release key s.mem⟩
  | .call w fallible => (ok=false → fallible=true) ∧ ∃ n, Returns p pol n
       (Machine.frame w.proc #[some s.policy,some key]) s.mem ok #[some t.policy,none] t.mem

def code (start probe project answer result : String) (settle : Instr) : List Instr :=
  [.step (.call start [] [0,7] []) 1 1,
   .step (.call probe [] [0,7,8,9] []) 2 11,
   .jump 5,.step (.drop 8) 4 4,.ret false,
   .step (.call project [] [1,9,2,5,6] []) 6 16,
   .step (.drop 9) 7 7,settle,
   .step (.call answer [] [0,8,6,7] []) 9 3,
   .step (.drop 6) 10 10,.jump 1,
   .jump 14,.step (.drop 7) 13 13,.ret false,
   .step (.call result [] [0,7,3,4] []) 15 12,.ret true,
   .step (.drop 9) 17 17,.jump 3]

structure Kernel (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) where
  start : Library.Worker p (Adapter.Implementation initial p)
  probe : Library.Worker p (Adapter.Implementation Search.probe p)
  project : Library.Worker p (fun w => Order.Kernel rs p w ty)
  settle : Disposal p
  answer : Library.Worker p (Adapter.Implementation (Reply.respond false) p)
  result : Library.Worker p (Adapter.Implementation Search.result p)
  body : Body q (code start.name probe.name project.name answer.name result.name settle.instr) 5

def inspect (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Option (Kernel rs p q ty) := do
  let start ← Library.Worker.find? p q 0 (begin? p)
  let probe ← Library.Worker.find? p q 1 (probe? p)
  let project ← Library.Worker.find? p q 5 (fun w => Order.inspect rs p w ty)
  let settle ← Disposal.inspect p q
  let answer ← Library.Worker.find? p q 8 (respond? false p)
  let result ← Library.Worker.find? p q 14 (result? p)
  let b ← body? q (code start.name probe.name project.name answer.name result.name settle.instr) 5
  return ⟨start,probe,project,settle,answer,result,b.down⟩

abbrev Kernel.key (g : Kernel rs p q ty) := g.project.cert.compare.key

variable (g : Kernel rs p q ty) (r : Ring.Request) (f : Model g.key needle σ)

def permits (x : σ) (i : Nat) : Visit g.key needle σ → Prop
  | .refused t => g.project.cert.fallible=true ∧
      Order.delivered g.project.cert r.policy (r.ring.at_ i) (f.observe x) t none
  | .acquired t key next =>
      Order.delivered g.project.cert r.policy (r.ring.at_ i) (f.observe x) t key.value ∧
      match next with
      | .error u => g.settle.settled r.policy key.value t u false
      | .ok y => g.settle.settled r.policy key.value t (f.observe y) true

structure Premises : Prop where
  ready : g.key.Ready needle
  callbacks : ∀ x i, i<r.ring.len → permits g r f x i (f.visit x i)

end ViveProofs.Libraries.Authored.DequeProtocol.Projected
