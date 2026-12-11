-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Provider
import Vive.C.Sync.Workers.Paths

/-! For every admitted operation, the parsed private worker and its staged external adapter complete through the supplied runtime implementation. The resulting journal contains exactly that raw operation with the provided values, and its physical result contains the fields of the live source values. -/
namespace Vive.C.Sync.Workers

open Callback.Workers (Supplies Offer Map)
open Atomic (Allocator State Outcome)

def invoke (u : TranslationUnit) (sym : String) (r : Role) (names : Names) (text : String)
    (a : Allocator) (h : State) (fuel : Nat) (x y z : UInt64) :=
  Callback.Workers.exec (Callback.Workers.linked u) (host text a h) Callback.Workers.concrete fuel sym
    (signature r names) (frame r x y z none false)

def expected (r : Role) (x y z : UInt64) (v : Atomic.Reply) : Callback.Workers.Answer UInt64 Views.Descriptor :=
  answer r id x y z v.ok (choice r v) v.output

variable {a : Allocator} {h : State} {out : Outcome} {r : Role}

theorem Passed.exec (code : Passed (Callback.Workers.linked u) sym r ns) (checked : Atomic.Checked text)
    (ran : Atomic.run text h.heap (r.request x y z (a h)) = some out) (enough : Callback.Workers.budget (Callback.Workers.linked u) ≤ fuel) :
    invoke u sym r ns text a h fuel x y z = some (expected r x y z out.reply) := by
  obtain ⟨wrote,flag⟩ := Atomic.Public.initializes checked ran
  rw [r.operation] at wrote flag
  obtain ⟨ok,val⟩ := selects (x := x) (y := y) (z := z) wrote flag
  let v := out.reply
  let b := choice r v
  let e := point x y z (v.output.getD 0)
  let route := path sym r ns b
  have verified : route.check (Callback.Workers.linked u) := by
    unfold route
    cases b <;> first | exact code.1 | exact code.2
  have got := posted ran
  have supply : Supplies e route.offer (host text a h) := by
    intro t hit
    cases hit
    simp [route,path,response,Map.result,e,b,v,point_issue,ok,val,host,got]
  have go := route.exec verified (test r v) supply enough
  simp [Callback.Workers.Path.answer,route,path,Map.answer,Map.result,Map.leaf,response,result,
    b,v,point_frame,point_issue,ok,val] at go
  exact go

/-- The input and reply in the caller journal are precisely the ones
    that advance the supplied runtime to the indicated post-state. -/
def Completed (u : TranslationUnit) (sym : String) (r : Role) (names : Names) (text : String)
    (a : Allocator) (h : State) (x y z : UInt64) (out : Outcome) :=
  let journal := response r id x y z out.reply.ok out.reply.output
  service text a h journal.symbol (modes r.primitive) journal.slots = some (journal.returned,h.next out) ∧
    ∀ fuel, Callback.Workers.budget (Callback.Workers.linked u) ≤ fuel → invoke u sym r names text a h fuel x y z = some (expected r x y z out.reply)

theorem Passed.completed (code : Passed (Callback.Workers.linked u) sym r ns) (checked : Atomic.Checked text)
    (ran : Atomic.run text h.heap (r.request x y z (a h)) = some out) : Completed u sym r ns text a h x y z out :=
  ⟨posted ran,fun _ enough => code.exec checked ran enough⟩

end Vive.C.Sync.Workers
