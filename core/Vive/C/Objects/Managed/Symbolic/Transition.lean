-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Symbolic.Instructions
import Vive.C.Objects.Managed.Symbolic.Invocations
import Vive.C.Objects.Managed.Symbolic.Simulation

namespace Vive.C.Objects.Managed.Symbolic
open Service.Body
open Service.Body.Objects
open Vive.C.Storage (Types Location Data)

abbrev S := Worker.State

def state (e : Env) (x : S) : S := (status e x.1,x.2)

private theorem attempts (n : Nat) (h : Through (status e) s t) :
    Through (state e) (s.map (·,n)) (t.map (·,n)) := by
  cases r : s
  · exact Through.failed
  · rw [h r]
    apply Through.returns
    rfl

def request (a : Active) (b : Vive.C.Storage.Block) (n : Nat) := Worker.request (localContext true a.frame) a.world b n

theorem requested : Through id (request a b n) (Worker.request (context true a.frame) (fill e a.world) b n) := by
  intro v used
  obtain ⟨⟨kind,count⟩,args,rest⟩ := Option.bind_eq_some.mp used
  obtain ⟨⟨x,w⟩,go,rest⟩ := Option.bind_eq_some.mp rest
  have go' := Vive.C.Storage.Transport.Lifts.runOne (argument (e:=e) _ _) go
  exact Option.bind_eq_some.mpr ⟨_,args,Option.bind_eq_some.mpr ⟨_,go',rest⟩⟩

def forward (k : Nat) (defs : Definitions) (a : Active) (attempt : Nat) : Last → Managed.Action S
  | .ret n => .next (some (ret a n,attempt))
  | .invoke c => .next ((call defs a c).map (·,attempt))
  | .structured b =>
    if b.calls (fun n => (resize? n).isSome) then
      match request a b attempt with
      | some d => ask d (fun ok => (execute k a b ok).map (·,d.after))
      | none => .next none
    else .next ((execute k a b true).map (·,attempt))
  | _ => .next none

def step (k : Nat) (defs : Definitions) : S → Managed.Action S
  | (.active a,n) =>
    match a.toThread.fetch with
    | none => .next none
    | some block =>
      match block.before.foldlM before a with
      | none => .next none
      | some next => forward k defs next n block.last
  | _ => .next none

private theorem carries (band : Above k e) (site : (active e a).toThread.fetch = some b)
    (setup : b.before.foldlM Prefix.run (active e a) = some (active e s)) :
    Agrees (state e) (forward k defs s n b.last) (Worker.step defs (.active (active e a),n)) := by
  simp only [Worker.step,Service.Body.step,site,setup]
  cases h : b.last <;> try exact Agrees.missed
  case ret code =>
    simp only [forward,Service.Body.transfer,ret_same]
    apply Agrees.next
    apply Through.returns
    rfl
  case invoke c =>
    exact .next (attempts n call_to)
  case structured code =>
    simp only [forward,Service.Body.transfer,Objects.run]
    split
    · cases d : request s code n
      · exact .missed
      · rename_i size_
        have actual := requested (e:=e) d
        have hit : Worker.demand (active e a) n = some size_ := by
          simp [Worker.demand,site,setup,h]
          exact actual
        simp only [hit]
        exact Agrees.ask fun _ => attempts _ (execute_to band code)
    · exact .next (attempts _ (execute_to band code))

theorem aligned (band : Above k e) (x : S) : Agrees (state e) (step k defs x) (Worker.step defs (state e x)) := by
  rcases x with ⟨a,n⟩
  cases a with
  | waiting _ | returned _ _ _ => exact Agrees.missed
  | active a =>
    rw [step]
    cases fetch : a.toThread.fetch
    · exact Agrees.missed
    rename_i b
    simp only
    cases pre : b.before.foldlM before a
    · exact Agrees.missed
    · exact carries band fetch (begin_ b.before pre)

end Vive.C.Objects.Managed.Symbolic
