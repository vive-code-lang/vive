-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Program
import ViveProofs.Renderer.Peeling.Transfer

/-! Every active object in a C worker has its declared storage type.
    Suspended callers retain the types of their borrowed cells across
    the complete nested invocation. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar
open Program (Saved)
variable {w : Worker} {cur : Exit} {stack : List Saved}
variable {read : Worker.Resolver}

inductive Pending : Kinds → List Saved → Prop where
  | empty : Pending ks []
  | waiting (typed : Declared parent store) (ready : Corresponds site parent.address store child)
      (rest : Pending (kinds store) parents) : Pending child (⟨parent,store,site⟩::parents)

def Typed : Program.State → Prop
  | .running w cur stack => Declared w cur.store ∧ Pending (kinds cur.store) stack
  | _ => True

theorem fresh (w : Worker) (xs : List Int) : Typed (.running w ⟨w.entry,w.storage xs⟩ []) :=
  ⟨storage w xs,.empty⟩

theorem value (start : Typed (.running w cur stack)) (same : kinds next.store = kinds cur.store) :
    Typed (.running w next stack) := by
  exact ⟨same.trans start.1,same.symm ▸ start.2⟩

private theorem entering (start : Typed (.running w cur stack)) :
    Typed (Program.enter xs site w cur.store stack read) := by
  cases hit : read site.symbol with
  | none => simp [Program.enter,hit,Typed]
  | some child =>
    simp only [Program.enter, Program.enterWith, hit]
    cases got : site.enter child.params (child.storage []) w.address cur.store with
    | none => exact .intro
    | some cells => exact ⟨initialized got,.waiting start.1 (restorable got) start.2⟩

private theorem leaving (saved : Pending (kinds child) parents) : Typed (Program.finish flag child parents) := by
  cases saved with
  | empty => exact .intro
  | waiting init ready tail =>
    have ok := returned ready
    exact ⟨ok.trans init,ok.symm ▸ tail⟩

theorem step (start : Typed (.running w cur stack)) : Typed (Program.step xs w cur stack ops resolver) := by
  cases hit : w.fetch cur.label with
  | none => simp [Program.step,hit,Typed]
  | some b =>
    simp only [Program.step,hit]
    cases b with
    | ret ok => exact leaving start.2
    | call site => exact entering start
    | transfer f =>
      simp only []
      cases h : f.exec w.address cur.store ops with
      | none => exact .intro
      | some _ => exact value start (types h)

theorem run (start : Typed state) : Typed (Program.run xs n state ops resolver) := by
  induction n generalizing state with
  | zero => exact start
  | succ n ih =>
    cases state with
    | returned | undefined => exact start
    | running => exact ih (step start)

end ViveProofs.Renderer.Peeling
