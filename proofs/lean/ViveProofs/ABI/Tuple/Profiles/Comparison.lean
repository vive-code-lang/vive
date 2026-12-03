-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Profiles.Publication
import ViveProofs.Renderer.Motion.Combined.Called
import ViveProofs.ABI.Tuple.Image

/-! The private slots introduced by a fast loop can be forgotten
    before its wrapper reads the tuple. Every result local is a
    visible formal passed by address. -/
namespace ViveProofs.ABI.Tuple.Profiles
open Vive.C.Scalar
open Vive.C.Scalar.Scoped (frame)
variable {a : TupleAdapter} {h c : Worker} {hs cs : List String} {values : Vive.Compiler.ValueABI.Words}

private theorem parameters (calls : a.Calls c) (arity : a.inputs.length = n) : Renderer.Motion.Inputs c (args values n) := by
  intro i hit
  have mode : (c.params.map Variable.mode)[i]? = some (.u64,false) := by simpa only [List.getElem?_map] using hit
  rw [calls.2] at mode
  have inside : i < n := by
    by_cases bad : i < n
    · exact bad
    have past : (a.inputs.map Variable.mode).length ≤ i := by simpa [arity] using Nat.le_of_not_gt bad
    rw [List.getElem?_append_right past,List.getElem?_replicate] at mode
    split at mode <;> contradiction
  exact ⟨values i,by simp [args,inside,List.getElem_range]⟩

private theorem preserved (calls : a.Calls c) : a.fields ((frame h c).cut s) = a.fields s := by
  apply Renderer.Shared.Tuple.gather
  intro i hi
  obtain ⟨_,slot,_⟩ := Renderer.Shared.Tuple.formal calls hi
  have visible := Renderer.Scoped.parameter (h := h) (c := c) i (List.getElem?_eq_some_iff.mp slot).1
  simp only [Scoped.View.cut,Scoped.clip,visible,↓reduceIte]

variable (u : Motion.Combined.Units hs cs) (hot : Worker.resolve hs a.target = some h)
  (cold : Worker.resolve cs a.target = some c) (calls : a.Calls c)
include u hot cold calls

theorem valid : a.Calls h := by
  obtain ⟨pair⟩ := Renderer.Profiles.paired u hot cold
  obtain ⟨m,⟨p⟩,⟨v⟩⟩ := Motion.Combined.worker pair
  rwa [TupleAdapter.Calls,p.named,p.extends_.1,v.named,v.params]

theorem comparison (arity : a.inputs.length = n) :
    Agreement (fun k => a.invoke h (args values n) dst caller k hs) (fun k => a.invoke c (args values n) dst caller k cs) := by
  have inputs := parameters (values := values) calls arity
  apply invoke (cut := (frame h c).cut) (valid u hot cold calls) calls _ (fun _ => preserved calls)
  constructor
  · intro b out
    simpa only [machine,Program.invoke,Program.start,hot,cold] using
      Renderer.Motion.Combined.called_iff (ok := b) (dest := out) u hot cold inputs
  · intro ok k
    have safe : ∀ k, Program.invoke cs a.target k (c.storage (args values n)) ≠ .undefined := by
      simpa only [machine,Program.invoke,Program.start,cold] using ok
    simpa only [machine,Program.invoke,Program.start,hot] using Renderer.Motion.Combined.no_undefined (n := k) u hot cold inputs safe

end ViveProofs.ABI.Tuple.Profiles
