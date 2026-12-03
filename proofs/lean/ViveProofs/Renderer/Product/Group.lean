-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Product.Source
import ViveProofs.Renderer.Product.Block
import ViveProofs.Renderer.Groups.Execution

/-! The paired product in a parsed worker takes exactly two Reference
transitions. Every other block, including a nested call, takes one. -/
namespace ViveProofs.Renderer.Product
open Vive.Core Reference Native Reference.Machine
open Vive.C.Scalar
open Renderer.Groups
open ScalarC.Product (Image)
variable {p : Checked} {u : Vive.C.TranslationUnit} {notes : Typing.Notes} {root symbol : String}
variable {policy : RunPolicy} {m : Memory} {store : Store}

theorem paired {initial : Slots} {img : ScalarC.Group.Image p root symbol u notes extra} {f : ScalarC.Group.Member p u.definitions}
    (choice : f.projected? (root,symbol) = none)
    (src : f.proc.code[pc]? = some ins) (tgt : f.worker.fetch (Vive.C.label pc) = some block)
    (h : ScalarC.Product.Point f.proc f.worker f.pcs ins block)
    (typed : Typing.WellTyped p root notes) (active : Active img policy f initial pc slots store)
    (stack : Stack img policy f initial parents saved_) :
    ∃ mid next, advance p policy ⟨f.proc,pc,slots⟩ parents m = .ok (.next mid parents m) ∧
      advance p policy mid parents m = .ok next ∧
      Related img policy m next (Program.step u.definitions f.worker ⟨Vive.C.label pc,store⟩ saved_) := by
  cases h with
  | pair found spec =>
    have cells := active.objects.full choice
    obtain ⟨_,_,left,right⟩ := Words.pair_reads spec.2.1 spec.2.2.1 (reads typed active.source src)
      active.source.supplied cells
    obtain ⟨_,one,two,ready,hist⟩ := source_steps (m := m) (stack := parents) typed active.source active.history src found left right
    obtain ⟨_,run,held⟩ := c_step (defs := u.definitions) (stack := saved_) tgt spec left right cells (indexedMember f).distinct
    rw [run]
    exact ⟨_,_,one,two,.next ⟨active.member,spec.1,ready,Cells.start held,hist⟩ stack⟩

theorem simulates (img : Image p root symbol u notes) (typed : Typing.WellTyped p root notes) :
    Simulates img policy m 2 := by
  intro f initial pc slots store parents saved_ active stack
  cases choice : f.projected? (root,symbol) with
  | some leaf =>
    obtain ⟨_,step_,rel⟩ := projected choice typed active stack
    exact ⟨1,_,by decide,by decide,.step step_ .refl,rel⟩
  | none =>
    obtain ⟨i,b,src,tgt,rs⟩ := img.blocks f active.member choice pc active.atPC
    rcases rs with h|h
    · obtain ⟨_,step_,rel⟩ := ordinary choice src tgt h typed active stack
      exact ⟨1,_,by decide,by decide,.step step_ .refl,rel⟩
    obtain ⟨_,_,one,two,rel⟩ := paired (m := m) choice src tgt h typed active stack
    exact ⟨2,_,by decide,by decide,.step one (.step two .refl),rel⟩

/-- Every finite budget of the executable C interpreter agrees with
    a Reference budget from one to two times as large. -/
theorem validated_result (img : Image p root symbol u notes) (typed : Typing.WellTyped p root notes)
    (has : Workers.Initialized img.root.proc (entrySlots img.root.proc args))
    (cells : Stored img.root store (entrySlots img.root.proc args)) (fuel : Nat) :
    ∃ n, fuel ≤ n ∧ n ≤ fuel*2 ∧
      Agreement img m (exec p policy n (frame img.root.proc args) [] m) (Program.invoke u.definitions symbol fuel store) :=
  result_within img typed (by decide) (simulates img typed) has cells fuel

end ViveProofs.Renderer.Product
