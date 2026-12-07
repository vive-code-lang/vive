-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ResultTables.Block
import ViveProofs.Renderer.Product.Group

/-! Relate the original instructions to the packed, parsed C body
    under a caller stack. Other blocks can use the ordinary or paired
    product rules. -/
namespace ViveProofs.Renderer.ResultTables
open Vive.Core Reference Native Reference.Machine
open Vive.C.Scalar
open Renderer.Groups
open ScalarC.Results (Image)
variable {p : Checked} {u : Vive.C.TranslationUnit} {notes : Typing.Notes} {root symbol : String}
variable {policy : RunPolicy} {m : Memory} {store : Store}

theorem lookup {initial : Slots} {img : ScalarC.Group.Image p root symbol u notes extra} {f : ScalarC.Group.Member p u.definitions}
    (choice : f.projected? (root,symbol) = none) (tgt : f.worker.fetch (Vive.C.label pc) = some block)
    (h : ScalarC.Results.Point f.proc f.worker f.pcs pc block)
    (typed : Typing.WellTyped p root notes) (active : Active img policy f initial pc slots store)
    (stack : Stack img policy f initial parents saved_) :
    ∃ n next, 0 < n ∧ n ≤ f.proc.code.size ∧ Steps p policy (.next ⟨f.proc,pc,slots⟩ parents m) n next ∧
      Related img policy m next (Program.step u.definitions f.worker ⟨Vive.C.label pc,store⟩ saved_) := by
  cases h with
  | lookup claim size input word outputs =>
    have cells := active.objects.full choice
    obtain ⟨key,read,_⟩ := cells.word input word (reads claim typed active.source (cells.bound input))
    obtain ⟨n,last,pos,limit,ends,steps,ready,hist⟩ :=
      source_steps (m:=m) (stack:=parents) claim typed active.source active.history read
    obtain ⟨_,run,held⟩ := c_step (defs:=u.definitions) (stack:=saved_) tgt size input word outputs read cells (indexedMember f).distinct
    rw [run]
    refine ⟨n,_,pos,limit,steps,?_⟩
    cases ends with
    | block atPC same => exact .next ⟨active.member,atPC,ready,Cells.start held,hist⟩ stack _ same
    | ret seen site dest done =>
      obtain ⟨_,step_,rel⟩ := returningFrom (m:=m) typed ready (Cells.start held) hist (returns_at _ seen dest) stack site
      exact .one step_ (by simpa only [Program.step,done] using rel)

theorem simulates (img : Image size p root symbol u notes) (typed : Typing.WellTyped p root notes) :
    Simulates img policy m (max 2 size) := by
  intro f initial pc slots store parents saved_ active stack
  cases choice : f.projected? (root,symbol) with
  | some leaf =>
    obtain ⟨_,step_,rel⟩ := projected choice typed active stack
    exact ⟨1,_,by decide,by omega,.step step_ .refl,rel⟩
  | none =>
    obtain ⟨i,b,src,tgt,rs⟩ := img.blocks f active.member choice pc active.atPC
    rcases rs with h|h|⟨width,h⟩
    · obtain ⟨_,step_,rel⟩ := ordinary choice src tgt h typed active stack
      exact ⟨1,_,by decide,by omega,.step step_ .refl,rel⟩
    · obtain ⟨_,_,one,two,rel⟩ := Product.paired (m:=m) choice src tgt h typed active stack
      exact ⟨2,_,by decide,by omega,.step one (.step two .refl),rel⟩
    · obtain ⟨n,next,pos,limit,steps,rel⟩ := lookup (m:=m) choice tgt h typed active stack
      exact ⟨n,next,pos,by omega,steps,rel⟩

theorem validated_result (img : Image size p root symbol u notes) (typed : Typing.WellTyped p root notes)
    (has : Workers.Initialized img.root.proc (entrySlots img.root.proc args))
    (cells : Stored img.root store (entrySlots img.root.proc args)) (fuel : Nat) :
    ∃ n, fuel ≤ n ∧ n ≤ fuel*(max 2 size) ∧
      Agreement img m (exec p policy n (frame img.root.proc args) [] m) (Program.invoke u.definitions symbol fuel store) :=
  result_within img typed (by omega) (simulates img typed) has cells fuel

end ViveProofs.Renderer.ResultTables
