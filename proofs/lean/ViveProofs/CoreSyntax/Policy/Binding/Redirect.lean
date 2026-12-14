-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Binding.Relation
import ViveProofs.CoreSyntax.Call.Invocation
import ViveProofs.CoreSyntax.Linked.Sites
import ViveProofs.Diagnostics.Captured.Targets
import Vive.Core.Check.Dispatch

/-! A provider forwarding worker replaces only a selected target.
    Its input cut, continuation and attached policy can be traced
    back to the original structured or textual invocation. -/
namespace ViveProofs.CoreSyntax.Policy.Binding
open Vive.Core Check
open Vive.Source (Invocation Instruction)
open Transport (Direct metadata)

inductive Rekey (ln : Line) : Line → Prop where
  | same : Rekey ln ln
  | changed : Rekey ln (retargetWorker key ln)

private def target (key old : String) := key ++ old.drop (Vive.Source.Targets.name old).length

private theorem unmarked (h : (Vive.Source.statement ws).1 = none) : Diagnostics.Captured.command ws = ws := by
  cases ws with
  | nil => rfl
  | cons x xs =>
    by_cases label : x.endsWith ":" <;> simp [Vive.Source.statement,Diagnostics.Captured.command,label] at *

private theorem text (key : String) (shape : ln.content = .text ("call" :: name :: args)) :
    ∃ dst, (retargetWorker key ln).content = .text ("call" :: dst :: args) := by
  let words := (Vive.Source.Targets.mapM ("call" :: name :: args) (fun _ => pure key) : Id _).run
  have rel : Diagnostics.Captured.Same ("call" :: name :: args) words := Diagnostics.Captured.application ..
  have mark : Vive.Source.statement ("call" :: name :: args) = (none,"call" :: name :: args) :=
    Body.statement_plain (by decide)
  obtain ⟨dst,eq⟩ := rel.target_call (k:="call") (.inl (by simp)) (congrArg Prod.snd mark)
  rw [unmarked (rel.mark.trans (congrArg Prod.fst mark))] at eq
  refine ⟨dst,?_⟩
  rw [retargetWorker,shape]
  change Instruction.text words = _
  rw [eq]

private theorem structured (shape : ln.content = .invoke c) :
    (retargetWorker key ln).content = .invoke {c with target := target key c.target} := by
  simp [retargetWorker,shape,Vive.Source.Targets.mapInstruction,Vive.Source.Targets.mapName,
    Linked.TargetPositions.spelling,Id.run,target]

theorem Rekey.direct (r : Rekey a b) (plain : Direct a) : Direct b := by
  cases r with
  | same => exact plain
  | @changed key => cases plain with
    | text eq => obtain ⟨_,prior⟩ := text key eq; exact .text prior
    | call eq => exact .call (structured eq)

/-- A redirected launch is local. Its adapter carries the exact private
    grants, so together they reconstruct every item of source metadata. -/
theorem redirected (key name : String) (leaf caller : Proc) (a : Line) :
    let launch := retargetWorker key a
    let worker := providerWorker key name leaf caller a
    launch.issuers = #[] ∧
      worker.body[0]?.map (fun call => metadata {launch with issuers := call.issuers}) = some (metadata a) :=
  ⟨rfl,rfl⟩

theorem Rekey.sameLine (r : Rekey a b) : metadata {b with issuers := a.issuers} = metadata a := by
  cases r <;> rfl

theorem called (ok : ln.content.call? = .ok (some inv)) : Direct ln := by
  cases h : ln.content with
  | invoke c => exact .call h
  | supplied _ => rw [h] at ok; cases Except.ok.inj ok
  | text ws =>
    rw [h] at ok
    obtain ⟨_,shape,_⟩ := Call.call_iff.mp ok
    exact .text (by rw [h,shape])

private theorem application (ok : (Instruction.text ("call"::a::args)).call? = .ok (some inv)) (b) :
    (Instruction.text ("call"::b::args)).call? = .ok (some {inv with target := b}) := by
  obtain ⟨ws,shape,ok,bind_⟩ := Call.call_iff.mp ok
  have tail_ := (List.cons.inj (List.cons.inj shape).2).2
  exact Call.call_iff.mpr ⟨ws,by rw [tail_],ok,bind_⟩

theorem Rekey.forward (r : Rekey a b) (read : a.content.call? = .ok (some c)) :
    ∃ inv, b.content.call? = .ok (some inv) ∧ c.binding = inv.binding ∧ c.edge = inv.edge := by
  cases r with
  | same => exact ⟨c,read,rfl,rfl⟩
  | @changed key => cases called read with
    | @call sent eq =>
      rw [eq] at read
      cases Option.some.inj (Except.ok.inj read)
      rw [structured eq]
      exact ⟨{c with target := target key c.target},rfl,rfl,rfl⟩
    | text eq =>
      obtain ⟨name,place⟩ := text key eq
      rw [eq] at read
      rw [place]
      exact ⟨{c with target := name},application read name,rfl,rfl⟩

theorem Rekey.original (r : Rekey a b) (plain : Direct a) (got : b.content.call? = .ok (some inv)) :
    ∃ c, a.content.call? = .ok (some c) ∧ c.binding = inv.binding ∧ c.edge = inv.edge := by
  cases r with
  | same => exact ⟨inv,got,rfl,rfl⟩
  | @changed key => cases plain with
    | @call sent eq =>
      rw [structured eq] at got
      cases Option.some.inj (Except.ok.inj got)
      exact ⟨sent,by rw [eq]; rfl,rfl,rfl⟩
    | @text name args eq =>
      obtain ⟨_,prior⟩ := text key eq
      rw [prior] at got
      rw [eq]
      exact ⟨{inv with target := name},application got name,rfl,rfl⟩

end ViveProofs.CoreSyntax.Policy.Binding
