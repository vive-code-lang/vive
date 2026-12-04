-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Foreign.State
import ViveProofs.Renderer.Views.Group.Calls

/-! At an accepted preflight, the complete leaf and caller texts
    determine a unique raw argument vector and response continuation.
    The source step accepts precisely the declared external replies. -/
namespace ViveProofs.Renderer.Views.Foreign
open Vive Core Core.Reference Native.ViewC.Foreign
open Core.Native.ScalarC.Hosted (Writes ports produce)
open C.Views.Foreign (Input Output canonical)
open Group (Current Stack Related)
variable {p : Checked} {root symbol : String} {u : C.TranslationUnit} {reg : Catalog} {im : Image reg p root symbol u}
variable {notes : Core.Typing.Notes} {policy : RunPolicy} {scope : Interleaving.Addresses}
  {m before : Memory} {f : Native.ViewC.Group.Member p u.definitions} {start s : Slots}
  {pc : Nat} {c : C.Views.Slots} {loc : String} {ks : List Machine.Continuation} {ls : List C.Views.Program.Saved}
variable (typed : Core.Typing.WellTyped p root notes)
variable (cur : Current im notes policy scope m f start pc s c loc)
  (stack : Stack im notes policy scope m f start ks ls) (bounds : Interleaving.Confined scope before m)

variable {q : CheckedProc} {xs : List Nat} {ws : List CallWindow} {y z : Nat}
  (b : Binding reg u.declarations f loc q xs ws y z)
  (site : f.proc.code[pc]? = some (.step (.call q.decl.name [] xs ws) y z))
  {parents : List (Nat × ByteView)} (opened : prepareCall s xs ws = .ok (some (passed b s,parents)))

abbrev Src (p : Checked) (policy : RunPolicy) (reg : Catalog) (host : C.Views.Foreign.Host σ)
    (f : Machine.Frame) (ks : List Machine.Continuation) (m : Memory) (st : σ) :=
  Provider.Step p policy (oracle reg host) f ks m st

def answered (s : Slots) (parents : List (Nat × ByteView)) (r : Output) : Machine.Frame :=
  ⟨f.proc,if r.words.ok then y else z,Group.restored s xs parents (answer q (passed b s) r.words)⟩

include site opened in
theorem step_iff :
    Src p policy reg host ⟨f.proc,pc,s⟩ ks m st next final ↔
      ∃ r, host b.adapter.handler.body.symbol (request (profile q.decl) (passed b s) m) st r final ∧
        next = .next (answered b s parents r) ks (edited m r) := by
  have find_ : Machine.findProc p q.decl.name = .ok q := by rw [Machine.findProc,b.adapter.selected]
  constructor
  · intro src
    cases src with
    | ordinary raw =>
      simp [Machine.advance,site,opened,find_,b.adapter.external,bind,Except.bind,throw] at raw
    | foreign call =>
      cases call with
      | dispatch hit pre source leaf got =>
        cases Option.some.inj (site.symm.trans hit)
        cases Except.ok.inj (find_.symm.trans source)
        cases Option.some.inj (b.adapter.external.symm.trans leaf)
        rw [opened] at pre
        cases pre
        obtain ⟨ps,reply,form,given,rfl⟩ := got
        cases Option.some.inj (b.adapter.registered.symm.trans form)
        exact ⟨reply,given,rfl⟩
  · rintro ⟨r,given,rfl⟩
    exact .foreign (.dispatch (out := ⟨r.words.ok,answer q (passed b s) r.words,edited m r⟩)
      site opened find_ b.adapter.external ⟨_,r,b.adapter.registered,given,rfl⟩)

open C.Views.Foreign (effect pending continueWith)

abbrev continuation (values c : C.Views.Slots) (ls : List C.Views.Program.Saved) :=
  continueWith b.adapter.handler (C.Views.inherit values) b.site b.plan.routes f.worker c ls

theorem requested (allow : b.site.rejected (C.Views.lookup f.worker.vars c) = some false)
    (gathered : C.Views.Call.gather f.worker.vars c m.regions b.plan.routes = some values)
    (ok : b.adapter.handler.ready (C.Views.inherit values)) :
    effect u.definitions f.worker ⟨loc,c,m.regions⟩ ls =
      .query ⟨b.adapter.handler.body.symbol,b.adapter.handler.inputs (C.Views.inherit values) m.regions,continuation b values c ls⟩ := by
  have place : b.site.routes f.worker.vars b.adapter.handler.params = some b.plan.routes := b.plan.placed
  simp [effect,pending,b.found,b.unresolved,allow,guard,C.Views.Foreign.enter,b.adapter.resolved,place,gathered,ok]

private theorem missing {w : C.Views.Worker} {x : C.Views.Frame} (asked : pending texts w x = some call_) :
    C.Views.Program.advance (C.Views.Program.resolve texts) w x ls = .undefined := by
  unfold pending at asked
  obtain ⟨block,found,read⟩ := Option.bind_eq_some.mp asked
  cases block <;> try contradiction
  rename_i place
  cases h : C.Views.Program.resolve texts place.symbol with
  | some a => simp [h,guard] at read; cases read
  | none =>
    by_cases allow : place.rejected (C.Views.lookup w.vars x.slots) = some false
    · simp [C.Views.Program.advance,C.Views.Program.ordinary,found,C.Views.Program.enter,allow,h]
    · simp [guard,h,allow] at read; cases read

theorem ordinary {w : C.Views.Worker} {x : C.Views.Frame}
    (valid : C.Views.Program.advance (C.Views.Program.resolve texts) w x ls ≠ .undefined) :
    effect texts w x ls = .pure (C.Views.Program.advance (C.Views.Program.resolve texts) w x ls) := by
  unfold effect
  cases h : pending texts w x with
  | none => rfl
  | some site => exact (valid (missing h)).elim

end ViveProofs.Renderer.Views.Foreign
