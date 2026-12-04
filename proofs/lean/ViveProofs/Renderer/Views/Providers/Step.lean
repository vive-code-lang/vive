-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Providers.Resume
import ViveProofs.Renderer.Views.Ambient.Match
import Vive.Core.Native.ViewC.Providers.Protocol
import ViveProofs.Renderer.Views.Group.Execution

/-! An ordinary byte-worker transition executes locally. At a
    provider site the two machines send identical requests and
    resume with related frames for each supplied response. -/
namespace ViveProofs.Renderer.Views.CountedLoop
open Vive C.Views C.Views.Counted

theorem Tracked.no_call {w : C.Views.Worker} {f : Frame} (h : Tracked c w f) :
    ∀ call_, w.fetch f.label ≠ some (.call call_) := by
  obtain ⟨_,_,_,_,h⟩ := h
  obtain ⟨raw,hit⟩ := Option.isSome_iff_exists.mp h.inside
  have fetched : w.fetch f.label = some (c.loop.project f.label raw).block := (site h.shape hit).1
  rw [fetched]
  cases c.loop.project f.label raw <;> intro _ impossible <;> cases impossible

end ViveProofs.Renderer.Views.CountedLoop

namespace ViveProofs.Renderer.Views.Paint
open Vive C.Views C.Views.Paint

theorem no_call {w : C.Views.Worker} (track : Tracked w c f state) :
    ∀ call_, w.fetch state.label ≠ some (.call call_) := by
  obtain ⟨r,i,h,rfl⟩ := track
  have line : w.fetch (shadow r i c f).label = some (r.row c.job.plan c.phase).block := h.shape c.phase
  rw [line]
  cases r.row c.job.plan c.phase <;> intro _ impossible <;> cases impossible

end ViveProofs.Renderer.Views.Paint

namespace ViveProofs.Renderer.Views.Scan
open Vive C.Views C.Views.Scan

theorem no_call {w : C.Views.Worker} (track : Tracked w ks c f state) :
    ∀ call_, w.fetch state.label ≠ some (.call call_) := by
  obtain ⟨_,linked_⟩ := track
  cases linked_ with
  | done finish same =>
    cases finish with
    | ret fetch => rw [fetch]; intro _ bad; cases bad
    | put fetch _ => rw [fetch]; intro _ bad; cases bad
  | @active c p g real target loc m h =>
    rw [h.line]
    cases p.row c.job.plan c.phase.point <;> intro _ bad <;> cases bad

end ViveProofs.Renderer.Views.Scan

namespace ViveProofs.Renderer.Views.Providers
open Vive Core Core.Reference Native.ViewC.Providers
open C.Views.Foreign (Protocol)
open Group (Current Stack Related)
variable {p : Checked} {root symbol : String} {u : C.TranslationUnit}
variable {v : Protocol} {src : Checked} {im : Workers v src p root symbol u}
variable {notes : Core.Typing.Notes} {policy : RunPolicy} {scope : Interleaving.Addresses}
  {m before : Memory} {f : Native.ViewC.Group.Member p u.definitions} {start s : Slots}
  {pc : Nat} {c : C.Views.Slots} {loc : String} {ks : List Machine.Continuation} {ls : List C.Views.Program.Saved}
variable (typed : Core.Typing.WellTyped p root notes)
variable {mode : Option (Native.ViewC.Projection.Body (root := root) .entire f)}
variable (cur : Current im notes policy scope m f start pc s c loc mode)
  (stack : Stack im notes policy scope m f start ks ls) (bounds : Interleaving.Confined scope before m)

open Hosted (Matched pure_match query_match)

theorem defined (h : Related im notes policy scope before source state) : state ≠ .undefined := by
  intro bad
  cases bad
  cases h

include typed in
private theorem localStep (site : f.proc.code[pc]? = some i)
    (land : Native.ViewC.Group.Landing (root := root) .entire im.all f pc i loc) : Group.Advances cur stack bounds := by
  simpa only [Group.AdvancesWith,Native.ViewC.Group.Fields.read,ViveProofs.Optimization.BitDemand.advance_whole] using
    Group.ordinaryStep typed cur stack bounds site land

include typed in
private theorem internalStep (h : C.Views.Program.ClosedAt (C.Views.Program.resolve u.definitions) f.worker loc) : Group.Advances cur stack bounds := by
  obtain ⟨_,_,ins,site,_,_,_⟩ := Typed.site typed cur.typed.position.reached
  rcases im.siteWith cur.member site cur.live with land | provided
  · exact localStep typed cur stack bounds site land
  · cases provided with | call _ _ _ given =>
    cases v with
    | words =>
      obtain ⟨_,⟨b⟩⟩ := given
      have known := h _ b.found
      have ext_ := b.pending
      obtain ⟨fn,hit⟩ := Option.isSome_iff_exists.mp known
      simp [C.Views.Provider.pending,b.found,hit,guard] at ext_
      cases ext_
    | borrowed =>
      obtain ⟨b⟩ := given
      have known := h _ b.found
      simp [b.unresolved] at known
    | ambient =>
      cases given with
      | numeric b =>
        have known := h _ b.found
        simp [b.unresolved] at known
      | data b _ =>
        have known := h _ b.found
        simp [b.unresolved] at known

include typed in
private theorem nonCall (h : ∀ k, f.worker.fetch loc ≠ some (.call k)) : Group.Advances cur stack bounds :=
  internalStep typed cur stack bounds (fun k fetch => (h k fetch).elim)

private theorem named (found : p.findProc? name = some q) : q.decl.name = name := by
  have hit : p.procs.find? (·.decl.name == name) = some q := by simpa using found
  simpa using List.find?_some hit

private theorem offered {w : C.Views.Worker} {x : C.Views.Frame}
    (ok : C.Views.Program.advance (C.Views.Program.resolve ds) w x ls ≠ .undefined) :
    v.offer ds C.Views.Packed.portable w x ls = .pure (C.Views.Program.advance (C.Views.Program.resolve ds) w x ls) := by
  cases v with
  | words => exact ordinary ok
  | borrowed => exact Foreign.ordinary ok
  | ambient => exact Ambient.ordinary ok

include typed in
theorem step (sup : Connection src v logic host) (same : Related im notes policy scope before (.next frame_ parents m) state) :
    ∃ op, v.move u.definitions C.Views.Packed.portable state = some op ∧
      Matched (Provider.Step p policy logic frame_ parents m st) (C.Scalar.Foreign.Step host op st)
        (Related im notes policy scope before) := by
  cases same with
  | next cur stack bounds =>
    refine ⟨_,rfl,?_⟩
    obtain ⟨_,_,ins,site,_,_,_⟩ := Typed.site typed cur.typed.position.reached
    rcases im.siteWith cur.member site cur.live with land | provided
    · obtain ⟨next,ran,after_⟩ := localStep typed cur stack bounds site land
      exact pure_match ran (offered (defined after_)) after_
    · cases provided with | call resolved _ _ given =>
      cases cur.noProjection site
      rw [←named resolved] at site
      cases sup with
      | words sup =>
        obtain ⟨rfl,⟨b⟩⟩ := given
        exact query_match b.adapter sup site (requested b cur.storage (inputs typed cur b site))
          (fun _ writes => resume typed cur stack bounds b site writes)
      | borrowed sup =>
        obtain ⟨b⟩ := given
        exact Foreign.matchCall typed cur stack bounds b site sup
      | ambient env sup => exact Ambient.matchCall typed cur stack bounds site given env sup
  | inside cur stack bounds track =>
    obtain ⟨next,ran,after_⟩ := nonCall typed cur stack bounds (CountedLoop.Tracked.no_call track)
    exact ⟨_,rfl,pure_match ran rfl (after_.follow (CountedLoop.interior track))⟩
  | comparing cur stack bounds track =>
    obtain ⟨next,ran,after_⟩ := nonCall typed cur stack bounds (Scan.no_call track)
    exact ⟨_,rfl,pure_match ran rfl (after_.follow (Scan.advance track))⟩
  | painting cur stack bounds track =>
    obtain ⟨next,ran,after_⟩ := nonCall typed cur stack bounds (Paint.no_call track)
    exact ⟨_,rfl,pure_match ran rfl (after_.follow (Paint.advance track))⟩
  | delayed cur stack bounds trail finish =>
    obtain ⟨next,ran,after_⟩ := internalStep typed cur stack bounds trail.closed
    exact ⟨_,rfl,pure_match ran rfl (after_.hold trail.rest finish)⟩
  | writing more after_ =>
    simp only [Native.ViewC.Group.Fields.read,ViveProofs.Optimization.BitDemand.advance_whole] at more
    exact ⟨_,rfl,pure_match more rfl after_⟩

end ViveProofs.Renderer.Views.Providers
