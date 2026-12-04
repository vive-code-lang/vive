-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Trace
import ViveProofs.Renderer.Views.Mapping.Bulk

/-! The selected physical path draws from the actual incoming
    frame. Recover its complete ordinary passage with the same
    cost, returned operands and shared memory. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping C.Views.Program
open Core.Reference (Memory ByteView)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable {src dst : ByteView} {m : Memory}
variable (c : Check find w p) (a : Inputs w s p j) (start : Closed w s) (b : Bounds p j src dst)
variable (apart : Separated p src dst) (allow : bounded p j.cap) (host : C.ByteIO.Host)
include c a b start apart allow

theorem replay (span : Window j src dst m) :
    let r := p.finish find host j w ⟨loc,s,m.regions⟩
    0 < r.steps ∧ ∃ out, Passage find Packed.portable r.steps (.go w ⟨p.fallback,s,m.regions⟩ ks) out ∧
      Published w ks r.result out := by
  let origin := ByteCopy.origin w.params.length s
  have fresh : Cursor p origin 0 := by constructor <;> simp [origin,lo,hi,ByteCopy.origin]
  have begin_ : running p w s ks origin m.regions = .go w ⟨p.fallback,s,m.regions⟩ ks := by
    unfold running point origin
    rw [start]
  rcases choose c a c.path with no|⟨f,yes,sel⟩
  · let head : Payload := ⟨m.regions,none⟩
    have no_ : Shown p head := by intro _ h; contradiction
    have run := trace (ks:=ks) (st:=head) c a start b allow host (j.size p) (by simp) span fresh rfl no_
    rw [begin_] at run
    simp only [Plan.finish,no,c.chosen,c.helper]
    exact ⟨nonzero c host _,run⟩
  · obtain ⟨heap,out,eff,steps,post⟩ := bulk (ks:=ks) c a start b sel apart allow host (j.size p) (by simp) span fresh
    rw [begin_] at steps
    have xfer := eff.done sel.lane b span sel.shape.2.2.1 (separated sel apart)
    simp only [Plan.finish,yes,c.chosen,c.helper,sel.shape.1,Method.direct,xfer,Option.map_some,Plan.endOf]
    exact ⟨Nat.zero_lt_succ _,out,steps,post⟩

end ViveProofs.Renderer.Views.Mapping
