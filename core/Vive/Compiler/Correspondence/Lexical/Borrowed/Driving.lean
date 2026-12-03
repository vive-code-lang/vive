-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Runner
import Vive.Compiler.Correspondence.Lexical.Borrowed.Effects

/-! Run a source computation against an effectful responder. The
    memory returned by one request is the input to the next request,
    including when a continuation propagates a refusal. -/
namespace Vive.Compiler.Correspondence.Lexical.Borrowed
open Core.Reference

abbrev Handler (ω := Memory) := Request → Packet → ω → Option (Option Packet × ω)
variable {ω : Type} {f : Handler ω}
def answers (f : Handler ω) (e : Event) (m final : ω) := f e.request e.args m = some (e.answer,final)

def drive (f : Handler ω) (m : ω) : Computation α → Option (List Event × α × ω)
  | .done v => some ([],v,m)
  | .early _ => none
  | .ask key args next => do
    let (out,s) ← f key args m
    let (trace,value,final) ← drive f s (next out)
    return (⟨key,args,out⟩::trace,value,final)

theorem drive_sound {c : Computation α} (h : drive f m c = some (tr,v,s)) :
    c.Run tr v ∧ Region.Trace (answers f) m tr s := by
  induction c generalizing m tr with
  | done _ => cases h; exact ⟨.done,.nil⟩
  | early _ => cases h
  | ask key args next ih =>
    cases hit : f key args m with
    | none => simp [drive,hit] at h
    | some reply =>
      rcases reply with ⟨out,w⟩
      cases seen : drive f w (next out) with
      | none => simp [drive,hit,seen] at h
      | some result =>
        rcases result with ⟨trace,output,final⟩
        simp [drive,hit,seen] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        obtain ⟨tail,replies⟩ := ih out seen
        exact ⟨.ask tail,.cons hit replies⟩

theorem drive_complete {c : Computation α} (run : c.Run tr v) (seen : Region.Trace (answers f) m tr s) :
    drive f m c = some (tr,v,s) := by
  induction run generalizing m with
  | done => cases seen; rfl
  | ask _ ih =>
    cases seen with
    | cons first rest => dsimp [answers] at first; simp [drive,first,ih rest]

abbrev Observation (ω := Memory) := List Event × Option Packet × ω

private def publish : Option (List Event × Option Flow × ω) → Option (Observation ω)
  | some (tr,some (.inr (.answer out)),m) => some (tr,out,m)
  | _ => none

private theorem publish_iff : publish x = some (tr,v,mem) ↔ x = some (tr,some (.inr (.answer v)),mem) := by
  rcases x with _|⟨_,_|(_|(_|_|_)),_⟩ <;> simp [publish]

def runBody (body : Procedure) (n : Nat) (f : Handler ω) (ws : Packet) (m : ω) : Option (Observation ω) :=
  publish (drive f m (body.runner.task n ws))

theorem body_sound (h : runBody body n f ws m = some (log,value,final)) :
    body.yields ws log value ∧ Region.Trace (answers f) m log final := by
  obtain ⟨src,replies⟩ := drive_sound (publish_iff.mp h)
  exact ⟨body.runner.sound src,replies⟩

theorem body_enough {body : Procedure} (src : body.yields ws log value) :
    ∃ n, ∀ {fuel} {ω : Type} {f : Handler ω} {m final}, n ≤ fuel → Region.Trace (answers f) m log final →
      runBody body fuel f ws m = some (log,value,final) := by
  obtain ⟨n,go⟩ := body.runner.enough src
  exact ⟨n,fun large replies => publish_iff.mpr (drive_complete (go large) replies)⟩

end Vive.Compiler.Correspondence.Lexical.Borrowed
