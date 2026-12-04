-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Refresh.Selected
import ViveProofs.Diagnostics.Editor.Broadcast.Session

/-! Each published client problem comes from a specific validation and the project brought up to date at that refresh. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Refresh
open Vive.Editor
open Returned

open Broadcast (Origin Round present)

/-- The most recent complete refresh. This includes its manifest
    checks, validations, merged issue inventory and stream writes. -/
structure Latest (out : IO.FS.Stream) (server : Server) where
  previous : Server
  changed : Option String
  start : IO.RealWorld
  stop : IO.RealWorld
  round : Round previous out changed start server stop

private theorem updated {s : Server} (run : Returned (s.refresh out c) u t v) : Nonempty (Latest out t) := by
  obtain ⟨r⟩ := Broadcast.round run
  exact ⟨⟨_,_,_,_,r⟩⟩

theorem notification {s : Server} (run : Returned (s.notify out method params) u t v) :
    t = s ∨ Nonempty (Latest out t) := by
  unfold Server.notify at run
  split at run
  · obtain ⟨arg,_,run⟩ := Returned.before.mp run
    dsimp only at run
    split at run
    · obtain ⟨_,_,_,run⟩ := then_.mp run
      exact .inr (updated run)
    · exact .inl (given.mp run).1.symm
  · obtain ⟨_,_,run⟩ := Returned.before.mp run
    obtain ⟨_,_,run⟩ := Returned.before.mp run
    exact .inr (updated run)
  · obtain ⟨_,_,run⟩ := Returned.before.mp run
    obtain ⟨_,_,run⟩ := Returned.before.mp run
    exact .inr (updated run)
  · exact .inr (updated run)
  · exact .inr (updated run)
  · exact .inl (given.mp run).1.symm

theorem latest (session : State.Session out s) (shown : present s.published uri j) : Nonempty (Latest out s) := by
  induction session with
  | start => simp [present,Broadcast.entries,State.fresh] at shown
  | after _ run ih =>
    rcases notification run with rfl|recent
    · exact ih shown
    · exact recent

/-- The owner and validation that contributed one published diagnostic,
    with the exact refresh that supplied its project inputs. -/
structure Published (out : IO.FS.Stream) (s : Server) (uri : String) (payload : Lean.Json) extends Latest out s where
  key : String
  file : OpenFile
  live : s.docs[key]? = some file
  problem : file.diagnostic = some (uri,payload)
  origin : Origin s file uri payload
  fromProject : ∀ p i, s.project = some p → ProvidersFirst [] p.packages.toList →
    p.index? file.index.doc = some i → Nonempty (Reported round p file.index.doc origin.error)

theorem published (session : State.Session out s) (shown : present s.published uri j) : Nonempty (Published out s uri j) := by
  obtain ⟨last⟩ := latest session shown
  obtain ⟨k,f,hit,diag,⟨o⟩⟩ := (Broadcast.session session).origin shown
  exact ⟨⟨last,k,f,hit,diag,o,fun _ _ => reported last.round o⟩⟩

theorem Published.live_text (r : Published out s uri j) (k : String) :
    r.previous.texts[k]? = s.texts[k]? := by rw [State.overlay,State.overlay,r.round.buffers]

theorem Published.owner_text (r : Published out s uri j) :
    r.previous.texts[r.key]? = some r.file.index.doc.map.source := by
  rw [r.live_text]
  exact Buffers.active r.live

theorem Published.project_content {r : Published out s uri j} (found : s.project = some p)
    (checked : Reported r.round p r.file.index.doc r.origin.error) :
    r.file.index = {doc := r.file.index.doc,error := some r.origin.error} :=
  (issued r.origin found checked.selection.lookup).1.symm

end Projects.Refresh

end ViveProofs.Diagnostics.Editor
