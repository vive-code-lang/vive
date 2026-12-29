-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Broadcast.Session

/-! Every validation problem locates an open document or a concrete read of its unopened target. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Broadcast
open Vive.Editor State Returned
open Lean (Json)

def Origin.problem {f : OpenFile} (o : Origin s f uri j) := Problem.inFiles (paths f.index o.reviewer) o.error

def Origin.path {f : OpenFile} (o : Origin s f uri j) := f.index.pathFor o.problem

def decode (data : ByteArray) := (String.fromUTF8? data).getD ""

def Disk (key : String) (data : ByteArray) :=
  ∃ u v, Returned (Vive.Source.readRegularFile key) u data v ∨ ∃ e, Raised (Vive.Source.readRegularFile key) u e v ∧ data = ByteArray.empty

inductive Addressed (s : Server) (key uri : String) : Document → Prop
  | active (opened : s.docs[key]? = some f) (to_ : f.uri = uri) : Addressed s key uri f.index.doc
  | file (closed : s.docs[key]? = none) (source : Disk key data) (to_ : (Document.parse key (decode data)).uri = uri) :
      Addressed s key uri (Document.parse key (decode data))

theorem Addressed.buffer {k : String} (h : Addressed s k uri d) (opened : s.docs[k]? = some g) : d = g.index.doc ∧ uri = g.uri := by
  cases h with
  | active hit eq => cases Option.some.inj (hit.symm.trans opened); exact ⟨rfl,eq.symm⟩
  | file closed _ _ => cases closed.symm.trans opened

theorem Addressed.parsed (h : Addressed s k uri d) (event : Session out s) : d = Document.parse k d.map.source := by
  cases h with
  | active opened _ => exact event.opened opened
  | file _ _ _ => rw [Position.source]

theorem Origin.document {f : OpenFile} (o : Origin s f uri j) :
    ∃ d, Addressed s o.path uri d ∧ o.problem.report d (o.problem.links f.index o.reviewer) = j := by
  have run := o.reported
  simp only [Vive.Editor.report,show Problem.inFiles (f.index.paths ++ o.reviewer.docs.keys) o.error = o.problem from rfl,
    show f.index.pathFor o.problem = o.path from rfl] at run
  cases hit : o.reviewer.docs[o.path]? <;> rw [hit] at run
  case some file =>
    obtain ⟨location,payload_⟩ := Prod.mk.inj (given.mp run).1
    obtain ⟨g,live,eq⟩ := lookup o.review hit
    have path_ : g.uri = file.uri := congrArg State.Buffer.uri eq
    have doc_ : g.index.doc = file.index.doc := congrArg State.Buffer.document eq
    exact ⟨_,.active live (path_.trans location),doc_ ▸ payload_⟩
  case none =>
    have closed : s.docs[o.path]? = none := by
      cases key : s.docs[o.path]? with
      | none => rfl
      | some f =>
        obtain ⟨_,active,_⟩ := lookup o.review.symm key
        cases hit.symm.trans active
    simp only [proceed] at run
    obtain ⟨data,t,load,done⟩ := then_.mp run
    have disk : Disk o.path data := by
      rcases State.catch_iff.mp load with good | ⟨err,w,bad,fallback⟩
      · exact ⟨_,_,.inl good⟩
      · exact ⟨_,_,.inr ⟨err,bad,(given.mp fallback).1.symm⟩⟩
    obtain ⟨location,body⟩ := Prod.mk.inj (given.mp done).1
    exact ⟨_,.file closed disk location,body⟩

open Lean.Lsp (Range)

/-- The range and every field in the outgoing diagnostic match the
    exact document selected for its address in the live session. -/
theorem Origin.authored (o : Origin s f uri j) (event : Session out s) : ∃ text range,
    Addressed s o.path uri (Document.parse o.path text) ∧ Payload (Document.parse o.path text) o.problem range j ∧
    (0 < o.problem.line → Position.Region o.path text o.problem range) := by
  obtain ⟨d,src,msg⟩ := o.document
  have eq := src.parsed event
  obtain ⟨r,fields⟩ := payload d o.problem (o.problem.links f.index o.reviewer)
  rw [msg,eq] at fields
  refine ⟨d.map.source,r,?_,fields,fun pos => Position.region pos fields.selected⟩
  rwa [←eq]

def Authored (s : Server) (uri : String) (j : Json) : Prop :=
    ∃ (k : String) (f : OpenFile) (o : Origin s f uri j) (text : String) (r : Range),
      s.docs[k]? = some f ∧ f.diagnostic = some (uri,j) ∧ Addressed s o.path uri (Document.parse o.path text) ∧
      Payload (Document.parse o.path text) o.problem r j ∧ (0 < o.problem.line → Position.Region o.path text o.problem r)

theorem produced (event : Session out s) (has : present s.published uri j) : Authored s uri j := by
  obtain ⟨k,f,opened,diag,⟨cause⟩⟩ := (session event).origin has
  obtain ⟨text,r,src,fields,region⟩ := cause.authored event
  exact ⟨k,f,cause,text,r,opened,diag,src,fields,region⟩


end Broadcast

end ViveProofs.Diagnostics.Editor
