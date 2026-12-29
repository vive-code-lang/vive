-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Payload
import ViveProofs.Diagnostics.Editor.Choice
import ViveProofs.Diagnostics.Editor.Open

/-! The addressed editor diagnostic for a known root or import and its current open document. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

open Lean (Json toJson)
open Vive.Editor Vive.Surface.Frame LocatedMessage

def paths (i : Index) (s : Server) := i.paths ++ s.docs.keys

private theorem member {tab : Std.HashMap String α} {key : String} (h : tab[key]? = some x) : key ∈ tab := by
  simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,h]

theorem primary (i : Index) (s : Server) : i.doc.path ∈ paths i s := by simp [paths,Index.paths]

theorem indexed {i : Index} {file : String} (h : i.files[file]? = some actual) : file ∈ paths i s := by
  have mem := Std.HashMap.mem_keys.mpr (member h)
  simp [paths,Index.paths,mem]

theorem opened {s : Server} {path : String} (h : s.docs[path]? = some f) : path ∈ paths i s :=
  List.mem_append_right _ (Std.HashMap.mem_keys.mpr (member h))

theorem report_hit {i : Index} {s : Server} (read : Problem.inFiles (paths i s) msg = p)
    (active : s.docs[i.pathFor p]? = some f) :
    Vive.Editor.report i s msg = pure (f.uri,p.report f.index.doc (p.links i s)) := by
  unfold paths at read
  simp only [Vive.Editor.report,read,active]

theorem at_root {i : Index} (p : Problem) (eq : p.file = i.doc.path) : i.pathFor p = i.doc.path := by
  simp [Index.pathFor,eq]

theorem at_import {i : Index} (p : Problem) (name : ¬p.file.isEmpty) (other : p.file ≠ i.doc.path)
    (file : i.files[p.file]? = some path) : i.pathFor p = path := by
  simp [Index.pathFor,name,other,Std.HashMap.getD_eq_getD_getElem?,file]

/-- The real server constructs this payload directly from the
    open document. Its token range and version use that snapshot. -/
structure Published (i : Index) (s : Server) (p : Problem) (msg : String) (f : OpenFile) (json : Json) : Prop where
  action : Vive.Editor.report i s msg = pure (f.uri,json)
  decoded : ∃ r, Payload f.index.doc p r json
  version : Unique s f → ∀ ds, (s.publication f.uri ds).getObjVal? "version" = .ok (toJson f.version)

variable {name : String} {line : Nat} {addr : LocatedMessage.Address} {reason : String}

theorem display {i : Index} {s : Server} (known : name ∈ paths i s)
    (longest : Maximal (paths i s) (render (some name) line addr reason) name)
    (hit : s.docs[i.pathFor (Problem.atAddress name line addr reason)]? = some f) :
    ∃ json, Published i s (Problem.atAddress name line addr reason) (render (some name) line addr reason) f json := by
  have decoded := recognized_render known longest
  exact ⟨_,report_hit decoded hit,payload _ _ _,fun same _ => version hit same⟩

theorem direct {i : Index} {s : Server} (longest : Maximal (paths i s) (render (some i.doc.path) line addr reason) i.doc.path)
    (active : s.docs[i.doc.path]? = some f) :
    ∃ json, Published i s (Problem.atAddress i.doc.path line addr reason) (render (some i.doc.path) line addr reason) f json := by
  apply display (primary ..) longest
  rw [at_root _ (address ..).1]
  exact active

theorem imported {i : Index} {s : Server} {name : String} (named : ¬name.isEmpty) (other : name ≠ i.doc.path)
    (file : i.files[name]? = some path) (longest : Maximal (paths i s) (render (some name) line addr reason) name)
    (active : s.docs[path]? = some f) :
    ∃ json, Published i s (Problem.atAddress name line addr reason) (render (some name) line addr reason) f json := by
  apply display (indexed file) longest
  have same := (address name reason line addr).1
  rw [at_import _ (by rwa [same]) (by rwa [same]) (by rwa [same])]
  exact active

end ViveProofs.Diagnostics.Editor
