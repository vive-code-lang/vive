-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Server
import ViveProofs.Wire.Object

/-! Open-document identity and versioned diagnostic notification fields. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

open Vive.Editor
open Lean (Json toJson)

theorem findDoc {s : Server} (found : s.findDoc uri = .ok f) : f.uri = uri ∧ ∃ path : String, s.docs[path]? = some f := by
  unfold Server.findDoc at found
  split at found <;> try contradiction
  rename_i path file hit
  cases Except.ok.inj found
  have eq := List.find?_some hit
  exact ⟨by simpa using eq,path,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_find?_eq_some hit)⟩

/-- The currently open buffer for a URI is uniquely identified. -/
def Unique (s : Server) (f : OpenFile) := ∀ (path : String) g, s.docs[path]? = some g → g.uri = f.uri → g = f

theorem current {s : Server} {path : String} (hit : s.docs[path]? = some f) (unique : Unique s f) :
    s.findDoc f.uri = .ok f := by
  unfold Server.findDoc
  split
  · rename_i key g ok
    have same := unique key g (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_find?_eq_some ok))
      (by simpa using List.find?_some ok)
    rw [same]
    rfl
  · rename_i bad
    have h := (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit)
    cases e : s.docs.toList.find? (·.2.uri == f.uri) with
    | none => exact False.elim ((List.find?_eq_none.mp e) _ h (by simp))
    | some pair => exact False.elim (bad pair.1 pair.2 e)

def posted (s : Server) (uri : String) (diag : Array Json) : List (String × Json) :=
  [("uri",toJson uri),("diagnostics",toJson diag)] ++
    (s.findDoc uri).toOption.toList.map fun f => ("version",toJson f.version)

private theorem nodup (s : Server) (uri : String) (diag : Array Json) : ((posted s uri diag).map Prod.fst).Nodup := by
  unfold posted
  cases s.findDoc uri <;> simp [Except.toOption]

theorem publication (s : Server) (uri : String) (diag : Array Json) :
    (s.publication uri diag).getObjVal? "uri" = .ok (toJson uri) ∧
    (s.publication uri diag).getObjVal? "diagnostics" = .ok (toJson diag) ∧
    ((s.publication uri diag).getObjVal? "version" = .ok v ↔
      ∃ f, s.findDoc uri = .ok f ∧ v = toJson f.version) := by
  have eq : s.publication uri diag = Json.mkObj (posted s uri diag) := rfl
  simp only [eq,Wire.Object.field (nodup s uri diag)]
  unfold posted
  cases s.findDoc uri <;> simp [eq_comm,Except.toOption]

theorem version {s : Server} {path : String} (hit : s.docs[path]? = some f) (unique : Unique s f) :
    (s.publication f.uri diag).getObjVal? "version" = .ok (toJson f.version) :=
  (publication s f.uri diag).2.2.mpr ⟨f,current hit unique,rfl⟩

end ViveProofs.Diagnostics.Editor
