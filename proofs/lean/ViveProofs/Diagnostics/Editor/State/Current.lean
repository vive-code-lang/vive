-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Buffers

/-! The source, client URI and version of each open key. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

structure Buffer where
  uri : String
  version : Nat
  document : Document

def buffer (f : OpenFile) : Buffer := ⟨f.uri,f.version,f.index.doc⟩

def current (s : Server) (key : String) : Option Buffer := s.docs[key]?.map buffer

theorem active (hit : s.docs[key]? = some f) : current s key = some (buffer f) := by simp [current,hit]

def put (s : Server) (key : String) (f : OpenFile) := {s with docs := s.docs.insert key f}

theorem update (s : Server) : current (put s k f) key = if k = key then some (buffer f) else current s key := by
  by_cases h : k = key <;> simp [current,put,Std.HashMap.getElem?_insert,h]

theorem remove (s : Server) : current {s with docs := s.docs.erase k} key = if k = key then none else current s key := by
  by_cases h : k = key <;> simp [current,Std.HashMap.getElem?_erase,h]

theorem retain (all : current next = current s) (was : s.docs[k]? = some f) (new_ : buffer f' = buffer f) :
    current (put next k f') = current s := by
  funext key
  rw [update,all]
  split
  · subst key; rw [active was,new_]
  · rfl

/-- The retained identity includes the parsed file, URI and version.
    It determines the exact contents of the validation overlay. -/
theorem overlay (s : Server) : s.texts[key]? = (current s key).map (·.document.map.source) := by
  rw [Buffers.texts]
  cases h : s.docs[key]? <;> simp [current,buffer,h]


end State

end ViveProofs.Diagnostics.Editor
