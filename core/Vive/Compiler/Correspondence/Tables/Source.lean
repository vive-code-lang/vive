-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Attach
import Vive.Compiler.Correspondence.Definitions
import Vive.Compiler.Correspondence.Iteration.Encoding

/-! Index lexical table declarations by their resolved names. A
    retained entry carries its module and declaration membership.
    Decode the flat image lazily and share it across selected roots. -/

namespace Vive.Compiler.Correspondence.Tables
open Core

def image (d : Vive.Source.Declaration) : Result WordTable := do
  let (width,rows) ← Iteration.Row.parse d
  return ⟨width,rows.flatten.toArray⟩

def value (d : Vive.Source.Declaration) (i : UInt64) : Result (Option UInt64) :=
  (image d).map fun table => table.words[i.toNat]?

abbrev Modules := Result (List Vive.Source.Module)

def Retained (names : Definitions) (modules : Modules) (symbol : String) (raw : Vive.Source.Declaration) : Prop :=
  ∃ ms m n width, modules = .ok ms ∧ m ∈ ms ∧ raw ∈ m.declarations.toList ∧
    raw.words = ["table",n,width] ∧ names.resolve (m.file.getD "") n = some symbol

structure Definition (names : Definitions) (modules : Modules) where
  symbol : String
  raw : Vive.Source.Declaration
  table : Thunk (Result {t : WordTable // image raw = .ok t}) := Thunk.mk fun _ => Result.attach (image raw)
  owner : Vive.Source.Module
  site : ∃ ms, modules = .ok ms ∧ owner ∈ ms ∧ raw ∈ owner.declarations
  named : ∃ n w, raw.words = ["table",n,w] ∧ names.resolve (owner.file.getD "") n = some symbol

theorem Definition.source (d : Definition names modules) : Retained names modules d.symbol d.raw := by
  obtain ⟨ms,ready,mem,hit⟩ := d.site
  obtain ⟨n,w,header,found⟩ := d.named
  exact ⟨ms,d.owner,n,w,ready,mem,Array.mem_toList.mpr hit,header,found⟩

private def collect (names : Definitions) (modules : Modules) : Std.HashMap String (Definition names modules) := Id.run do
  match modules with
  | .error _ => return {}
  | .ok ms =>
    let mut result := {}
    for ⟨m,file⟩ in ms.attach do
      for ⟨raw,decl⟩ in m.declarations.attach do
        match header : raw.words with
        | ["table",n,w] =>
          match found : names.resolve (m.file.getD "") n with
          | none => pure ()
          | some symbol =>
            result := result.insertIfNew symbol
              {symbol, raw, owner := m, site := ⟨ms,rfl,file,decl⟩, named := ⟨n,w,header,found⟩}
        | _ => pure ()
    return result

structure Pool where
  names : Definitions := {}
  modules : Thunk Modules := Thunk.pure (.ok [])
  index : Thunk (Std.HashMap String (Definition names modules.get)) := Thunk.mk fun _ => collect names modules.get

def Pool.declarations (pool : Pool) : Std.HashMap String Vive.Source.Declaration :=
  pool.index.get.map fun _ d => d.raw

end Vive.Compiler.Correspondence.Tables
