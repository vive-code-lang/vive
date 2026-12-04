-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Tagged
import Vive.C.Sync.Native.Parser

/-! Parse the issued task-pair program with tagged payloads, captured pthread workers, the enclosing join and all adapters. -/
namespace Vive.C.Sync.TaskPair

open Callback.Workers (Code Program)
def parse (u : TranslationUnit) :=
  let l := Callback.Workers.Tagged.layout u.declarations
  Native.parseWith l u.declarations (Callback.Workers.Tagged.label l)
def program (u : TranslationUnit) : Program := u.definitions.filterMap (parse u)

theorem definition {u : TranslationUnit} (found : Callback.Workers.find (program u) sym = some w) :
    ∃ text ∈ u.definitions, parse u text = some w := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)

end Vive.C.Sync.TaskPair
