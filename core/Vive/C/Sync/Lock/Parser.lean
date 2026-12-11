-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Adapter
import Vive.C.Sync.Native.Parser
import Vive.C.Mapped.Vectors.Parser

/-! Read generated shared-cell callers. Map a parsed one-element vector label to an interaction on its actual storage and value slots, retaining both continuations. Ordinary calls, aggregate assignments, nested frames and external adapters use the same private label interpreter as the joined cancellation proof. -/
namespace Vive.C.Sync.Lock

open Callback.Workers (Layout Shape Actual Frame Code Block BufferOp Program)
open Scalar (Tokens)

private def operand (frame : Frame) (i : Nat) (ty : Shape) (ptr : Bool) : Option Actual := do
  let (_,obj) ← frame[i]?
  guard (obj.shape == ty && (!ptr || obj.mutable_))
  return ⟨⟨ty,ptr⟩,obj.start⟩

def storage (kind : BufferOp) (args : List Actual) (y n : String) : Block :=
  .call ⟨⟨"",args,y,n⟩,none,some kind⟩

private def vector (buffer item : Shape) (vars : Frame) (s : Mapped.Vectors.Operation) : Option Block := do
  let v ← operand vars s.vector buffer true
  match s with
  | .init _ (.lit n) y no =>
    guard (n == 1)
    return storage .init [v] y no
  | .put _ e y (some no) => return storage .put [v,←operand vars e item false] y no
  | .take _ e y (some no) => return storage .take [v,←operand vars e item true] y no
  | .releaseEmpty _ y (some no) => return storage .release [v] y no
  | _ => none

def labelFor (item : String) (layout : Layout) (vars : List Callback.Formal) (ts : Tokens) : Option (Block × Tokens) := do
  let (v,ts) ← Mapped.Vectors.Parser.operation (Native.vars vars) ts (item := item)
  return (←vector (←layout.shape "vv_buffer") (←layout.shape item) (←Callback.Workers.allocate layout 0 vars) v,ts)

abbrev label := labelFor "uint64_t"

def parseWorker (item : String) (l : Layout) (declarations : List String) (text : String) (tokens : Option Tokens) :=
  (tokens.bind fun ts => Callback.Workers.Parser.fromTokens l ts (labelFor item l)) <|>
    adapter l declarations text

def parseFor (item : String) (l : Layout) (declarations : List String) (text : String) : Option Code :=
  parseWorker item l declarations text (Scalar.Lexer.functionTokens text)

abbrev parse := parseFor "uint64_t"

def program (u : TranslationUnit) : Program := u.definitions.filterMap (parse (layout u.declarations) u.declarations)

theorem definition {u : TranslationUnit} (found : Callback.Workers.find (program u) sym = some w) :
    ∃ text ∈ u.definitions, parse (layout u.declarations) u.declarations text = some w :=
  List.mem_filterMap.mp (List.mem_of_find?_eq_some found)

end Vive.C.Sync.Lock
