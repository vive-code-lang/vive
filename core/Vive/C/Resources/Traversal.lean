-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Storage
import Vive.C.Scalar.Header.Tokens

/-! Read the generated traversal of a contiguous buffer, a two-interval
compaction cursor or a sparse store with occupancy bytes. Retain the
element cast and actual callee, including both arms of the cursor. -/
namespace Vive.C.Resources

open Scalar (Tokens)
open Scalar.Header (consume)

structure Call where
  callee : String
  cast : String
  deriving Repr,DecidableEq

private def invocation (area index : String) (ts : Tokens) : Option (Call × Tokens) := do
  let .name callee :: ts := ts | none
  let .name cast :: ts ← consume "(&(((" ts | none
  let ts ← consume ("*)" ++ area ++ ".data)[" ++ index ++ "]));") ts
  return (⟨callee,cast⟩,ts)

def bufferLoop (ts : Tokens) : Option (Call × Tokens) := do
  let ts ← consume "while (p->len) {" ts
  let (visit,ts) ← invocation "(*p)" "--p->len" ts
  return (visit,← consume "}" ts)

private def occupied (predicate : String) (ts : Tokens) : Option (Call × Tokens) := do
  let ts ← consume ("if (p->len) { for (size_t i = p->cap; i-- > 0;) if (" ++ predicate ++ ") {") ts
  let (visit,ts) ← invocation "(*p)" "i" ts
  return (visit,← consume "} }" ts)

def slotsLoop := occupied "p->used[i]"

def runsLoop (ts : Tokens) : Option (Call × Tokens) := do
  let (visit,tail) ← occupied "vv_slots_has_runs(p, i)" ts
  return (visit,← consume "vv_slots_free(p);" tail)

private def cursor (ts : Tokens) : Option (Call × Tokens) := do
  let ts ← consume "for (size_t i = p->storage.len; i-- > p->read;) {" ts
  let (a,ts) ← invocation "p->storage" "i" ts
  let ts ← consume "} for (size_t i = p->kept; i-- > 0;) {" ts
  let (b,ts) ← invocation "p->storage" "i" ts
  guard (a = b)
  return (a,← consume "}" ts)

def Kind.finish : Kind → String
  | .buffer => "vv_buffer_free(p);"
  | .slots => "vv_slots_free(p);"
  | .compact => "vv_buffer_free(&p->storage);"

def cellFree (ptr : String) := "vv_buffer_free(&(vv_buffer){" ++ ptr ++ ",1,1});"

def cellVisit := invocation "(*p)" "0"

def cell (ts : Tokens) : Option (Option Call × Tokens) := do
  if let some tail := consume (cellFree "p->data") ts then return (none,tail)
  let (call,ts) ← cellVisit ts
  return (some call,← consume (cellFree "p->data") ts)

def storage (ts : Tokens) : Option (Kind × Option Call × Tokens) :=
  let checked := fun (k : Kind) (parse : Tokens → Option (Call × Tokens)) => do
    let (visit,rest) ← parse ts
    pure (k,some visit,← consume k.finish rest)
  match ts with
  | .name "while" :: _ => checked .buffer bufferLoop
  | .name "if" :: _ => checked .slots slotsLoop
  | .name "for" :: _ => checked .compact cursor
  | .name "vv_buffer_free" :: _ =>
    if let some rest := consume Kind.buffer.finish ts then some (.buffer,none,rest)
    else (consume Kind.compact.finish ts).map fun rest => (.compact,none,rest)
  | .name "vv_slots_free" :: _ => (consume Kind.slots.finish ts).map fun rest => (.slots,none,rest)
  | _ => none

end Vive.C.Resources
