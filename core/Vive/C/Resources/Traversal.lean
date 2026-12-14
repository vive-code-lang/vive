-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Storage
import Vive.C.Reader

/-! Read the generated traversal of a contiguous buffer, a two-interval
compaction cursor or a sparse store with occupancy bytes. Retain the
element cast and actual callee, including both arms of the cursor. -/
namespace Vive.C.Resources

open Scalar (Tokens)
open Scalar.Header (consume)
open Read (skip after equal)

structure Call where
  callee : String
  cast : String
  deriving Repr,DecidableEq

private def invocation (area index : String) : Read Call := do
  let callee ← Read.named
  let cast ← after "(&(((" Read.named
  skip ("*)" ++ area ++ ".data)[" ++ index ++ "]));")
  return ⟨callee,cast⟩

def bufferLoop : Read Call :=
  after "while (p->len) {" (invocation "(*p)" "--p->len") <* skip "}"

private def occupied (predicate : String) : Read Call := do
  skip ("if (p->len) { for (size_t i = p->cap; i-- > 0;) if (" ++ predicate ++ ") {")
  invocation "(*p)" "i" <* skip "} }"

def slotsLoop := occupied "p->used[i]"

def runsLoop : Read Call := occupied "vv_slots_has_runs(p, i)" <* skip "vv_slots_free(p);"

private def cursor : Read Call := do
  let visit := invocation "p->storage" "i"
  let a ← after "for (size_t i = p->storage.len; i-- > p->read;) {" visit
  equal (after "} for (size_t i = p->kept; i-- > 0;) {" visit) a
  skip "}"
  return a

def Kind.finish : Kind → String
  | .buffer => "vv_buffer_free(p);"
  | .slots => "vv_slots_free(p);"
  | .compact => "vv_buffer_free(&p->storage);"

def cellFree (ptr : String) := "vv_buffer_free(&(vv_buffer){" ++ ptr ++ ",1,1});"

def cellVisit := invocation "(*p)" "0"

def cell : Read (Option Call) := optional cellVisit <* skip (cellFree "p->data")

def storage (ts : Tokens) : Option (Kind × Option Call × Tokens) :=
  let checked := fun (k : Kind) (parse : Read Call) => do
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
