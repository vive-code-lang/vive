-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Runs.Model
import Vive.C.Reader

/-! Extract the constants, tagged address arithmetic and both memcpy
selectors from the active occupancy helpers. The query reader
checks the complete ordered tests of the singleton range walk. -/
namespace Vive.C.Resources.Runs

open Read (skip after)

@[inline] private def num (s : String) := after s Read.number

private def constants (header : String) : Option (Nat × Nat) := do
  let shape := "typedef struct { size_t lo, hi; } vv_live_run;".toSubstring
  guard (Source.Rows.any header (·.trim == shape))
  let begins := fun (s : Substring) => (s.trim.dropPrefix? "enum { VV_MAX_RUNS".toSubstring).isSome
  let row ← (Source.Rows.seek header begins {}).2
  Read.complete (do
    let n ← num "enum { VV_MAX_RUNS ="
    let start ← num ", VV_RUN_BYTES ="
    let scale ← num "+"
    skip "* VV_MAX_RUNS * sizeof(size_t) };"
    return (n,start+scale*n*8)) (← Scalar.Lexer.tokenize row.slice.toString)

private def tag (text : String) : Option Tag := do
  let (n,size) ← constants text
  Read.function text "unsigned" "vv_run_count" "const unsigned char *p, size_t cap" do
    let bound ← num "return cap >= VV_RUN_BYTES && p[0] >="
    let lower ← num "? (unsigned)(p[0] -"
    skip ") : 0;"
    return ⟨n,size,bound,lower⟩

private def address : Read Offset := do
  let first ← num "p +"
  let scale ← num "+ ("
  skip "* i"
  let idx ← num "+" <|> pure 0
  skip ") * sizeof(size_t)"
  return ⟨first,scale,idx⟩

private def reader (text : String) : Option Pair :=
  Read.function text "vv_live_run" "vv_run_read" "const unsigned char *p, unsigned i" do
    let lo ← after "vv_live_run r; memcpy(&r.lo," address
    let hi ← after ", sizeof(size_t)); memcpy(&r.hi," address
    skip ", sizeof(size_t)); return r;"
    return ⟨lo,hi⟩

private def writer (text : String) : Option (Nat × Pair) :=
  Read.function text "void" "vv_runs_write" "unsigned char *p, const vv_live_run *runs, unsigned n" do
    let adjust ← num "p[0] = (unsigned char)("
    let lo ← after "+n); for (unsigned i=0; i<n; ++i) { memcpy(" address
    let hi ← after ", &runs[i].lo, sizeof(size_t)); memcpy(" address
    skip ", &runs[i].hi, sizeof(size_t)); }"
    return (adjust,⟨lo,hi⟩)

private def range (text : String) : Option Nat := do
  let args := "const unsigned char *p, size_t cap, size_t lo, size_t hi, bool live"
  Read.function text "bool" "vv_rt_occupancy_range" args do
    skip "if (lo == hi) return true; unsigned tag = vv_run_count(p,cap);"
    skip "if (!tag) return hi-lo == 1 ? (p[lo] != 0) == live : memchr(p+lo, !live, hi-lo) == NULL;"
    skip "for (unsigned i=0; i+1<tag; ++i) { vv_live_run r=vv_run_read(p,i);"
    skip "if (r.lo >= hi) break; if (r.hi > lo) return live && r.lo <= lo && hi <= r.hi; } return !live;"
  Read.function text "bool" "vv_slots_has_runs" "const vv_slots *s, uint64_t i" do
    let n ← num "return i < s->cap && vv_rt_occupancy_range(s->used,s->cap,i,i+"
    skip ", true);"
    return n

def parse (header : String) : Option Library := do
  let (offset,write) ← writer header
  return ⟨← tag header,← reader header,write,offset,← range header⟩

def checked (header : String) := parse header == some expected

theorem parsed (ok : checked header) : parse header = some expected := eq_of_beq ok

end Vive.C.Resources.Runs
