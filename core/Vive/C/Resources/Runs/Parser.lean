-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Runs.Model
import Vive.C.Scalar.Header.Tokens

/-! Extract the constants, tagged address arithmetic and both memcpy
selectors from the active occupancy helpers. The query reader
checks the complete ordered tests of the singleton range walk. -/
namespace Vive.C.Resources.Runs

open Scalar (Tokens)
open Scalar.Header (consume complete functionTokens)

private def num (prefix_ : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let .number n :: ts ← consume prefix_ ts | none
  return (n,ts)

private def constants (header : String) : Option (Nat × Nat) := do
  let lines := header.splitOn "\n"
  guard (lines.any (·.trim == "typedef struct { size_t lo, hi; } vv_live_run;"))
  let row ← lines.find? (·.trim.startsWith "enum { VV_MAX_RUNS")
  let (n,ts) ← num "enum { VV_MAX_RUNS =" (← Scalar.Lexer.tokenize row)
  let (start,ts) ← num ", VV_RUN_BYTES =" ts
  let (scale,ts) ← num "+" ts
  complete "* VV_MAX_RUNS * sizeof(size_t) };" ts
  return (n,start+scale*n*8)

private def tag (text : String) : Option Tag := do
  let (n,size) ← constants text
  let ts ← functionTokens text "vv_run_count" "const unsigned char *p, size_t cap" "unsigned"
  let (bound,ts) ← num "return cap >= VV_RUN_BYTES && p[0] >=" ts
  let (lower,ts) ← num "? (unsigned)(p[0] -" ts
  complete ") : 0; }" ts
  return ⟨n,size,bound,lower⟩

private def address (ts : Tokens) : Option (Offset × Tokens) := do
  let (first,ts) ← num "p +" ts
  let (scale,ts) ← num "+ (" ts
  let ts ← consume "* i" ts
  let (idx,ts) := (num "+" ts).getD (0,ts)
  return (⟨first,scale,idx⟩,← consume ") * sizeof(size_t)" ts)

private def reader (text : String) : Option Pair := do
  let ts ← functionTokens text "vv_run_read" "const unsigned char *p, unsigned i" "vv_live_run"
  let (lo,ts) ← address (← consume "vv_live_run r; memcpy(&r.lo," ts)
  let (hi,ts) ← address (← consume ", sizeof(size_t)); memcpy(&r.hi," ts)
  complete ", sizeof(size_t)); return r; }" ts
  return ⟨lo,hi⟩

private def writer (text : String) : Option (Nat × Pair) := do
  let ts ← functionTokens text "vv_runs_write" "unsigned char *p, const vv_live_run *runs, unsigned n" "void"
  let (adjust,ts) ← num "p[0] = (unsigned char)(" ts
  let (lo,ts) ← address (← consume "+n); for (unsigned i=0; i<n; ++i) { memcpy(" ts)
  let (hi,ts) ← address (← consume ", &runs[i].lo, sizeof(size_t)); memcpy(" ts)
  complete ", &runs[i].hi, sizeof(size_t)); } }" ts
  return (adjust,⟨lo,hi⟩)

private def range (text : String) : Option Nat := do
  let args := "const unsigned char *p, size_t cap, size_t lo, size_t hi, bool live"
  let ts ← functionTokens text "vv_occupancy_range" args
  let ts ← consume "if (lo == hi) return true; unsigned tag = vv_run_count(p,cap);" ts
  let ts ← consume "if (!tag) return hi-lo == 1 ? (p[lo] != 0) == live : memchr(p+lo, !live, hi-lo) == NULL;" ts
  let ts ← consume "for (unsigned i=0; i+1<tag; ++i) { vv_live_run r=vv_run_read(p,i);" ts
  complete "if (r.lo >= hi) break; if (r.hi > lo) return live && r.lo <= lo && hi <= r.hi; } return !live; }" ts
  let ts ← functionTokens text "vv_slots_has_runs" "const vv_slots *s, uint64_t i"
  let (n,ts) ← num "return i < s->cap && vv_occupancy_range(s->used,s->cap,i,i+" ts
  complete ", true); }" ts
  return n

def parse (header : String) : Option Library := do
  let (offset,write) ← writer header
  return ⟨← tag header,← reader header,write,offset,← range header⟩

def checked (header : String) := parse header == some expected

theorem parsed (ok : checked header) : parse header = some expected := eq_of_beq ok

end Vive.C.Resources.Runs
