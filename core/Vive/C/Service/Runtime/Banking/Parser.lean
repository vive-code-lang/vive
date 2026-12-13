-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Banking.Syntax
import Vive.C.Service.Runtime.Parser.Source

/-!
# Reading the four bank reservation helpers

The parser recognizes a single relaxed atomic update, an indexed
initialization loop, its reserving wrapper and the mutex-protected
pair. The field operands of the guarded claim are read from the
supplied C syntax.
-/
namespace Vive.C.Service.Runtime.Banking

namespace Parser
open Scalar (Tokens)
open Scalar.Header
open Runtime.Parser (definition)

def counter (ls : List String) : Option Counter := do
  let ts ← definition ls "uint64_t vv_rt_reserve_private" "size_t count"
  let .number base :: ts ← consume "static _Atomic uint64_t next = UINT64_C(" ts | none
  let .number shift :: ts ← consume ") <<" ts | none
  guard (base < 2^64 && shift < 64)
  complete "; return atomic_fetch_add_explicit(&next, count, memory_order_relaxed); }" ts
  return ⟨base,shift⟩

private def member (before : String) (ts : Tokens) : Option (Member × Tokens) := do
  match ← consume (before ++ " pair->") ts with
  | .name "pending" :: tail => some (.pending,tail)
  | .name "first" :: tail => some (.first,tail)
  | _ => none

def claim (ls : List String) : Option Claim := do
  let ts ← definition ls "uint64_t vv_rt_pair_first" "struct vive_bank_pair *pair"
  let ts ← consume "static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;" ts
  let ts ← consume "pthread_mutex_lock(&lock);" ts
  let (test,ts) ← member "if (" ts
  let (dst,ts) ← member ") {" ts
  let (count,ts) ← member "= vv_rt_reserve_private(" ts
  let (zero,ts) ← member ");" ts
  let .number cleared :: ts ← consume "=" ts | none
  let (reply,ts) ← member "; } uint64_t first =" ts
  complete "; pthread_mutex_unlock(&lock); return first; }" ts
  return ⟨test,dst,count,zero,cleared,reply⟩

def initializer (ls : List String) : Option Initializer := do
  let ts ← definition ls "void vv_rt_init_private_at" "struct vive_row *rows, size_t count, uint64_t first"
  let .number start :: ts ← consume "for (size_t i =" ts | none
  complete "; i < count; ++i) rows[i].bank = first + i; }" ts
  let outer ← definition ls "void vv_rt_init_private" "struct vive_row *rows, size_t count"
  complete "vv_rt_init_private_at(rows, count, vv_rt_reserve_private(count)); }" outer
  return ⟨start⟩

end Parser

end Vive.C.Service.Runtime.Banking
