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
open Read (skip after number)
open Runtime.Parser (functionBody)

def counter (ls : List String) : Option Counter :=
  functionBody ls "uint64_t vv_rt_reserve_private" "size_t count" do
    let base ← after "static _Atomic uint64_t next = UINT64_C(" number
    let shift ← after ") <<" number
    guard (base < 2^64 && shift < 64)
    skip "; return atomic_fetch_add_explicit(&next, count, memory_order_relaxed);"
    return ⟨base,shift⟩

private def member (before : String) : Read Member := do
  skip before
  match ← after "pair->" Read.named with
  | "pending" => return .pending
  | "first" => return .first
  | _ => failure

def claim (ls : List String) : Option Claim :=
  functionBody ls "uint64_t vv_rt_pair_first" "struct vive_bank_pair *pair" do
    skip "static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;"
    skip "pthread_mutex_lock(&lock);"
    let test ← member "if ("
    let dst ← member ") {"
    let count ← member "= vv_rt_reserve_private("
    let zero ← member ");"
    let cleared ← after "=" number
    let reply ← member "; } uint64_t first ="
    skip "; pthread_mutex_unlock(&lock); return first;"
    return ⟨test,dst,count,zero,cleared,reply⟩

def initializer (ls : List String) : Option Initializer := do
  functionBody ls "void vv_rt_init_private" "struct vive_row *rows, size_t count"
    (skip "vv_rt_init_private_at(rows, count, vv_rt_reserve_private(count));")
  functionBody ls "void vv_rt_init_private_at" "struct vive_row *rows, size_t count, uint64_t first" do
    let start ← after "for (size_t i =" number
    skip "; i < count; ++i) rows[i].bank = first + i;"
    return ⟨start⟩

end Parser

end Vive.C.Service.Runtime.Banking
