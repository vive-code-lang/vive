-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Search.Adapter
import Vive.Core.Reference.Library.Bytes.Order.Read
import Vive.Core.Reference.Library.Bytes.Order.Guard.Reader
import Vive.Core.Reference.Library.UTF8.Raw.Reader
import Vive.Core.Reference.Library.Sparse.Sweep

/-! Initial functional rules for raw public library procedures.
    Status and payloads follow their Core frames, including
    ordinary refusals that carry a useful result. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog
open Reference Reference.Library Adapter
structure SortedKey where
  xs : Search.Words
  size : Search.fits xs
  sorted : Search.Sorted xs
  key : UInt64
  mem : Memory
  policy : RunPolicy
def search (q : Search.Query) (x : SortedKey) : Call :=
  ⟨q.args x.xs x.key,x.mem,x.policy,0,q.exit (Search.hit x.xs x.key),q.out x.xs x.key,x.mem⟩
def searchRule (q : Search.Query) (success refusal : String) :=
  rule "ViveProofs.Libraries.Authored.Catalog.search" "Sorted unsigned span of length <2^64 and a word key"
    success refusal "Retains the span and key and all memory" "constant" (search q)
    (fun p proc => do
      let d ← Search.Direct.certify? p proc q
      return ⟨⟨d.steps,0⟩,fun x => d.returns x.xs x.size x.sorted x.key x.policy x.mem⟩)

def byteOrder (q : Bytes.Order.Query) (x : Bytes.Order.Pair.Request) : Call :=
  ⟨Bytes.Order.PrefixWorker.args x.p,x.p.memory,x.policy,x.p.common,true,
   Bytes.Order.PrefixWorker.outputs x.p (q.answer x.p),x.p.memory⟩
def byteOrderRule (q : Bytes.Order.Query) (success : String) :=
  rule "ViveProofs.Libraries.Authored.Catalog.byteOrder" "Two byte views with lengths <2^64"
    success "Always succeeds" "Preserves descriptors and memory" "length of shorter view" (byteOrder q)
    (fun p proc => do
      let d ← Bytes.Order.Read.certify? p proc q
      return ⟨d.cost,fun x => d.runs x.p x.sized x.policy⟩)

private def bytes := "Empty or backed byte view with length <2^64"

def asciiPrefix := rule "Vive.Core.Reference.Library.Bytes.Scan.spec" bytes
  "Returns the index of the first byte ≥ 128, or the length if every byte is ASCII"
  "Always succeeds" "Preserves the view and memory" "view length" (Bytes.Scan.spec .ascii) (Bytes.Scan.raw? .ascii)

def commonPrefix := rule "Vive.Core.Reference.Library.Bytes.Scan.spec" "Two byte views with lengths <2^64"
  "Returns the first differing index, or the shorter length if the entire common range matches"
  "Always succeeds" "Preserves both views and memory" "length of shorter view"
  (Bytes.Scan.spec .common) (Bytes.Scan.raw? .common)

def utf8 := rule "Vive.Core.Reference.Library.UTF8.spec" bytes
  "Returns the complete byte length iff the view encodes Unicode scalars in their shortest forms"
  "Returns the valid prefix length and the invalid sequence length (1–3 bytes), or zero for a truncated suffix"
  "Preserves the view and memory" "view length" UTF8.spec UTF8.Raw.raw?

structure SparseInput where
  row : Sparse.Row
  size : row.length<2^64
  mem : Memory
  policy : RunPolicy
def sweep (x : SparseInput) : Call :=
  ⟨Sparse.slot (Sparse.entry 0 x.row),x.mem,x.policy,Sparse.count x.row,true,Sparse.slot (Sparse.blank x.row.length),
   Sparse.dispose x.row x.mem⟩
def sparse := rule "ViveProofs.Libraries.Authored.Catalog.sweep" "Sparse backing of capacity <2^64 with an exact occupied count"
  "Clears all live indices" "Always succeeds" "Retains allocation and releases each resident value in physical order"
  "number of live slots" sweep (fun _ q => do
    let d ← Sparse.Sweep.certify? q
    return ⟨⟨5,7⟩,fun x => by change Returns _ _ (5+7*_) _ _ _ _ _; rw [Nat.add_comm 5]; exact Sparse.Sweep.Certificate.sweeps d.down x.size⟩)

def byteGuard := rule "Bytes.Order.Guard.spec" "two byte views"
  "succeeds when their lengths and all corresponding octets are equal"
  "refuses a length or byte difference" "retains both descriptors and memory"
  "constant Reference instructions" Bytes.Order.Guard.spec Bytes.Order.Guard.read?

def basic : Registry
  | "lower_bound",[] => some (searchRule (.bound .lower) "First index with value ≥ key, or the span length" "Always succeeds")
  | "upper_bound",[] => some (searchRule (.bound .upper) "First index with value > key, or the span length" "Always succeeds")
  | "binary_search",[] => some (searchRule .binary "First index with value equal to key" "Returns the lower insertion index")
  | "byte_compare",[] => some (byteOrderRule .compare "Returns 0, 1 or 2 according to unsigned lexicographic order")
  | "byte_equal",[] => some (byteOrderRule .equal "Returns 1 iff the sequences are equal and 0 otherwise")
  | "byte_require_equal",[] => some byteGuard
  | "ascii_prefix_length",[] => some asciiPrefix
  | "byte_common_prefix",[] => some commonPrefix
  | "utf8_validate",[] => some utf8
  | "sparse_clear",[_] => some sparse
  | _,_ => none
end Catalog

end ViveProofs.Libraries.Authored
