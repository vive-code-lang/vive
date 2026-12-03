-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Layout

/-! Match a Core word table against the initialization and indexing
    actions in the complete rendered C block. -/

namespace Vive.Core.Native.ScalarC.Workers
open Vive.C.Scalar

def table (t : WordTable) : Table :=
  ⟨.fixed ⟨false,t.width⟩,t.words.map (fun x => Int.ofNat x.toNat)⟩

def outside (x : Expr) (n : Nat) : Expr :=
  .unary .logicalNot (.binary .lt x (.literal .u64 n))

def lookup (x : Variable) (t : WordTable) (yes no : Nat) : Fragment :=
  let obj := Object.outer x.place
  let read := Expr.load obj
  ⟨[],[.branch (outside read t.words.size) (C.label no),
       .assign obj (.index (table t) read)],C.label yes⟩

end Vive.Core.Native.ScalarC.Workers
