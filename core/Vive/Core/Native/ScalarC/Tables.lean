-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Layout
import Vive.Core.Native.Progression

/-! Match an indexed or calculated table value and the bound on its key. -/

namespace Vive.Core.Native.ScalarC.Workers
open Vive.C.Scalar

def table (t : WordTable) : Table :=
  ⟨.fixed ⟨false,t.width⟩,t.words.map (fun x => Int.ofNat x.toNat)⟩

def outside (x : Expr) (n : Nat) : Expr :=
  .unary .logicalNot (.binary .lt x (.literal .u64 n))

/-- A shared literal can keep its stored representation even when its rows
    form a progression. Both representations must read the same index. -/
def entry (t : WordTable) (i : Expr) (stored : Bool) : Expr :=
  match if stored then none else Progression.infer? t.words with
  | none => .index (table t) i
  | some p => .binary .add (.literal .u64 p.first.toNat)
      (.binary .mul (.literal .u64 p.step.toNat) i)

def lookup (x : Variable) (t : WordTable) (yes no : Nat) (stored : Bool) : Fragment :=
  let obj := Object.outer x.place
  let read := Expr.load obj
  ⟨[],[.branch (outside read t.words.size) (C.label no),
       .assign obj (entry t read stored)],C.label yes⟩

end Vive.Core.Native.ScalarC.Workers
