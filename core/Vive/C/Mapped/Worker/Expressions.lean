-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution
import Vive.C.Mapped.Worker.Transfers

/-! Execute the parsed C labels. A restricted pointer formal names
a caller cell for the duration of a call. The memory behind record
and sequence arguments stays read-only throughout this profile. -/
namespace Vive.C.Mapped.Body
open Vive.Core.IR (Arg)

def value (s : Cells) : Arg → Option Datum
  | .lit n => some (.word n)
  | .reg i => s i

def word (s : Cells) (x : Arg) : Option UInt64 := do
  let .word n ← value s x | none
  return n

def boolean (s : Cells) (i : Nat) : Option Bool := do
  let .flag b ← s i | none
  return b

/-- Scalar operations see the word and flag cells in the same worker frame. -/
def scalars (cells : Cells) : Scalar.Store := fun i =>
  match cells i with
  | some (.word w) => some ⟨.u64,some w.toNat,true⟩
  | some (.flag flag) => some ⟨.int,some (if flag then 1 else 0),true⟩
  | _ => none

def compare (cmp : Vive.Core.IR.Cmp) (a b : UInt64) : Bool :=
  match cmp with
  | .eq => a == b
  | .lt => a < b
  | .le => a ≤ b

def Datum.member (v : Datum) (path : List Nat) : Option Datum :=
  path.foldlM (fun datum i => match datum with | .product xs => xs[i]? | _ => none) v

def Expr.eval (m : Space) (s : Cells) (vs : Vars) (e : Expr) (helpers : Scalar.Helpers := .specified) : Option Datum :=
  match e with
  | .wrap src depth ps => Transfers.enclosed s src depth ps
  | .member src path => (s src).bind (·.member path)
  | .value x => Body.value s x
  | .tag i => do
    let .tagged active .. ← s i | none
    return .word active.toUInt64
  | .fromFlag i => do
    let .flag b ← s i | none
    return .word (if b then 1 else 0)
  | .literal v => some (.flag v)
  | .different i j => do return .flag ((← boolean s i) != (← boolean s j))
  | .truncate term => do
    let n ← term.eval (values vs s) helpers
    return .word (Core.intWord n.val).toUInt32.toUInt64
  | .mask32 i k => do
    let n ← word s (.reg i)
    return .word (n.toUInt32 &&& k.toUInt32).toUInt64
  | .predicate term => do return .flag ((← term.eval (values vs s) helpers).val != 0)
  | .numeric term => do
    let n ← term.eval (values vs s) helpers
    return .word (Core.intWord n.val)
  | .field src access => do
    let .object ptr ← s src | none
    access.read m ptr
  | .length src => do return .word (← (← s src).length)
  | .item src e index => do
    let .sequence v ← s src | none
    e.load m v (← word s index)

def Test.eval (m : Space) (s : Cells) : Test → Option Bool
  | .cmp op a b => do return compare op (← word s a) (← word s b)
  | .flagEq i j => do return (← boolean s i) == (← boolean s j)
  | .equal i j => do
    let .text a ← s i | none
    let .text b ← s j | none
    m.equal a b

structure Point where
  label : String
  cells : Cells

end Vive.C.Mapped.Body
