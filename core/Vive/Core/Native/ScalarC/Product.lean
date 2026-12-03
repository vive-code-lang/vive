-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Group
import Vive.Core.Optimize.WordProducts

/-! Check both output assignments and the jump of a physical C block
    that implements two adjacent Core word operations. -/
namespace Vive.Core.Native.ScalarC.Product
open Vive.C.Scalar
open Workers (binding WordArg HasType)

def hasPair (q : CheckedProc) := q.code.any fun i =>
  match i with
  | .step (.bin op dst x y) yes _ => (WordProducts.followedBy? q op dst x y yes).isSome
  | _ => false

def captured := Expr.load (.temp 0)

def pairBlock (x y : Expr) (hi lo : Variable) (next : Nat) : Fragment :=
  ⟨[.uwide],[.initializeConst 0 (WordProduct.full x y),
    .assign (.outer hi.place) (WordProduct.high captured),
    .assign (.outer lo.place) (WordProduct.low captured)],C.label next⟩

def expected (w : Worker) (pair : WordProducts.Pair) (x y : Arg) : Option Block := do
  return .transfer (pairBlock (← (Workers.layout w).arg x) (← (Workers.layout w).arg y)
    (← binding w pair.high) (← binding w pair.low) pair.finish)

abbrev Valid (w : Worker) (pcs : List Nat) (pair : WordProducts.Pair) (x y : Arg) (block : Block) :=
  pair.finish ∈ pcs ∧ WordArg w x ∧ WordArg w y ∧
    HasType w pair.high .u64 ∧ HasType w pair.low .u64 ∧ expected w pair x y = some block

inductive Point (q : CheckedProc) (w : Worker) (pcs : List Nat) : Instr → Block → Prop where
  | pair {block : Block} (found : WordProducts.followedBy? q first dst x y yes = some pair)
      (same : Valid w pcs pair x y block) : Point q w pcs (.step (.bin first dst x y) yes no) block

def check (q : CheckedProc) (w : Worker) (pcs : List Nat) (i : Instr) (b : Block) :
    Option (PLift (Point q w pcs i b)) :=
  match i with
  | .step (.bin op dst x y) yes _ =>
    match found : WordProducts.followedBy? q op dst x y yes with
    | none => none
    | some pair => if ok : Valid w pcs pair x y b then some ⟨.pair found ok⟩ else none
  | _ => none

abbrev rule : Group.Extra p texts := fun _ f _ i b => Point f.proc f.worker f.pcs i b
abbrev Image (p : Checked) (name symbol : String) (u : C.TranslationUnit) (notes : Typing.Notes) :=
  Group.Image p name symbol u notes rule

def inspect (p : Checked) (name symbol : String) (u : C.TranslationUnit) (notes : Typing.Notes) :
    Result (Image p name symbol u notes) :=
  Group.inspectUnitWith p name symbol u notes fun _ f _ i b => .ok (check f.proc f.worker f.pcs i b)

end Vive.Core.Native.ScalarC.Product
