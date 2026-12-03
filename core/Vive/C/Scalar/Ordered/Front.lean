-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Test
import Vive.C.Scalar.Motion.Facts
import Vive.C.Scalar.Ordered.Guard

/-! An inferred preheader is checked against its complete action
    list. The forward specification fixes the original comparison
    and the increment required at a completed lap. -/
namespace Vive.C.Scalar.Ordered

def Clock.spec (c : Clock) : Forward.Spec := ⟨readWord c.index,c.limit,c.inclusive,c.stride⟩
def Clock.reset (c : Clock) := Action.assign (.outer c.lap) (.literal .int 0)
def Clock.tick (c : Clock) := Motion.bump c.lap 1
def Clock.deps (c : Clock) := c.index :: Motion.sources c.limit
def Clock.state (c : Clock) := c.laps :: c.deps

structure Front where
  clock : Clock
  fallback : String
  guard : Guard
  count : List Action
  init : List Action
  forward : guard.count.forward? = some clock.spec
  terms : guard.count.actions? (.outer clock.laps) fallback = some count

def Front.tests (f : Front) := checks f.fallback f.guard.before ++ (f.count ++ checks f.fallback f.guard.after)
def Front.body (f : Front) := f.tests ++ (f.init ++ [f.clock.reset])
def Front.operands (f : Front) :=
  f.clock.deps ++ (f.guard.before ++ f.guard.after).flatMap Motion.sources

private def alternatives (c : Clock) :=
  let r := if c.inclusive then Core.IR.WordRelation.atMost else .less
  [Count.inline c.limit (readWord c.index),
   Count.runtime (readWord c.index) c.limit ⟨false,c.stride,false,0,r,false⟩]

private def prefixTests (dst : String) : List Action → List Expr × List Action
  | .branch (.unary .logicalNot test) label :: xs =>
    if dst == label then
      let (rest,values) := prefixTests dst xs
      (test::rest,values)
    else ([],.branch (.unary .logicalNot test) label :: xs)
  | xs => ([],xs)

def Front.read (c : Clock) (back : String) (acts : List Action) : Option Front :=
  (alternatives c).findSome? fun t => do
    if fw : t.forward? = some c.spec then
      match eq : t.actions? (.outer c.laps) back with
      | none => none
      | some ys =>
        let (pre,rest) := prefixTests back acts
        let (post,xs) := prefixTests back (rest.drop ys.length)
        let f := Front.mk c back ⟨pre,t,post⟩ ys xs.dropLast fw eq
        if f.body = acts then some f else none
    else none

abbrev Usable (inputs : List Place) (e : Expr) :=
  (Motion.Formula.read e).isSome ∧ Motion.sources e ⊆ inputs

def Testable (inputs : List Place) : Expr → Prop
  | .binary op x y => Motion.Comparison op ∧ Usable inputs x ∧ Usable inputs y
  | _ => False

instance : Decidable (Testable inputs e) := by unfold Testable; split <;> infer_instance

abbrev Tests (inputs : List Place) (xs : List Expr) := ∀ t ∈ xs, Testable inputs t
abbrev ApartFrom (a : Address) (key : Place) (xs : List Place) := ∀ p ∈ xs, a key ≠ a p

abbrev Permits (f : Front) (keys : List Place) (a : Address) (n : Motion.Need) :=
  let c := f.clock
  c.stride ≠ 0 ∧ c.laps ∈ keys ∧ ApartFrom a c.laps n.cells ∧
  c.index ∈ n.inputs ∧ Usable n.inputs c.limit ∧
  Tests n.inputs f.guard.before ∧ Tests (c.laps :: n.inputs) f.guard.after

end Vive.C.Scalar.Ordered
