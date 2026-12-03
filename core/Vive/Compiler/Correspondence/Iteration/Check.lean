-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Observations

/-! Validate the initializer, test and increment against the source command
    schedule. Reachability tracks whether the next legal operation on the
    counter is a test or an increment. A write to either reserved slot
    invalidates that fact until the next initialization. -/

namespace Vive.Compiler.Correspondence.Iteration
open Core Reference Frame Frame.Order Analysis.Reachable

abbrev Item := Surface.Frame.RangeItem Nat

def Item.dst : Item → Nat
  | .index dst | .byte dst _ | .word dst _ => dst

def Item.op (counter : Nat) : Item → Op
  | .index dst => .set dst (.reg counter)
  | .byte dst src => .byteLoad dst src (.reg counter) .u8
  | .word dst src => .load dst src (.reg counter)

structure Range where
  first : Arg
  limit : Nat
  index : Nat
  test : Nat
  body : Nat
  advance : Nat
  stop : Nat
  item : Option Item
  deriving Repr

def Range.seed (r : Range) := r.test - 1

/-- Extra local transfers in the order proof handle record fields and loans.
    Neither the counter nor its captured limit may be one of their destinations. -/
def privateWord (s : Script) (i : Nat) :=
  s.products.products.all (fun p => i != p.parent && !p.fields.contains i) &&
  !(s.frame.slots[i]?.any (·.ty.isLoan)) &&
  s.forms.all fun stmt => match stmt with
    | .effect (.lendOctets _ src) _ => src != i
    | _ => true

def Range.reserved (r : Range) (s : Script) (size : Nat) : Prop :=
  r.index < size ∧ r.index ≠ r.limit ∧
  r.seed < r.test ∧ r.test < r.body ∧ r.body ≤ r.advance ∧ r.advance + 1 < r.stop ∧
  (∀ item ∈ r.item.toList, item.dst < size ∧ r.body < r.advance) ∧
  privateWord s r.index ∧ privateWord s r.limit

instance : Decidable (Range.reserved r s size) := by unfold Range.reserved; infer_instance

def Range.stable (r : Range) (op : Op) := Homes.stable op r.index && Homes.stable op r.limit

/-- Only a successful test enters the body. A fallthrough or continue
    must run the increment before the test is ready again. -/
inductive Phase where
  | outside | ready | binding | running
  deriving DecidableEq, Hashable, Repr

instance : BEq Phase := instBEqOfDecidableEq

def Range.after (r : Range) (pc : Nat) (op : Op) (ok : Bool) (phase : Phase) : Phase :=
  if pc = r.seed then .ready
  else if pc = r.test then if ok then (if r.item.isSome then .binding else .running) else .outside
  else if pc = r.advance then .ready
  else if pc = r.body ∧ r.item.isSome then if ok then .running else .outside
  else if r.stable op then phase else .outside

def Range.binding (r : Range) (s : Order.Program) (phase : Phase) : Prop :=
  ∀ item ∈ r.item.toList, phase = .binding ∧ r.stable (item.op r.index) ∧
    (s.read r.body).bind (fun instr => match instr with | .step op .. => some op | _ => none) = some (item.op r.index)

instance : Decidable (Range.binding r s phase) := by unfold Range.binding; infer_instance

def Range.control (r : Range) (s : Order.Program) (pc : Nat) (phase : Phase) : Prop :=
  if pc = r.seed then
    s.read pc = some (.step (.set r.index r.first) r.test r.test)
  else if pc = r.test then
    phase = .ready ∧ s.read pc = some (.step (.cmp .lt (.reg r.index) (.reg r.limit)) r.body r.stop)
  else if pc = r.advance then
    phase = .running ∧ s.read pc = some (.step (.bin .add r.index (.reg r.index) (.lit 1)) (pc+1) (pc+1))
  else if pc = r.body then r.binding s phase
  else if pc = r.advance+1 then phase = .ready ∧ s.read pc = some (.jump r.test)
  else True

instance : Decidable (Range.control r s pc phase) := by unfold Range.control; infer_instance

def Range.at (r : Range) (dst : Nat) (phase : Phase) := if dst = r.stop then Phase.outside else phase

def refuses (g : Checked) (op : Op) := !(op matches .set ..) && Alignment.refusal g g op

def Range.edges (r : Range) (s : Order.Program) (at_ : Nat × Phase) :
    Result (List (Nat × Phase)) := do
  let (pc,phase) := at_
  if !decide (r.control s pc phase) then throw s!"PC {pc}: count loop disagrees with its {repr phase} phase"
  match s.read pc with
  | some (.jump j) => return [(j,r.at j phase)]
  | some (.step op y n) =>
    let yes := (y,r.at y (r.after pc op true phase))
    let no := (n,r.at n (r.after pc op false phase))
    return if refuses s.graph op then [yes,no] else [yes]
  | _ => return []

abbrev Range.reached (r : Range) (s : Order.Program) (pc : Nat) (phase : Phase) :=
  Reach [(0,Phase.outside)] (r.edges s) (pc,phase)

structure Valid (r : Range) (s : Order.Program) (size : Nat) : Prop where
  reserved : r.reserved s.script size
  control : ∀ pc phase, r.reached s pc phase → r.control s pc phase

def certify (r : Range) (s : Order.Program) (size : Nat) : Result (PLift (Valid r s size)) := do
  if reserved : r.reserved s.script size then
    match scan : reachableFromRoots [(0,Phase.outside)] (r.edges s) with
    | .error e => throw e
    | .ok _ =>
      return ⟨⟨reserved,by
        intro pc phase reached
        obtain ⟨_,exact_,closed⟩ := reachableFromRoots_exact scan
        obtain ⟨_,ok,_⟩ := closed _ ((exact_ _).mpr reached)
        by_cases h : r.control s pc phase
        · exact h
        · simp [Range.edges,h,throw,bind,Except.bind] at ok⟩⟩
  else throw "loop counter and captured endpoint need distinct private word slots"

end Vive.Compiler.Correspondence.Iteration
