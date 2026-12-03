-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Storage
import Vive.Core.Reference.Library.Adapter.Formula.Reader
import Vive.Core.Reference.Library.Adapter.Structure

/-! A collection contract describes values in the public frame using
    named inputs and operations on their contents. The result tree
    specifies the exit, output slots and ordered releases. -/
namespace Vive.Core.Reference.Library.Collection

open Adapter (Payload Formula Diagram)

inductive Metric where
  | arg (name : String)
  | length (s : Source)
  | capacity (s : Source)
  deriving DecidableEq
def Metric.value (r : Input) : Metric → UInt64
  | .arg n => r.scalar n
  | .length s => (s.len r).toUInt64
  | .capacity s => (s.cap r).toUInt64
inductive Operator where
  | quotient | remainder
  | word (s : Source)
  | byte (s : Source) (layout : ByteLayout)
  deriving DecidableEq
def Operator.execute (r : Input) (op : Operator) (a b : UInt64) := match op with
  | .quotient => a / b | .remainder => a % b
  | .word s => ((Store.words (r.store s))[a.toNat]?).getD 0
  | .byte s layout => (Store.bytes (r.store s)).wordAt r.mem a.toNat layout
abbrev Scalar := Formula Metric Operator
def evaluate (r : Input) (x : Scalar) := x.evalWith (Metric.value r) (Operator.execute r)
def compute (op : Operator) (a b : Scalar) := Formula.invoke op a b
def index (r : Input) (x : Scalar) := (evaluate r x).toNat
def length (s : Source) : Scalar := .var (.length s)
def capacity (s : Source) : Scalar := .var (.capacity s)
def arg (n : String) : Scalar := .var (.arg n)

inductive Object where
  | arg (name : String)
  | source (s : Source)
  | item (s : Source) (i : Scalar)
  | part (s : Source) (i n : Scalar)
  | wordPart (s : Source) (i n : Scalar)
  | bytePart (s : Source) (i n : Scalar)
  deriving DecidableEq
def Object.value (r : Input) : Object → Value
  | .arg n => r.object n
  | .source s => s.encode r
  | .item s i => (s.get r (index r i)).getD default
  | .part s i n => Store.part (r.store s) (index r i) (index r n)
  | .wordPart s i n => Store.wordPart (r.store s) (index r i) (index r n)
  | .bytePart s i n => Store.bytePart (r.store s) (index r i) (index r n)
abbrev Term := Payload Scalar Object
def bits (v : Scalar) : Term := .word v.asNumber
def object (id : String) : Term := .atom (.arg id)
def store (s : Source) : Term := .atom (.source s)
def element (s : Source) (i : Scalar) : Term := .atom (.item s i)
def part (s : Source) (i n : Scalar) : Term := .atom (.part s i n)
abbrev tuple := @Payload.tuple Scalar Object
def base (r : Input) : Adapter.Env Scalar Object where
  scalar := evaluate r
  object := Object.value r
  memory _ := r.mem
  policy := r.policy
def value (r : Input) (t : Term) := t.value (base r)

inductive Question where
  | cmp (op : IR.Cmp) (a b : Scalar)
  | has (s : Source) (i : Scalar)
  | range (s : Source) (i n : Scalar)
  | fits (s : Source) (i n : Scalar)
  | empty (s : Source)
  deriving DecidableEq
def Question.test (r : Input) : Question → Bool
  | .cmp op a b => op.eval (evaluate r a) (evaluate r b)
  | .has s i => (s.get r (index r i)).isSome
  | .range s i n => Store.inside (r.store s) (index r i) (index r n)
  | .fits s i n => decide (index r i + index r n ≤ s.len r)
  | .empty s => decide (s.len r = 0)

inductive Action where
  | drop (t : Term)
  | free (s : Source)
  deriving DecidableEq
def Action.apply (r : Input) (m : Memory) : Action → Memory
  | .drop t => Reference.release (value r t) m
  | .free s => {m with held := m.held-s.cap r}
def effect (r : Input) (trace : List Action) (n : Nat) := (trace.take n).foldl (Action.apply r) r.mem

abbrev Slot := Adapter.Symbol Scalar Term
abbrev Frame := Adapter.Structured Scalar Object
abbrev Fields := List (Option Term)
def fill (ts : List Term) : Fields := ts.map some
def frame (fs : Fields) : Frame := (fs.map (fun v => v.elim .vacant Payload.symbol)).toArray

structure Outcome where
  ok : Bool
  fields : Fields
  trace : List Action := []
abbrev Tree := Diagram Question
structure Contract where
  input : Fields
  result : Tree Outcome

def env (r : Input) (o : Outcome) := {base r with memory := effect r o.trace}
def Contract.pattern (c : Contract) (o : Outcome) : Adapter.Pattern Scalar Term :=
  ⟨frame c.input,o.ok,frame o.fields,o.trace.length⟩
def Contract.answer (c : Contract) (r : Input) := c.result.eval (Question.test r)
def interpret (r : Input) (fs : Fields) := (fs.map (Option.map (value r))).toArray
def Contract.spec (c : Contract) (r : Input) : Adapter.Call :=
  let o := c.answer r
  ⟨interpret r c.input,r.mem,r.policy,0,o.ok,interpret r o.fields,o.trace.foldl (Action.apply r) r.mem⟩

def yes (ts : List Term) : Tree (Option (List Term)) := .leaf (some ts)
def no : Tree (Option (List Term)) := .leaf none
def readOnly (inputs : List Term) (count : Nat) (tree : Tree (Option (List Term))) : Contract :=
  let args := fill inputs ++ List.replicate count none
  ⟨args,tree.bind fun v => .leaf (match v with
    | none => ⟨false,args,[]⟩
    | some ts => ⟨true,fill (inputs++ts),[]⟩)⟩
def success (ts : Fields) (xs : List Action := []) : Tree Outcome := .leaf ⟨true,ts,xs⟩
def refuse (ts : Fields) : Tree Outcome := .leaf ⟨false,ts,[]⟩

variable {c : Contract}
abbrev Branch (c : Contract) := c.result.Leaf
def classify (c : Contract) (r : Input) := c.result.choose (Question.test r)
abbrev Given {c : Contract} (b : Branch c) := Adapter.Sample (classify c) b
abbrev symbols (b : Branch c) (x : Given b) := env x.val b.out
abbrev world (b : Branch c) := Adapter.World.structured (symbols b)
abbrev Fact (b : Branch c) (q : Question) := {reply : Bool // ∀ x : Given b, Question.test x.val q = reply}
def ask (b : Branch c) (q : Question) : Option (Fact b q) :=
  if h : (q,true) ∈ b.val.tests then some ⟨true,fun x => Diagram.test x.property h⟩
  else if h : (q,false) ∈ b.val.tests then some ⟨false,fun x => Diagram.test x.property h⟩ else none

theorem number (x : Given (c:=c) b) (n : Adapter.Number Scalar) :
    (world b x).number n = evaluate x.val (Formula.get n) := by cases n <;> rfl
mutual
theorem valued (r : Input) (o : Outcome) : (t : Term) → t.value (env r o)=value r t
  | .word w => by cases w <;> rfl
  | .atom _ => rfl
  | .ref p => congrArg Value.reference (valued r o p)
  | .record fs => congrArg Value.record (fieldsValued r o fs)
theorem fieldsValued (r : Input) (o : Outcome) :
    (fs : Adapter.Fields Scalar Object) → fs.values (env r o)=fs.values (base r)
  | .nil => rfl
  | .cons h t => by
    simp only [Adapter.Fields.values,valued r o h,fieldsValued r o t,value]
end

theorem render (r : Input) (o : Outcome) (fs : Fields) :
    (env r o).structured.slots (frame fs)=interpret r fs := by
  simp only [Adapter.Env.slots,frame,interpret,List.map_toArray,List.map_map]
  apply congrArg List.toArray
  apply List.map_congr_left
  intro v _
  cases v
  · rfl
  · simp [valued]

theorem meaning (x : Given (c:=c) b) : (c.pattern b.out).eval (world b x)=c.spec x.val := by
  have same : c.answer x.val=b.out := (Diagram.outcome ..).symm.trans (congrArg Diagram.Leaf.out x.property)
  simp only [Contract.spec,same,Adapter.Pattern.eval,Contract.pattern,world,Adapter.World.structured,symbols,render]
  simp [Adapter.Env.structured,env,base,effect]

theorem follow (x : Given (c:=c) b) (h : b.out.trace[i]?=some a) :
    (world b x).memory (i+1)=a.apply x.val ((world b x).memory i) := by
  change effect x.val b.out.trace (i+1) = a.apply x.val (effect x.val b.out.trace i)
  simp [effect,List.take_add_one,h]

end Vive.Core.Reference.Library.Collection
