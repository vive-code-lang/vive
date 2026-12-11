-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Layout
import Vive.Core.IR.Comparison
import Vive.Core.Optimize.EffectPlan
import Vive.Core.Optimize.Loops.AccessControl
import Vive.Core.StoredWord.Scalar

namespace Vive.Core.Loops.AccessSummary

/-- A checked callee can access a literal index or an input word plus a
    displacement. The word expression wraps. Its caller proves the complete
    mathematical address fits the backing before selecting a reordered path. -/
structure Index where
  input : Option Nat := none
  offset : Nat := 0
  deriving BEq, DecidableEq, Inhabited, Repr

def Index.shift (x : Index) (offset : Nat) : Index := {x with offset := x.offset + offset}

structure Word where
  index : Option Index := none
  maximum : Nat := StoredWord.wordMax
  deriving BEq, Inhabited, Repr

def Word.literal (k : UInt64) : Word := ⟨some ⟨none,k.toNat⟩,k.toNat⟩

def Word.constant? (w : Word) : Option UInt64 := match w.index with
  | some ⟨none,n⟩ => some n.toUInt64
  | _ => none

def Word.join (a b : Word) : Word :=
  ⟨if a.index = b.index then a.index else none,max a.maximum b.maximum⟩

def Word.binary (op : Bin) (a b : Word) : Word :=
  match a.constant?, b.constant? with
  | some x, some y => .literal (op.eval x y)
  | x, y =>
    let index := match op,x,y with
      | .add,_,some k => a.index.map (·.shift k.toNat)
      | .add,some k,_ => b.index.map (·.shift k.toNat)
      | _,_,_ => none
    ⟨index,StoredWord.binaryUpper op x y a.maximum b.maximum⟩

/-- Literal tables are immutable. Their declared element width was checked
    once at admission, so a bounded variable lookup needs no table scan. -/
def Word.lookup? (w : Word) (table : WordTable) : Option Word :=
  if w.maximum < table.words.size then
    match w.constant? with
    | some k => table.words[k.toNat]?.map Word.literal
    | none => some ⟨none,2^table.width.bits-1⟩
  else none

structure Input where
  constant : Option UInt64 := none
  maximum : Nat := StoredWord.wordMax
  window : Option (Nat × Nat) := none
  deriving Inhabited

structure Access where
  view : Nat
  index : Index
  width : Nat
  write : Bool
  deriving BEq, Inhabited, Repr

/-- `outputs` and access roots use the outer callee's formal coordinates,
    including the effects of its nested checked calls. -/
structure Summary where
  outputs : Array Word
  accesses : Array Access
  deriving Inhabited, Repr

structure Invocation (p : CheckedProc) extends Summary where
  control : Nonempty (Control p)

private structure View where
  root : Nat
  offset : Nat := 0
  length : Option Nat := none
  deriving Inhabited

private def word (frame : Array Word) : Arg → Word
  | .lit k => .literal k
  | .reg i => frame[i]!

def Word.compare? (cmp : Cmp) (a b : Word) : Option Bool :=
  match a.constant?, b.constant? with
  | some x,some y => some (cmp.eval x y)
  | some x,none => if b.maximum < x.toNat then some false else none
  | none,some y => if a.maximum < y.toNat then some (!(cmp matches .eq)) else none
  | none,none =>
    if a.index.isSome && decide (a.index = b.index) then some (!(cmp matches .lt)) else none

def Word.refine (w : Word) (edge : IR.WordRelation) (other : Word) : Word :=
  {w with maximum := min w.maximum (edge.upperBound other.maximum)}

private def onComparison (frame : Array Word) (cmp : Cmp) (a b : Arg) (ok : Bool) :=
  let edge := cmp.edge ok
  let refine := fun (next : Array Word) (a b : Arg) (r : IR.WordRelation) => match a with
    | .reg i => if r.impliesLE then next.modify i (·.refine r (word frame b)) else next
    | .lit _ => next
  refine (refine frame a b edge) b a edge.flip

def Word.select (read : Arg → Word) (cmp : Cmp) (x y yes no : Arg) : Word :=
  match Word.compare? cmp (read x) (read y) with
  | some taken => read (if taken then yes else no)
  | none =>
    let a := read yes
    let b := read no
    let result := a.join b
    if StoredWord.selectsMin cmp x y yes no then {result with maximum := min a.maximum b.maximum}
    else result

private def access? (views : Array (Option View)) (slot : Nat) (address : Word)
    (width : Nat) (write : Bool) : Option Access := do
  let v ← views[slot]!
  guard (v.length.all fun size => address.maximum + width ≤ size)
  return ⟨v.root,(← address.index).shift v.offset,width,write⟩

private def enter (dst : Nat) (frame : Array Word) (seen : Array (Option (Array Word))) :=
  let incoming := (seen[dst]!).elim frame fun old => old.zipWith Word.join frame
  seen.set! dst (some incoming)

private def permitted (ty : Ty) :=
  ty.byteCarrier matches .word | .boolean | .octet | .owner | .span | .bytes | .mutbytes

/-- Interpret actual checked operations. Unknown predicates explore both
    arms, and only a normal success can terminate an accepted invocation.
    Every skipped access refusal contributes a caller range obligation.
    Keep the real invocation in the generated body and use its real outputs. -/
private partial def interpret (effects : EffectPlan) (p : CheckedProc) (inputs : Array Word)
    (supplied : Array (Option View)) (stack : List String) (fuel : Nat) : Option (Invocation p × Nat) := do
  guard (p.decl.nativeLeaf.isNone && !p.code.isEmpty && !stack.contains p.decl.name &&
    p.code.size ≤ fuel && p.decl.args.all (permitted ·.ty))
  let mut remaining := fuel - p.code.size
  let order ← ControlFlow.reversePostorder? (p.code.map Instr.successors)
  let slots := p.decl.slots.toArray
  let initial := inputs ++ Array.replicate p.decl.locals.length {}
  let views := supplied ++ p.decl.locals.toArray.map (fun s => match s.byteSource with
    | some (.input i) => supplied[i]! | _ => none)
  let mut seen : Array (Option (Array Word)) := (Array.replicate p.code.size none).set! 0 (some initial)
  let mut choices : Array (Option Choice) := Array.replicate p.code.size none
  let mut result : Option (Array Word) := none
  let mut accesses := #[]
  for pc in order.order do
    let some frame := seen[pc]! | continue
    choices := choices.set! pc (some .yes)
    match p.code[pc]! with
    | .fault | .ret false => return ← none
    | .ret true =>
      let out := frame.extract 0 p.decl.args.length
      result := some (result.elim out fun old => old.zipWith Word.join out)
    | .jump dst => seen := enter dst frame seen
    | .step op yes no =>
      let read := word frame
      let mut next := frame
      match op with
      | .cmp cmp a b =>
        let take := Word.compare? cmp (read a) (read b)
        if take != some true then
          choices := choices.set! pc (some (if take == some false then .no else .both))
          seen := enter no (onComparison frame cmp a b false) seen
        if take == some false then continue
        next := onComparison frame cmp a b true
      | .set dst a => next := frame.set! dst (read a)
      | .bin f dst a b => next := frame.set! dst ((read a).binary f (read b))
      | .lookup i table => next := frame.set! i (← frame[i]!.lookup? table)
      | .select cmp dst a b yes no => next := frame.set! dst (Word.select read cmp a b yes no)
      | .countZeros side dst a =>
        next := frame.set! dst (((read a).constant?.map fun n => .literal (side.count n)).getD ⟨none,64⟩)
      | .divmod q r a b =>
        let divisor := (← (read b).constant?).toNat
        guard (divisor > 0)
        next := (frame.set! q ⟨none,(read a).maximum/divisor⟩).set! r ⟨none,divisor-1⟩
      | .clear dst | .drop dst =>
        guard slots[dst]!.ty.isScalar
        next := frame.set! dst {}
      | .move src dst =>
        guard slots[src]!.ty.isScalar
        next := (frame.set! src {}).set! dst frame[src]!
      | .scalar dst (.copy src) | .scalar dst (.wordOfOctet src) | .scalar dst (.wordOfBool src) =>
        next := frame.set! dst frame[src]!
      | .scalar dst (.octetOfWord a) =>
        guard ((read a).maximum ≤ 255)
        next := frame.set! dst (read a)
      | .scalar dst (.boolSet b) => next := frame.set! dst (.literal (if b then 1 else 0))
      | .byteLoad dst view index layout =>
        accesses := accesses.push (← access? views view (read index) layout.bytes false)
        next := frame.set! dst ⟨none,layout.maxValue.toNat⟩
      | .load dst view index =>
        accesses := accesses.push (← access? views view (read index) 1 false)
        next := frame.set! dst {}
      | .byteStore view index a layout =>
        guard ((read a).maximum ≤ layout.maxValue.toNat)
        accesses := accesses.push (← access? views view (read index) layout.bytes true)
      | .store view index _ =>
        accesses := accesses.push (← access? views view (read index) 1 true)
      | .len dst view =>
        let v ← views[view]!
        accesses := accesses.push ⟨v.root,⟨none,v.offset⟩,0,false⟩
        next := frame.set! dst ((v.length.map fun n => .literal n.toUInt64).getD {})
      | .call name _ args windows =>
        let callee ← effects.procedure? name
        let actuals := args.toArray
        let mut lent := actuals.map fun i => views[i]!
        for w in windows do
          let v ← lent[w.position]!
          let start := (← (read w.start).constant?).toNat
          let count := (← (read w.count).constant?).toNat
          guard (v.length.all fun n => start + count ≤ n)
          accesses := accesses.push ⟨v.root,⟨none,v.offset+start⟩,count,false⟩
          lent := lent.set! w.position (some ⟨v.root,v.offset+start,some count⟩)
        let (s,left) ← interpret effects callee (actuals.map fun i => frame[i]!) lent (p.decl.name :: stack) remaining
        remaining := left
        accesses := accesses ++ s.accesses
        for (i,j) in args.zipIdx do
          if slots[i]!.ty.isScalar then next := next.set! i s.outputs[j]!
      | _ => return ← none
      seen := enter yes next seen
  let out ← result
  let control ← Control.certify? p order choices
  return (⟨⟨out,accesses.toList.eraseDups.toArray⟩,⟨control⟩⟩,remaining)

def issue? (effects : EffectPlan) (p : CheckedProc) (inputs : Array Input) (budget := 512) :
    Option (Invocation p) := do
  let formals := p.decl.args.toArray
  guard (inputs.size == formals.size)
  let words := inputs.mapIdx fun i input =>
    if formals[i]!.live && formals[i]!.ty.isScalar then
      (input.constant.map Word.literal).getD ⟨some ⟨some i,0⟩,input.maximum⟩
    else {}
  let views := formals.mapIdx fun i f =>
    if f.live && !f.ty.isScalar then
      let w := inputs[i]!.window
      some ⟨i,(w.map Prod.fst).getD 0,w.map Prod.snd⟩
    else none
  let summary := (← interpret effects p words views [] budget).1
  let guards := inputs.toList.zipIdx.filterMap fun (arg,i) => arg.window.map fun (start,count) =>
    (⟨i,⟨none,start⟩,count,false⟩ : Access)
  return {summary with accesses := guards.toArray ++ summary.accesses}

def project? (effects : EffectPlan) (name : String) (inputs : Array Input) (budget := 512) :
    Option Summary := do
  return (← issue? effects (← effects.procedure? name) inputs budget).toSummary

end Vive.Core.Loops.AccessSummary
