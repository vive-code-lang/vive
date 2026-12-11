-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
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

private structure Walk where
  frames : Array (Option (Array Word))
  choices : Array (Option Choice)
  remaining : Nat
  result : Option (Array Word) := none
  accesses : Array Access := #[]

private def Walk.enter (state : Walk) (dst : Nat) (frame : Array Word) :=
  let incoming := (state.frames[dst]!).elim frame fun old => old.zipWith Word.join frame
  {state with frames := state.frames.set! dst (some incoming)}

private def Walk.record (state : Walk) (access : Access) :=
  {state with accesses := state.accesses.push access}

/-- Apply a non-branching primitive, recording its demands on the caller. -/
private def Walk.advance (state : Walk) (slots : Array Slot) (views : Array (Option View))
    (frame : Array Word) (op : Op) (target : Nat) : Option Walk := do
  let read := word frame
  let mut next := frame
  let mut state := state
  match op with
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
    state := state.record (← access? views view (read index) layout.bytes false)
    next := frame.set! dst ⟨none,layout.maxValue.toNat⟩
  | .load dst view index =>
    state := state.record (← access? views view (read index) 1 false)
    next := frame.set! dst {}
  | .byteStore view index a layout =>
    guard ((read a).maximum ≤ layout.maxValue.toNat)
    state := state.record (← access? views view (read index) layout.bytes true)
  | .store view index _ =>
    state := state.record (← access? views view (read index) 1 true)
  | .len dst view =>
    let v ← views[view]!
    state := state.record ⟨v.root,⟨none,v.offset⟩,0,false⟩
    next := frame.set! dst ((v.length.map fun n => .literal n.toUInt64).getD {})
  | _ => none
  return state.enter target next

/-- Narrow the actual views and retain each parent range obligation. -/
private def lend (frame : Array Word) (views : Array (Option View)) (accesses : Array Access) :
    List CallWindow → Option (Array (Option View) × Array Access)
  | [] => some (views,accesses)
  | w::rest => do
    let v ← views[w.position]!
    let start := (← (word frame w.start).constant?).toNat
    let count := (← (word frame w.count).constant?).toNat
    guard (v.length.all fun n => start + count ≤ n)
    let offset := v.offset + start
    let view := views.set! w.position (some ⟨v.root,offset,some count⟩)
    lend frame view (accesses.push ⟨v.root,⟨none,offset⟩,count,false⟩) rest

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
  let order ← ControlFlow.reversePostorder? (p.code.map Instr.successors)
  let slots := p.decl.slots.toArray
  let initial := inputs ++ Array.replicate p.decl.locals.length ({} : Word)
  let views := supplied ++ p.decl.locals.toArray.map (fun s => match s.byteSource with
    | some (.input i) => supplied[i]! | _ => none)
  let start : Walk := {
    frames := (Array.replicate p.code.size none).set! 0 (some initial)
    choices := Array.replicate p.code.size none
    remaining := fuel - p.code.size }
  let state ← order.order.foldlM (step slots views) start
  let out ← state.result
  let control ← Control.certify? p order state.choices
  return (⟨⟨out,state.accesses.toList.eraseDups.toArray⟩,⟨control⟩⟩,state.remaining)
where
  step (slots : Array Slot) (views : Array (Option View)) (state : Walk) (pc : Nat) : Option Walk := do
    let some frame := state.frames[pc]! | return state
    -- A certified choice goes forward. Consume the input so that
    -- straight-line transfers can update the word array in place.
    let state := {state with frames := state.frames.set! pc none, choices := state.choices.set! pc (some .yes)}
    match p.code[pc]! with
    | .fault | .ret false => none
    | .ret true =>
      let out := frame.extract 0 p.decl.args.length
      return {state with result := some (state.result.elim out fun old => old.zipWith Word.join out)}
    | .jump dst => return state.enter dst frame
    | .step (.cmp cmp a b) yes no =>
      let refined := onComparison frame cmp a b
      match Word.compare? cmp (word frame a) (word frame b) with
      | some true => return state.enter yes (refined true)
      | some false =>
        let refused := {state with choices := state.choices.set! pc (some .no)}
        return refused.enter no (refined false)
      | none =>
        let both := {state with choices := state.choices.set! pc (some .both)}
        return (both.enter no (refined false)).enter yes (refined true)
    | .step (.call name _ args windows) yes _ =>
      let callee ← effects.procedure? name
      let actuals := args.toArray
      let (lent,accesses) ← lend frame (actuals.map (views[·]!)) state.accesses windows
      let (s,left) ← interpret effects callee (actuals.map (frame[·]!)) lent (p.decl.name :: stack) state.remaining
      let next := Vive.Analysis.Indexed.foldl args frame fun out j i =>
        if slots[i]!.ty.isScalar then out.set! i s.outputs[j]! else out
      let state := {state with remaining := left, accesses := accesses ++ s.accesses}
      return state.enter yes next
    | .step op yes _ => state.advance slots views frame op yes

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
  let guards := Vive.Analysis.Indexed.filterMap inputs.toList fun i arg => arg.window.map fun (start,count) =>
    (⟨i,⟨none,start⟩,count,false⟩ : Access)
  return {summary with accesses := guards.toArray ++ summary.accesses}

def project? (effects : EffectPlan) (name : String) (inputs : Array Input) (budget := 512) :
    Option Summary := do
  return (← issue? effects (← effects.procedure? name) inputs budget).toSummary

end Vive.Core.Loops.AccessSummary
