-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLayout
import Vive.Core.Optimize.Loops.Elements.Plan
import Vive.Core.Optimize.Loops.WordPath
import Vive.Core.StoredWord.Transfer

namespace Vive.Core.Loops.Ordered

private inductive Scalar where
  | input (home : Nat) | literal (value : UInt64) | shifted | selectedByte | other
  deriving BEq, Inhabited

private def scalarAt (values : Array Scalar) : Arg → Scalar
  | .reg i => values[i]!
  | .lit x => .literal x

private def scalarBin (op : IR.Bin) (x y : Scalar) : Scalar :=
  match op,x,y with
  | _,.literal a,.literal b => .literal (op.eval a b)
  | .shr,.input 0,.input 1 => .shifted
  | .band,.shifted,.literal 255 | .band,.literal 255,.shifted => .selectedByte
  | .xor,.literal 0,v | .xor,v,.literal 0 | .add,.literal 0,v | .add,v,.literal 0
  | .sub,v,.literal 0 | .bor,.literal 0,v | .bor,v,.literal 0
  | .shl,v,.literal 0 | .shr,v,.literal 0 | .mul,v,.literal 1 | .mul,.literal 1,v => v
  | _,_,_ => .other

private def Scalar.agrees (input : Nat → UInt64) (value : UInt64) : Scalar → Prop
  | .input home => value = input home
  | .literal n => value = n
  | .shifted => value = input 0 >>> (input 1 % 64)
  | .selectedByte => value = (input 0 >>> (input 1 % 64)) &&& 255
  | .other => True

/-- Every nonunknown scalar fact used to bypass a mapper agrees with the
    original wrapping word operation, including the capture's modulo-64 shift. -/
private theorem scalarBin_agrees (a : x.agrees input v) (b : y.agrees input w) :
    (scalarBin op x y).agrees input (op.eval v w) := by
  unfold scalarBin
  split <;> simp_all [Scalar.agrees, IR.Bin.eval, UInt64.and_comm]

/-- Evaluate the concrete scalar mapper along a pure, returning path. Captures
    may be specialized at the map entry. Unknown scalar results stay unknown. -/
private def mapperSummary (p : CheckedProc) (spec : MapSpec) :
    Scalar × Scalar × Nat × Nat := Id.run do
  let unknown := (Scalar.other,Scalar.other,UInt64.size,UInt64.size)
  if p.decl.nativeLeaf.isSome then return unknown
  -- Longer or cyclic mappers still run as original checked calls. This budget
  -- limits only the optional identity, lane and range summary.
  let some path := WordPath.collect? p (min p.code.size 128) 0 | return unknown
  let mut values := (Array.range p.decl.slots.length).map Scalar.input
  let mut specialized := values
  let mut ranges := (StoredWord.entry p).put 0 (StoredWord.encode spec.input.maxValue.toNat)
  let mut guarded := ranges
  let mut live := (Array.range p.decl.slots.length).map fun i =>
    (p.decl.args[i]?).any fun s => s.live && s.ty == .word
  if spec.capture == some .word then
    specialized := specialized.set! 1 (.literal 0)
    guarded := guarded.put 1 (StoredWord.encode spec.output.maxValue.toNat)
  for op in path.val do
    let initialized := fun (a : Arg) => match a with
      | .reg i => live[i]!
      | .lit _ => true
    match op with
    | .set d a =>
      unless initialized a do return unknown
      values := values.set! d (scalarAt values a)
      specialized := specialized.set! d (scalarAt specialized a)
      live := live.set! d true
    | .bin f d a b =>
      unless initialized a && initialized b do return unknown
      values := values.set! d (scalarBin f (scalarAt values a) (scalarAt values b))
      specialized := specialized.set! d (scalarBin f (scalarAt specialized a) (scalarAt specialized b))
      live := live.set! d true
    ranges := StoredWord.transfer ranges op.op true
    guarded := StoredWord.transfer guarded op.op true
  return (values[0]!,specialized[0]!,StoredWord.Frame.upper ranges (.reg 0),StoredWord.Frame.upper guarded (.reg 0))

private def advance? (p : CheckedProc) (pc cursor width : Nat) : Option Nat := do
  let .step (.bin .add dst (.reg src) (.lit k)) next _ ← p.code[pc]? | none
  guard (dst == cursor && src == cursor && k.toNat == width)
  return next

private structure Endpoints where
  read : Nat
  length : Nat
  first : Nat
  finish : Nat
  written : Nat

@[noinline] private def loopEndpoints? (p : CheckedProc) (head : Nat) : Option Endpoints := do
  let .step (.cmp .lt (.reg read) (.reg length)) first finish ← p.code[head]? | none
  let .step (.set out (.reg written)) ret _ ← p.code[finish]? | none
  guard ((p.code[ret]? matches some (.ret true)) && out+1 == p.decl.args.length)
  return ⟨read,length,first,finish,written⟩

private def refused (p : CheckedProc) (pc : Nat) : Bool :=
  p.code[pc]? matches some (.ret false)

@[noinline] private def invoke? (p : CheckedProc) (spec : MapSpec) (e : Endpoints) (dst : Nat) : Option Invocation := do
  let .step (.byteLoad sample view (.reg index) input) next no ← p.code[e.first]? | none
  guard (view == 0 && index == e.read && input == spec.input && (next == no || refused p no))
  let pc ← advance? p next e.read input.bytes
  let (pc,capture) ← match spec.capture with
    | none => pure (pc,none)
    | some .bytes => pure (pc,some (dst+1))
    | some .word => do
      let .step (.set tmp (.reg context)) call _ ← p.code[pc]? | none
      guard (context == dst+1)
      pure (call,some tmp)
  let temps := if spec.capture == some .word then capture.toList else []
  let homes := e.read :: e.written :: e.length :: sample :: temps
  guard (homes.Nodup && homes.all fun i =>
    p.decl.args.length ≤ i && (p.decl.slots[i]?).any (·.ty == .word))
  let .step op yes no ← p.code[pc]? | none
  let .call name [] args [] := op | none
  guard (name == spec.mapper && args == sample :: capture.toList && refused p no)
  return ⟨pc,op,sample,capture,yes,no⟩

/-- Match one checked lap of the generated map. Both accesses must use their
    declared layout and the call must receive the word just read. -/
def elements? (program : Checked) (p : CheckedProc) (head : Nat) : Option Elements := do
  let spec ← p.decl.byteMap
  guard (!spec.reverseInput)
  let e ← loopEndpoints? p head
  let dst := if spec.inPlace then 0 else 1
  let occupied := p.occupiedAt head
  guard ([0,dst,e.read,e.written,e.length].all occupied &&
    (spec.capture.isNone || occupied (dst+1)))
  let invocation ← invoke? p spec e dst
  let .step (.byteStore view (.reg index) (.reg value) output) next bad ← p.code[invocation.success]? | none
  guard (view == dst && index == e.written && value == invocation.sample && output == spec.output &&
    (next == bad || refused p bad))
  let back ← advance? p next e.written output.bytes
  if back != head then
    let .jump target ← p.code[back]? | none
    guard (target == head)
  let mapper ← program.findProc? spec.mapper
  let (result,specialized,maximum,guarded) := mapperSummary mapper spec
  let identity := result == .input 0
  let checked := output.bytes < 8 && (!identity || spec.input.bytes > output.bytes)
  let overflow := if checked && next != bad then some bad else none
  let zeroIdentity := !identity && spec.capture == some .word && specialized == .input 0
  return {
    input := spec.input, output, source := 0, destination := dst, read := e.read, written := e.written,
    length := e.length, finish := e.finish, invocation, capture := spec.capture.map (fun c => (c,dst+1)), overflow,
    identity, zeroIdentity, selectedByte := result == .selectedByte,
    valueFit := maximum ≤ spec.output.maxValue.toNat,
    captureFit := spec.capture == some .word && guarded ≤ spec.output.maxValue.toNat}

end Vive.Core.Loops.Ordered
