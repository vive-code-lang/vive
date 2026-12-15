-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLayout
import Vive.Core.Optimize.Loops.Elements.Plan
import Vive.Core.Optimize.Loops.WordPath
import Vive.Core.StoredWord.Scalar

namespace Vive.Core.Loops.Ordered

private inductive Scalar where
  | input (home : Nat) | literal (value : UInt64) | shifted | selectedByte | other
  deriving BEq, Inhabited

private def scalarBin (op : IR.Bin) (x y : Scalar) : Scalar :=
  match x,y with
  | .literal a,.literal b => .literal (op.eval a b)
  | .input 0,.input 1 => match op with | .shr => .shifted | _ => .other
  | .shifted,.literal 255 | .literal 255,.shifted => match op with | .band => .selectedByte | _ => .other
  | .literal 0,v => match op with | .xor | .add | .bor => v | _ => .other
  | v,.literal 0 => match op with | .xor | .add | .bor | .sub | .shl | .shr => v | _ => .other
  | .literal 1,v | v,.literal 1 => match op with | .mul => v | _ => .other
  | _,_ => .other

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
  split <;> (try split) <;> simp_all [Scalar.agrees, IR.Bin.eval, UInt64.and_comm]

/-- Evaluate the concrete scalar mapper along a pure, returning path. Captures
    may be specialized at the map entry. Unknown scalar results stay unknown. -/
private def mapperSummary? (p : CheckedProc) (spec : MapSpec) :
    Option ((Scalar × Nat) × (Scalar × Nat)) := do
  guard p.decl.nativeLeaf.isNone
  -- Longer or cyclic mappers still run as original checked calls. This budget
  -- limits only the optional identity, lane and range summary.
  let path ← WordPath.collect? p (min p.code.size 128) 0
  let initial := (Array.range p.decl.slotCount).map fun i =>
    if (p.decl.args[i]?).any (fun s => s.live && s.ty == .word) then
      some (Scalar.input i, if i == 0 then spec.input.maxValue.toNat else StoredWord.wordMax)
    else none
  let literal := fun | IR.Arg.lit n => some n | .reg _ => none
  let run : Bool → Option (Scalar × Nat) := fun capture => do
    let mut values := initial
    -- The two facts serve different guards. The expression assumes a
    -- zero capture. Its bound allows any capture fitting the output.
    if capture then values := values.set! 1 (some (.literal 0,spec.output.maxValue.toNat))
    for op in path.val do
      let read : Arg → Option (Scalar × Nat)
        | .reg i => values[i]!
        | .lit x => some (.literal x,x.toNat)
      match op with
      | .set d a => values := values.set! d (some (← read a))
      | .bin f d a b =>
        let (x,m) ← read a
        let (y,n) ← read b
        let limit := StoredWord.binaryUpper f (literal a) (literal b) m n
        values := values.set! d (some (scalarBin f x y,limit))
    values[0]!
  let ordinary ← run false
  let captured ← if spec.capture == some .word then run true else some ordinary
  return (ordinary,captured)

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

/-- Check the store and backedge. Distinct exits name a possible refusal. -/
private def store? (p : CheckedProc) (spec : MapSpec) (invocation : Invocation)
    (head dst written : Nat) : Option (Option Nat) := do
  let .step (.byteStore view (.reg index) (.reg value) output) next bad ← p.code[invocation.success]? | none
  guard (view == dst && index == written && value == invocation.sample && output == spec.output &&
    (next == bad || refused p bad))
  let back ← advance? p next written output.bytes
  if back != head then
    let .jump target ← p.code[back]? | none
    guard (target == head)
  return if next == bad then none else some bad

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
  let refusal ← store? p spec invocation head dst e.written
  let output := spec.output
  let mapper ← program.findProc? spec.mapper
  let unknown := (Scalar.other,UInt64.size)
  let ((result,maximum),(specialized,guarded)) := (mapperSummary? mapper spec).getD (unknown,unknown)
  let identity := result == .input 0
  let checked := output.bytes < 8 && (!identity || spec.input.bytes > output.bytes)
  let overflow := if checked then refusal else none
  let zeroIdentity := !identity && spec.capture == some .word && specialized == .input 0
  return {
    input := spec.input, output, source := 0, destination := dst, read := e.read, written := e.written,
    length := e.length, finish := e.finish, invocation, capture := spec.capture.map (fun c => (c,dst+1)), overflow,
    identity, zeroIdentity, selectedByte := result == .selectedByte,
    valueFit := maximum ≤ spec.output.maxValue.toNat,
    captureFit := spec.capture == some .word && guarded ≤ spec.output.maxValue.toNat}

end Vive.Core.Loops.Ordered
