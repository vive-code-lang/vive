-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLayout
import Vive.Core.LowWordPlan
import Vive.Core.StoredWordPlan

namespace Vive.Core.Loops.Ordered

/-- The provenance of an eight-bit field in a word during one scalar iteration. -/
private inductive Byte where
  | literal (n : UInt8)
  | input (position : Nat)
  | result (position : Nat)
  deriving BEq, Inhabited

private inductive Word where
  | cursor (home offset : Nat)
  | lanes (bytes : Array Byte)
  | unknown
  deriving BEq, Inhabited

private def lanes (byte : Nat → Byte) : Word :=
  .lanes ((Array.range 8).map byte)

private def literal (n : UInt64) : Word :=
  lanes fun i => .literal ((n >>> (i*8).toUInt64).toUInt8)

private def layoutWord (layout : ByteLayout) (byte : Nat → Byte) : Word :=
  lanes fun i => if i < layout.bytes then byte (if layout.bigEndian then layout.bytes-1-i else i)
    else .literal 0

private def byteBinary (op : IR.Bin) (x y : Byte) : Option Byte :=
  match op,x,y with
  | .xor, .literal 0, a | .xor, a, .literal 0 | .bor, .literal 0, a | .bor, a, .literal 0 => some a
  | .band, .literal 0, _ | .band, _, .literal 0 => some (.literal 0)
  | .band, .literal 255, a | .band, a, .literal 255 => some a
  | .xor, .literal a, .literal b => some (.literal (a ^^^ b))
  | .band, .literal a, .literal b => some (.literal (a &&& b))
  | .bor, .literal a, .literal b => some (.literal (a ||| b))
  | _, _, _ => none

private def Byte.evaluate (read mapped : Nat → UInt8) : Byte → UInt8
  | .literal x => x
  | .input i => read i
  | .result i => mapped i

private def logicalByte : IR.Bin → UInt8 → UInt8 → UInt8
  | .band, a, b => a &&& b
  | .bor, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | _,_,_ => 0

private theorem byteBinary_agrees (read mapped : Nat → UInt8) (selected : byteBinary op x y = some z) :
    z.evaluate read mapped = logicalByte op (x.evaluate read mapped) (y.evaluate read mapped) := by
  unfold byteBinary at selected
  split at selected <;> cases selected <;> simp [logicalByte,Byte.evaluate]
  all_goals
    apply UInt8.toBitVec_inj.mp
    first | exact BitVec.allOnes_and.symm | exact BitVec.and_allOnes.symm

private def wordAt (words : Array Word) : Arg → Word
  | .lit n => literal n
  | .reg i => words[i]?.getD .unknown

private def binary (words : Array Word) (op : IR.Bin) (a b : Arg) : Option Word := do
  let x := wordAt words a
  if let .lit k := b then
    if let .cursor h d := x then
      if op matches .add then return .cursor h (d+k.toNat)
    if let .lanes v := x then
      let shift := k.toNat % 64
      if shift % 8 == 0 then
        if op matches .shl then
          return lanes fun i => if shift/8 ≤ i then v[i-shift/8]! else .literal 0
        if op matches .shr then
          return lanes fun i => v[i+shift/8]?.getD (.literal 0)
  let .lanes l := x | none
  let .lanes r := wordAt words b | none
  return .lanes (← (Array.range 8).mapM fun i => byteBinary op l[i]! r[i]!)

structure Invocation where
  pc : Nat
  op : Op
  sample : Nat
  captureHome : Option Nat
  success : Nat
  refusal : Nat
  deriving Inhabited

/-- An ordered operation on complete input and output elements. The call and
    its ordinary and exceptional exits belong to the original checked site. -/
structure Elements where
  input : ByteLayout
  output : ByteLayout
  source : Nat
  destination : Nat
  read : Nat
  written : Nat
  length : Nat
  finish : Nat
  invocation : Invocation
  capture : Option (MapCapture × Nat)
  overflow : Option Nat
  identity : Bool := false
  zeroIdentity : Bool := false
  selectedByte : Bool := false
  valueFit : Bool := false
  captureFit : Bool := false
  deriving Inhabited

private structure State where
  words : Array Word
  reads : List Nat := []
  stores : List Nat := []
  invocation : Option Invocation := none
  overflow : Option Nat := none

private def State.assign (s : State) (p : CheckedProc) (home : Nat) (value : Word) : Option State := do
  guard (p.decl.args.length ≤ home && (p.decl.slots[home]?).any (·.ty == .word))
  return {s with words := s.words.set! home value}

private def terminalRefusal (p : CheckedProc) (pc : Nat) : Bool :=
  p.code[pc]? matches some (.ret false)

private def transfer (p : CheckedProc) (spec : MapSpec) (mapped : Word) (src dst read written : Nat)
    (s : State) (pc : Nat) (op : Op) (yes no : Nat) : Option State := do
  let arg := wordAt s.words
  let failure := yes == no || terminalRefusal p no
  match op with
  | .set d a => s.assign p d (arg a)
  | .bin f d a b => s.assign p d (← binary s.words f a b)
  | .byteLoad d view idx layout =>
    let .cursor h offset := arg idx | none
    guard (s.invocation.isNone && view == src && h == read && failure &&
      offset + layout.bytes ≤ spec.input.bytes)
    let next ← s.assign p d (layoutWord layout fun i => .input (offset+i))
    return {next with reads := (List.range' offset layout.bytes) ++ s.reads}
  | .call name [] args [] =>
    let sample :: tail := args | none
    guard (s.invocation.isNone && name == spec.mapper && terminalRefusal p no &&
      arg (.reg sample) == layoutWord spec.input .input)
    let capture ← match spec.capture,tail with
      | none, [] => pure none
      | some .word, [i] => do
        guard (p.decl.args.length ≤ i && i != sample && arg (.reg i) == .cursor (dst+1) 0)
        pure (some i)
      | some .bytes, [i] => do guard (i == dst+1); pure (some i)
      | _,_ => none
    let next ← s.assign p sample mapped
    let words := if spec.capture == some .word then next.words.set! capture.get! .unknown else next.words
    return {next with words, invocation := some ⟨pc,op,sample,capture,yes,no⟩}
  | .cmp .le value (.lit limit) =>
    guard (s.invocation.isSome && s.stores.isEmpty && arg value == mapped &&
      limit == spec.output.maxValue && failure)
    return {s with overflow := if yes == no then s.overflow else some no}
  | .byteStore view idx value layout =>
    let .cursor h offset := arg idx | none
    let .lanes bytes := arg value | none
    let .lanes output := mapped | none
    guard (s.invocation.isSome && view == dst && h == written && failure &&
      offset+layout.bytes ≤ spec.output.bytes)
    for j in [:layout.bytes] do
      guard (bytes[layout.shiftAt j / 8]! == output[spec.output.shiftAt (offset+j) / 8]!)
    -- The checked wide store can itself impose a range check on the mapped word.
    let mut overflow := s.overflow
    if layout.bytes < 8 && !(bytes.extract layout.bytes 8).all (· == .literal 0) then
      guard (offset == 0 && layout == spec.output && arg value == mapped && failure)
      if yes != no then overflow := some no
    return {s with overflow, stores := (List.range' offset layout.bytes) ++ s.stores}
  | _ => none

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

private inductive WordPath (p : CheckedProc) : Nat → List Op → Prop where
  | done (atPC : p.code[pc]? = some (.ret true)) : WordPath p pc []
  | jump (atPC : p.code[pc]? = some (.jump target)) (rest : WordPath p target ops) : WordPath p pc ops
  | assign (atPC : p.code[pc]? = some (.step (.set d a) yes no)) (rest : WordPath p yes ops) :
      WordPath p pc (.set d a :: ops)
  | bin (atPC : p.code[pc]? = some (.step (.bin f d a b) yes no)) (rest : WordPath p yes ops) :
      WordPath p pc (.bin f d a b :: ops)

private def wordPath? (p : CheckedProc) : Nat → (pc : Nat) → Option { ops // WordPath p pc ops }
  | 0, _ => none
  | fuel+1, pc => do
    match atPC : (p.code[pc]? : Option Instr) with
    | some (.ret true) => return ⟨[],.done atPC⟩
    | some (.jump target) =>
      let ⟨ops,rest⟩ ← wordPath? p fuel target
      return ⟨ops,.jump atPC rest⟩
    | some (.step (.set d a) yes _) =>
      let ⟨ops,rest⟩ ← wordPath? p fuel yes
      return ⟨.set d a :: ops,.assign atPC rest⟩
    | some (.step (.bin f d a b) yes _) =>
      let ⟨ops,rest⟩ ← wordPath? p fuel yes
      return ⟨.bin f d a b :: ops,.bin atPC rest⟩
    | _ => none

/-- Evaluate the concrete scalar mapper along a pure, returning path. Captures
    may be specialized at the map entry. Unknown scalar results stay unknown. -/
private def mapperSummary (p : CheckedProc) (spec : MapSpec) :
    Scalar × Scalar × Nat × Nat := Id.run do
  let unknown := (Scalar.other,Scalar.other,UInt64.size,UInt64.size)
  if p.decl.foreignSymbol.isSome then return unknown
  -- Longer or cyclic mappers still run as original checked calls. This budget
  -- limits only the optional identity, lane and range summary.
  let some path := wordPath? p (min p.code.size 128) 0 | return unknown
  let mut values := (Array.range p.decl.slots.length).map Scalar.input
  let mut specialized := values
  let mut ranges := (StoredWord.entry p).setIfInBounds 0 (StoredWord.encode spec.input.maxValue.toNat)
  let mut guarded := ranges
  let mut live := (Array.range p.decl.slots.length).map fun i =>
    (p.decl.args[i]?).any fun s => s.live && s.ty == .word
  if spec.capture == some .word then
    specialized := specialized.set! 1 (.literal 0)
    guarded := guarded.set! 1 (StoredWord.encode spec.output.maxValue.toNat)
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
    | _ => return unknown
    ranges := StoredWord.transfer ranges op true
    guarded := StoredWord.transfer guarded op true
  return (values[0]!,specialized[0]!,StoredWord.argBound ranges (.reg 0),StoredWord.argBound guarded (.reg 0))

/-- Follow checked success edges through one lap. Abstract words distinguish
    byte positions and cursor origins, so copies, folded zero shifts and
    reordered independent increments have the same meaning. -/
def elements? (program : Checked) (p : CheckedProc) (head : Nat) : Option Elements := do
  let spec ← p.decl.byteMap
  guard (!spec.reverseInput)
  let .step (.cmp .lt (.reg read) (.reg length)) first finish ← p.code[head]? | none
  let .step (.set out (.reg written)) ret _ ← p.code[finish]? | none
  guard ((p.code[ret]? matches some (.ret true)) && out+1 == p.decl.args.length &&
    [read,written,length].Nodup)
  let src := 0
  let dst := if spec.inPlace then 0 else 1
  let occupied := p.occupied[head]?.getD 0
  guard ([src,dst,read,written,length].all occupied.testBit &&
    (spec.capture.isNone || occupied.testBit (dst+1)))
  let mapper ← program.findProc? spec.mapper
  let (result,specialized,maximum,guarded) := mapperSummary mapper spec
  let identity := result == .input 0
  -- A retained scalar can be read from any coalesced home of its original SSA
  -- value. Keep that value across the real call whenever the mapper returns it.
  let mapped := if identity then layoutWord spec.input .input else lanes .result
  let mut s : State := ⟨(Array.range p.decl.slots.length).map (fun i => .cursor i 0),[],[],none,none⟩
  let mut pc := first
  for _ in [:p.code.size] do
    if pc == head then break
    match ← p.code[pc]? with
    | .jump target => pc := target
    | .step op yes no =>
      s ← transfer p spec mapped src dst read written s pc op yes no
      pc := yes
    | _ => none
  guard (pc == head && s.reads.mergeSort == List.range spec.input.bytes &&
    s.stores.mergeSort == List.range spec.output.bytes &&
    s.words[read]! == .cursor read spec.input.bytes && s.words[written]! == .cursor written spec.output.bytes &&
    s.words[length]! == .cursor length 0)
  let invocation ← s.invocation
  let zeroIdentity := !identity && spec.capture == some .word && specialized == .input 0
  return {
    input := spec.input, output := spec.output, source := src, destination := dst, read, written,
    length, finish, invocation, capture := spec.capture.map (fun c => (c,dst+1)), overflow := s.overflow,
    identity, zeroIdentity, selectedByte := result == .selectedByte,
    valueFit := maximum ≤ spec.output.maxValue.toNat,
    captureFit := spec.capture == some .word && guarded ≤ spec.output.maxValue.toNat}

end Vive.Core.Loops.Ordered
