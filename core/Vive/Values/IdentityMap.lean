import Vive.Values.Reference.Machine

/-! Match the actual forward byte-map body and the actual mapper entry. Capacity
    checks and the ordinary return remain in the generated procedure. -/
namespace Vive.Values.IdentityMap
open Reference Reference.Machine

private inductive Element where
  | zero (sample : Nat)
  | read (byte view index : Nat)
  | shl (byte : Nat) (bits : UInt64)
  | combine (sample byte : Nat)
  | bump (index : Nat)
  | capture (arg context : Nat)
  | call (name : String) (args : List Nat)
  | fits (sample : Nat) (limit : UInt64)
  | shr (byte sample : Nat) (bits : UInt64)
  | mask (byte : Nat)
  | store (view index byte : Nat)
  deriving DecidableEq

private def element : Op → Option Element
  | .set s (.lit 0) => some (.zero s)
  | .byteLoad b s (.reg i) .u8 => some (.read b s i)
  | .bin .shl b (.reg x) (.lit k) => if x == b then some (.shl b k) else none
  | .bin .xor s (.reg x) (.reg b) => if x == s then some (.combine s b) else none
  | .bin .add d (.reg i) (.lit 1) => if d == i then some (.bump d) else none
  | .set a (.reg c) => some (.capture a c)
  | .call f [] args [] => some (.call f args)
  | .cmp .le (.reg s) (.lit k) => some (.fits s k)
  | .bin .shr b (.reg s) (.lit k) => some (.shr b s k)
  | .bin .band b (.reg x) (.lit 255) => if x == b then some (.mask b) else none
  | .byteStore d (.reg i) (.reg b) .u8 => some (.store d i b)
  | _ => none

private def formAt (p : CheckedProc) (pc : Nat) : Option Element := do
  let .step op _ _ ← p.code[pc]? | none
  element op

private def follows (p : CheckedProc) (pc : Nat) (wanted : Element) : Bool := Id.run do
  let some (.step op yes _) := p.code[pc]? | return false
  return yes == pc+1 && element op == some wanted

structure Body where
  finish : Nat
  source : Nat
  dest : Nat
  read : Nat
  written : Nat
  length : Nat
  deriving DecidableEq

inductive Action where
  | copyByte
  | swapPair
  deriving DecidableEq

private def actionFor (spec : MapSpec) : Option Action :=
  match spec.input, spec.output with
  | .u8, .u8 => some .copyByte
  | .u16le, .u16be | .u16be, .u16le =>
    if spec.inPlace || spec.capture.isSome then none else some .swapPair
  | _, _ => none

def matchBody (p : CheckedProc) (spec : MapSpec) (head : Nat) : Option Body := do
  guard (spec.capture != some .bytes)
  let .step (.cmp .lt (.reg read) (.reg length)) body finish ← p.code[head]? | none
  let .step (.set out (.reg written)) ret _ ← p.code[finish]? | none
  let .ret true ← p.code[ret]? | none
  let .zero sample ← formAt p body | none
  let .read byte src index ← formAt p (body+1) | none
  guard (src == 0 && index == read)
  let before := Element.zero sample :: (List.range spec.input.bytes).flatMap fun j =>
    [.read byte src read, .shl byte (spec.input.shiftAt j).toUInt64, .combine sample byte, .bump read]
  let dst := if spec.inPlace then 0 else 1
  let context := dst+1
  let mut locals := [read,written,length,sample,byte]
  let invoke ← if spec.capture == some .word then do
    let .capture arg ctx ← formAt p (body+before.length) | none
    guard (ctx == context)
    locals := arg :: locals
    pure [.capture arg context,.call spec.mapper [sample,arg]]
  else pure [.call spec.mapper [sample]]
  let after := Element.fits sample spec.output.maxValue :: (List.range spec.output.bytes).flatMap fun j =>
    [.shr byte sample (spec.output.shiftAt j).toUInt64, .mask byte, .store dst written byte, .bump written]
  let ops := before ++ invoke ++ after
  guard (out+1 == p.decl.args.length && locals.Nodup &&
    locals.all fun j => p.decl.args.length ≤ j && (p.decl.slots[j]?).any (·.ty == .word))
  guard (ops.zipIdx.all fun (op,j) => follows p (body+j) op)
  let .jump back ← p.code[body+ops.length]? | none
  guard (back == head)
  return ⟨finish,src,dst,read,written,length⟩

structure Plan (prog : Checked) (p : CheckedProc) where
  spec : MapSpec
  canonical : p.decl.byteMap = some spec
  action : Action
  selected : actionFor spec = some action
  forward : spec.reverseInput = false
  mapper : CheckedProc
  resolved : prog.procs.find? (·.decl.name == spec.mapper) = some mapper
  unchanged : mapper.code[0]? = some (.ret true)
  head : Nat
  body : Body
  matched : matchBody p spec head = some body

def analyze (prog : Checked) (p : CheckedProc) : Option (Plan prog p) := do
  match canonical : p.decl.byteMap with
  | none => none
  | some spec =>
    match selected : actionFor spec, direction : spec.reverseInput with
    | some action, false =>
      match resolved : prog.procs.find? (·.decl.name == spec.mapper) with
      | none => none
      | some mapper =>
        guard mapper.decl.foreignSymbol.isNone
        match unchanged : (mapper.code[0]? : Option Instr) with
        | some (.ret true) =>
          (List.range p.code.size).findSome? fun head =>
            match matched : matchBody p spec head with
            | some body => some ⟨spec,canonical,action,selected,direction,mapper,resolved,unchanged,head,body,matched⟩
            | none => none
        | _ => none
    | _, _ => none

/-- The only admitted mapper immediately restores all arguments and memory. -/
theorem Plan.mapper_return (q : Plan prog p) (k : Continuation) :
    advance prog policy ⟨q.mapper,0,slots⟩ (k :: stack) m =
      .ok (.next {k.caller with pc := k.yes, slots := restoreArgs k.caller.slots k.args (restoreParents k.parents slots)} stack m) := by
  simp [advance,q.unchanged,pure,Except.pure,bind,Except.bind]

/-- The generated byte extraction, identity result and masked store preserve the byte. -/
theorem identity_byte (b : UInt8) :
    ((UInt64.xor 0 (b.toUInt64 <<< 0) >>> 0) &&& 255).toUInt8 = b := by
  apply UInt8.toBitVec_inj.mp
  simp [UInt64.xor]
  exact BitVec.and_allOnes

end Vive.Values.IdentityMap
