import Vive.Values.Optimize.LinearByteFold.Product
import Vive.Values.SlotUse

namespace Vive.Values.LinearByteFold

inductive Source where
  | call (name : String)
  | literal (table : WordTable)

structure Loop where
  head : Nat
  view : Nat
  index : Nat
  state : Nat
  bound : Arg
  source : Source
  finish : Option Nat

private def lookup? : Op → Option (Nat × Source)
  | .call name [] [arg] [] => some (arg, .call name)
  | .lookup arg table => some (arg, .literal table)
  | _ => none

private def pair (x y a b : Nat) : Bool :=
  (x == a && y == b) || (x == b && y == a)

private structure LoopGuard where
  index : Nat
  bound : Arg
  again : Nat
  finish : Nat

private def guard? : Option Instr → Option LoopGuard
  | some (.step (.cmp .eq (.reg i) limit) finish again) => some ⟨i,limit,again,finish⟩
  | some (.step (.cmp .lt (.reg i) limit) again finish) => some ⟨i,limit,again,finish⟩
  | _ => none

/-- Follow only the successful successors. The block guard proves the read
    in bounds, and a materialized table accepts every masked lookup index. -/
def find? (p : CheckedProc) (head : Nat) : Option Loop := do
  let entry := guard? p.code[head]?
  let first := (entry.map (·.again)).getD head
  let .step (.byteLoad octet view (.reg read) .u8) mix _ ← p.code[first]? | none
  let .step (.bin .xor key (.reg left) (.reg right)) mask _ ← p.code[mix]? | none
  let .step (.bin .band masked (.reg original) (.lit byteMask)) lookup _ ← p.code[mask]? | none
  let .step op shift _ ← p.code[lookup]? | none
  let (actual, source) ← lookup? op
  let .step (.bin .shr state (.reg previous) (.lit bits)) combine _ ← p.code[shift]? | none
  let .step (.bin .xor dst (.reg a) (.reg b)) bump _ ← p.code[combine]? | none
  let .step (.bin .add pos (.reg posIn) (.lit stride)) back _ ← p.code[bump]? | none
  let test ← match entry with
    | some test => do
      let .jump target ← p.code[back]? | none
      guard (target == head)
      pure test
    | none => do
      let test ← guard? p.code[back]?
      guard (test.again == head)
      pure test
  let index := test.index
  let bound := test.bound
  let changed := [index,state,octet,key]
  guard (index == read && index == pos && pos == posIn && stride == 1 &&
    pair left right state octet && masked == key && original == key && actual == key &&
    byteMask == 255 && bits == 8 && previous == state && dst == state && pair a b state key &&
    (view :: changed).Nodup && changed.all (fun i => bound != .reg i) &&
    p.decl.args.length ≤ octet && p.decl.args.length ≤ key &&
    (p.decl.slots[view]?).any (fun v => v.ty == .bytes || v.ty == .mutbytes))
  -- Scratch occurs only in this sequence. Require the exit suffix to be closed
  -- so an alternate backedge cannot enter halfway through the recurrence.
  let scratch := [first,mix,mask,lookup,combine]
  let isolated := p.code.toList.zipIdx.all fun (ins,pc) =>
    let silent := match ins with
      | .step op .. => SlotUse.disjoint octet op && SlotUse.disjoint key op
      | _ => true
    if pc < test.finish then scratch.contains pc || silent
    else silent && (ins.mapEdges () fun _ _ => ()).all (fun edge => test.finish ≤ edge.1)
  return ⟨head, view, index, state, bound, source, if isolated then some test.finish else none⟩

abbrev ReadTable := String → TableSpec → Result (Array UInt64)

/-- The initializer and all folds in this specialization use the same result.
    The prepared batch remains responsible for sharing across specializations. -/
def reader (p : Checked) (materialize : ReadTable) : ReadTable :=
  let entries := p.procs.foldl (init := ({} : Std.HashMap String (Thunk (Result (Array UInt64))))) fun m proc =>
    match proc.decl.tabulate with
    | some spec => if spec.count == 256 then
        m.insert proc.decl.name (Thunk.mk fun _ => materialize proc.decl.name spec)
      else m
    | none => m
  fun name spec => match entries[name]? with
    | some thunk => thunk.get
    | none => materialize name spec

def width := 16

inductive Kernel where
  | products (parameters : Product.Parameters)
  | slices (words : Array UInt64)

def Kernel.usesProducts : Kernel → Bool
  | .products _ => true
  | .slices _ => false

def Kernel.ofWords? (words : Array UInt64) : Option Kernel := do
  guard (words.size == 256 && words.all (· ≤ 0xffffffff))
  let table : Table := fun byte => words[byte.toNat]!.toUInt32.toBitVec
  let ⟨linear⟩ ← certify? table
  if let some cert := Product.select? table linear then return .products cert.val
  -- Row j contains the contribution of a byte with j bytes to its right.
  let mut row := words.map fun word => word.toUInt32.toBitVec
  let mut result := Array.emptyWithCapacity (width * 256)
  for _ in [:width] do
    result := result ++ row.map (fun word => word.toNat.toUInt64)
    row := row.map fun word => step table word 0
  return .slices result

structure Analysis where
  private mk ::
  words : Array UInt64
  kernel : Option Kernel
  valid : kernel = Kernel.ofWords? words

def Analysis.ofWords (words : Array UInt64) : Analysis := ⟨words,Kernel.ofWords? words,rfl⟩

def Analysis.forWords (a : Analysis) (words : Array UInt64) : Option Kernel :=
  if words == a.words then a.kernel else Kernel.ofWords? words

theorem Analysis.forWords_eq (a : Analysis) (words : Array UInt64) :
    a.forWords words = Kernel.ofWords? words := by
  unfold forWords
  split
  · rename_i h
    rw [beq_iff_eq.mp h]
    exact a.valid
  · rfl

abbrev PreparedKernels := TableSpec → Option Analysis

private def Source.kernel? (p : Checked) (read : ReadTable) (prepared : PreparedKernels) : Source → Option Kernel
  | .literal table => Kernel.ofWords? table.words
  | .call name => do
    let proc ← p.findProc? name
    match proc.decl.tabulate with
    | some spec =>
      guard (spec.count == 256)
      let words ← (read name spec).toOption
      match prepared spec with
      | some known => known.forWords words
      | none => Kernel.ofWords? words
    | none =>
      guard (proc.decl.foreignSymbol.isNone && proc.decl.args.length == 1)
      let .step (.lookup 0 table) yes _ ← proc.code[0]? | none
      let .ret true ← proc.code[yes]? | none
      Kernel.ofWords? table.words

structure Plan extends Loop where
  kernel : Kernel

def plans (p : Checked) (read : ReadTable) (prepared : PreparedKernels)
    (proc : CheckedProc) (code : List (Instr × Nat)) : List Plan :=
  code.filterMap fun (ins, pc) => do
    match ins with
    | .step (.cmp .eq ..) .. | .step (.cmp .lt ..) .. | .step (.byteLoad _ _ _ .u8) .. => pure ()
    | _ => none
    let loop ← find? proc pc
    return ⟨loop, ← loop.source.kernel? p read prepared⟩

end Vive.Values.LinearByteFold
