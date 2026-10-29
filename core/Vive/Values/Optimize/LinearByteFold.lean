import Vive.Values.Tabulate
import Vive.Values.Optimize.LinearByteFold.Product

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

private def lookup? : Op → Option (Nat × Source)
  | .call name [] [arg] [] => some (arg, .call name)
  | .lookup arg table => some (arg, .literal table)
  | _ => none

private def pair (x y a b : Nat) : Bool :=
  (x == a && y == b) || (x == b && y == a)

private def guard? : Option Instr → Option (Nat × Arg × Nat)
  | some (.step (.cmp .eq (.reg i) limit) _ again) => some (i,limit,again)
  | some (.step (.cmp .lt (.reg i) limit) again _) => some (i,limit,again)
  | _ => none

/-- Follow only the successful successors. The block guard proves the read
    in bounds, and a materialized table accepts every masked lookup index. -/
def find? (p : CheckedProc) (head : Nat) : Option Loop := do
  let entry := guard? p.code[head]?
  let first := (entry.map (·.2.2)).getD head
  let .step (.byteLoad octet view (.reg read) .u8) mix _ ← p.code[first]? | none
  let .step (.bin .xor key (.reg left) (.reg right)) mask _ ← p.code[mix]? | none
  let .step (.bin .band masked (.reg original) (.lit byteMask)) lookup _ ← p.code[mask]? | none
  let .step op shift _ ← p.code[lookup]? | none
  let (actual, source) ← lookup? op
  let .step (.bin .shr state (.reg previous) (.lit bits)) combine _ ← p.code[shift]? | none
  let .step (.bin .xor dst (.reg a) (.reg b)) bump _ ← p.code[combine]? | none
  let .step (.bin .add pos (.reg posIn) (.lit stride)) back _ ← p.code[bump]? | none
  let (index, bound) ← match entry with
    | some (i,limit,_) => do
      let .jump target ← p.code[back]? | none
      guard (target == head)
      pure (i,limit)
    | none => do
      let (i,limit,again) ← guard? p.code[back]?
      guard (again == head)
      pure (i,limit)
  let changed := [index,state,octet,key]
  guard (index == read && index == pos && pos == posIn && stride == 1 &&
    pair left right state octet && masked == key && original == key && actual == key &&
    byteMask == 255 && bits == 8 && previous == state && dst == state && pair a b state key &&
    (view :: changed).Nodup && changed.all (fun i => bound != .reg i) &&
    p.decl.args.length ≤ octet && p.decl.args.length ≤ key &&
    (p.decl.slots[view]?).any (fun v => v.ty == .bytes || v.ty == .mutbytes))
  return ⟨head, view, index, state, bound, source⟩

abbrev ReadTable := String → TableSpec → Result (Array UInt64)

/-- The initializer and all folds in this specialization use the same result.
    The prepared batch remains responsible for sharing across specializations. -/
def reader (p : Checked) (prepared : PreparedTables) : ReadTable :=
  let entries := p.procs.foldl (init := ({} : Std.HashMap String (Thunk (Result (Array UInt64))))) fun m proc =>
    match proc.decl.tabulate with
    | some spec => if spec.count == 256 then
        m.insert proc.decl.name (Thunk.mk fun _ => prepared.words p proc.decl.name spec)
      else m
    | none => m
  fun name spec => match entries[name]? with
    | some thunk => thunk.get
    | none => prepared.words p name spec

private def Source.words? (p : Checked) (read : ReadTable) : Source → Option (Array UInt64)
  | .literal table => some table.words
  | .call name => do
    let proc ← p.procs.find? (·.decl.name == name)
    match proc.decl.tabulate with
    | some spec =>
      guard (spec.count == 256)
      (read name spec).toOption
    | none =>
      guard (proc.decl.foreignSymbol.isNone && proc.decl.args.length == 1)
      let .step (.lookup 0 table) yes _ ← proc.code[0]? | none
      let .ret true ← proc.code[yes]? | none
      return table.words

def width := 16

inductive Kernel where
  | products (parameters : Product.Parameters)
  | slices (words : Array UInt64)

def Kernel.usesProducts : Kernel → Bool
  | .products _ => true
  | .slices _ => false

private def kernel? (words : Array UInt64) : Option Kernel := do
  guard (words.size == 256 && words.all (· ≤ 0xffffffff))
  let table : Table := fun byte => BitVec.ofNat 32 words[byte.toNat]!.toNat
  let ⟨linear⟩ ← certify? table
  if let some cert := Product.select? table linear then return .products cert.val
  -- Row j contains the contribution of a byte with j bytes to its right.
  let mut row := words.map fun word => BitVec.ofNat 32 word.toNat
  let mut result := Array.emptyWithCapacity (width * 256)
  for _ in [:width] do
    result := result ++ row.map (fun word => word.toNat.toUInt64)
    row := row.map fun word => step table word 0
  return .slices result

structure Plan extends Loop where
  kernel : Kernel

def plans (p : Checked) (read : ReadTable) (proc : CheckedProc) (code : List (Instr × Nat)) : List Plan :=
  code.filterMap fun (ins, pc) => do
    match ins with
    | .step (.cmp .eq ..) .. | .step (.cmp .lt ..) .. | .step (.byteLoad _ _ _ .u8) .. => pure ()
    | _ => none
    let loop ← find? proc pc
    let words ← loop.source.words? p read
    return ⟨loop, ← kernel? words⟩

end Vive.Values.LinearByteFold
