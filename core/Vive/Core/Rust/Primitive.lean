-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.HostView.Rust
import Vive.Core.IR.Operation
import Vive.Core.Rust.Values
import Vive.Core.Optimize.BitDemand

/-! Checked word and read-only byte operations supported by the safe Rust target. -/
namespace Vive.Core.Rust

def arg : Arg → String
  | .lit n => s!"{n}u64"
  | .reg i => s!"v{i}"

/-- A checked half-open slice. Empty windows retain the parent's start. -/
def byteWindow (parent : String) (start count : Arg) : String :=
  s!"usize::try_from({arg start}).ok().zip(usize::try_from({arg count}).ok())" ++
    ".and_then(|(off, n)| { let slice = " ++ parent ++ ".get(off..)?.get(..n)?; " ++
    "Some(if slice.is_empty() { &" ++ parent ++ "[..0] } else { slice }) })"

def comparison (f : Cmp) (a b : String) : String :=
  let sign := match f with | .eq => "==" | .lt => "<" | .le => "<="
  s!"{a} {sign} {b}"

def pred (f : Cmp) (a b : Arg) : String := comparison f (arg a) (arg b)

def binaryExpr (f : Bin) (x y : String) : String :=
  match f with
  | .add => s!"{x}.wrapping_add({y})" | .sub => s!"{x}.wrapping_sub({y})"
  | .mul => s!"{x}.wrapping_mul({y})" | .xor => s!"{x} ^ {y}"
  | .mulHi => s!"((u128::from({x}) * u128::from({y})) >> 64) as u64"
  | .band => s!"{x} & {y}" | .bor => s!"{x} | {y}"
  | .shl => s!"{x}.wrapping_shl({y} as u32)" | .shr => s!"{x}.wrapping_shr({y} as u32)"
  | .order => s!"u64::from({x} >= {y}) + u64::from({x} > {y})"
  | .ashr width => s!"({x} as i{width.bits}).wrapping_shr({y} as u32) as u64"

def binary (f : Bin) (a b : Arg) : String := binaryExpr f (arg a) (arg b)

def decoded (layout : ByteLayout) : String :=
  match layout with
  | .u8 => "u64::from(b[0])"
  | .u24le => "u64::from(u32::from_le_bytes([b[0], b[1], b[2], 0]))"
  | .u24be => "u64::from(u32::from_be_bytes([0, b[0], b[1], b[2]]))"
  | .u48le => "u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], 0, 0])"
  | .u48be => "u64::from_be_bytes([0, 0, b[0], b[1], b[2], b[3], b[4], b[5]])"
  | .u16le | .u16be | .u32le | .u32be | .u64le | .u64be =>
    let order := if layout.bigEndian then "be" else "le"
    s!"u64::from(u{layout.bytes*8}::from_{order}_bytes(*b))"

def staticTable (name : String) (table : WordTable) : String :=
  let rows := String.intercalate ", " (table.words.toList.map toString)
  s!"static {name}: [u{table.width.bits}; {table.words.size}] = [{rows}];"

def lookup (table : WordTable) (index : String) (hit miss : String) (shared : Option String := none) : String :=
  let name := shared.getD "TABLE"
  "{\n" ++ (if shared.isSome then "" else staticTable name table ++ "\n") ++
    s!"if let Some(&value) = {name}.get({index} as usize)" ++ " { " ++ hit ++ " } " ++ miss ++ "\n}"

structure Continuations where
  yes : String
  no : String
  shared : Option String := none
  bounded : Bool := false
  read : ByteLayout → BitDemand.Footprint := .full
  decision : Option Bool := none

private def Continuations.next (k : Continuations) (stmt : String) := stmt ++ " " ++ k.yes
private def Continuations.branch (k : Continuations) (cond : String) :=
  "if " ++ cond ++ " { " ++ k.yes ++ " } " ++ k.no

private def unsupported := "borrowed Rust export needs read-only byte and word operations"

/-- The host profile admits exactly the primitives with a safe Rust lowering. -/
def primitive (schema : List Record) (decl : Proc) (values : Values) : Op → Result (Continuations → String)
  | .host op => pure fun k => HostView.Rust.operation schema decl arg op k.next k.branch k.yes k.no k.bounded
  | .boolEq a b => pure fun k => k.branch s!"v{a} == v{b}"
  | .scalar d (.copy src) => pure fun k => k.next s!"v{d} = v{src};"
  | .scalar dst (.project root path) =>
    if path.indirect then throw unsupported else
      let source := path.fieldsRev.foldr (fun i base => s!"{base}.f{i}") s!"v{root}"
      pure fun k => k.next s!"v{dst} = {source};"
  | .pack dst fields =>
    let fs := fields.zipIdx.map fun (i,j) => s!"f{j}: v{i}"
    pure fun k => k.next (s!"v{dst} = {values.name decl.slots[dst]!.ty}" ++ " { " ++ String.intercalate ", " fs ++ " };")
  | .unpack src fields => pure fun k =>
    k.next (String.intercalate " " (fields.zipIdx.map fun (i,j) => s!"v{i} = v{src}.f{j};"))
  | .inject dst tag fields => pure fun k =>
    k.next (s!"v{dst} = {values.name decl.slots[dst]!.ty}::C{tag}(" ++ String.intercalate ", " (fields.map fun i => s!"v{i}") ++ ");")
  | .caseOf src tag fields _ => pure fun k =>
    let names := fields.zipIdx.map fun (_,j) => s!"p{j}"
    let assign := String.intercalate " " ((fields.zip names).map fun (i,n) => s!"v{i} = {n};")
    "if let " ++ values.name decl.slots[src]!.ty.referent ++ s!"::C{tag}(" ++ String.intercalate ", " names ++
      s!") = v{src} " ++ "{ " ++ k.next assign ++ " } " ++ k.no
  | .scalar d (.boolSet value) => pure fun k => k.next s!"v{d} = {value};"
  | .scalar d (.boolXor a b) => pure fun k => k.next s!"v{d} = v{a} ^ v{b};"
  | .scalar d (.wordOfBool src) => pure fun k => k.next s!"v{d} = u64::from(v{src});"
  | .clear _ | .endLoans _ => pure (·.yes)
  | .openWindow dst src start count => pure fun k =>
    "if let Some(child) = " ++ byteWindow s!"v{src}" start count ++ " { " ++ k.next s!"v{dst} = child;" ++ " } " ++ k.no
  | .set dst a => pure fun k => k.next s!"v{dst} = {arg a};"
  | .bin f dst a b => pure fun k => k.next s!"v{dst} = {binary f a b};"
  | .cmp f a b => pure fun k => k.decision.elim (k.branch (pred f a b)) (fun take => if take then k.yes else k.no)
  | .select f dst a b x y => pure fun k =>
    k.next (s!"v{dst} = if {pred f a b}" ++ " { " ++ arg x ++ " } else { " ++ arg y ++ " };")
  | .lookup i table => pure fun k =>
    lookup table s!"v{i}" (k.next s!"v{i} = u64::from(value);") k.no k.shared
  | .countZeros side dst a => pure fun k =>
    let count := match side with | .high => "leading_zeros" | .low => "trailing_zeros"
    k.next s!"v{dst} = u64::from({arg a}.{count}());"
  | .move src dst => if decl.slots[src]!.ty == .owner then throw unsupported else
    pure fun k => k.next s!"v{dst} = v{src};"
  | .drop slot => if decl.slots[slot]!.ty == .owner then throw unsupported else pure (·.yes)
  | .len dst view => pure fun k => k.next s!"v{dst} = {HostView.Rust.read decl view}.len() as u64;"
  | .load dst view index => pure fun k =>
    if k.bounded then k.next s!"v{dst} = v{view}[{arg index} as usize];" else
      let load := s!"v{view}.get({arg index} as usize)"
      "if let Some(&value) = " ++ load ++ " { " ++ k.next s!"v{dst} = value;" ++ " } " ++ k.no
  | .byteLoad dst view index layout | .octetLoad dst view index layout => pure fun k =>
    let f := k.read layout
    let layout := f.logical
    let value := if f.layout == layout then decoded layout else
      let bytes := s!"let b = b[{f.offset}..].first_chunk::<{f.layout.bytes}>().unwrap();"
      "{ " ++ bytes ++ s!" ({decoded f.layout}) << {f.shift} " ++ "}"
    if k.bounded then
      if layout == .u8 then k.next s!"v{dst} = u64::from(v{view}[{arg index} as usize]);"
      else k.next s!"let b = v{view}[{arg index} as usize..].first_chunk::<{layout.bytes}>().unwrap(); v{dst} = {value};"
    else
      let load := s!"v{view}.get({arg index} as usize..).and_then(|s| s.first_chunk::<{layout.bytes}>())"
      "if let Some(b) = " ++ load ++ " { " ++ k.next s!"v{dst} = {value};" ++ " } " ++ k.no
  | .octetFind dst view needle reverse => pure fun k =>
    let position := if reverse then "rposition" else "position"
    let search := s!"v{view}.iter().{position}(|&b| b == v{needle})"
    "if let Some(i) = " ++ search ++ " { " ++ k.next s!"v{dst} = i as u64;" ++ " } " ++ k.no
  | op@(.divmod q rem a b) => pure fun k =>
    let x := arg a
    let y := arg b
    let refuse := if op.canTakeFailure then "if " ++ y ++ " == 0 { " ++ k.no ++ " } " else ""
    refuse ++ s!"let (q, r) = ({x} / {y}, {x} % {y}); " ++ k.next s!"v{q} = q; v{rem} = r;"
  | _ => throw unsupported

end Vive.Core.Rust
