-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.SSA.Substitution

namespace Vive.Core.Native.ByteTable

/-- A count must denote the same length across different loop visits. -/
private def fixed (v : SSA.Value) := v matches .literal .. | .input ..

private def count? (g : SSA.Graph) (row : SSA.Value) : Option SSA.Value := do
  let .result at_ _ true := row | none
  match g.sites[at_]!.instruction with
  | .step (.openWindow w) .. => w.count.value?.filter fixed
  | .step (.object (.view _ _ _ n ⟨layout,.toBytes⟩)) .. =>
    let k ← n.value?.filter fixed
    if layout.size == 1 then return k
    let .literal count := k | none
    let bytes := count.toNat * layout.size
    guard (bytes < UInt64.size)
    return .literal bytes.toUInt64
  | _ => none

/-- Project the incoming descriptors to counts, then collapse equal columns
    with the ordinary SSA join solver. Never identify the row pointers. -/
private def joined (p : CheckedProc) : SSA.Substitution := Id.run do
  let slots := p.decl.slots.toArray
  let params := p.graph.parameters.filter fun x =>
    x.value.home?.any fun i => slots[i]!.ty == .bytes
  let mut lengths : SSA.Substitution := {}
  for x in params do
    for v in x.inputs do
      if let some k := count? p.graph v then lengths := lengths.insert v k
  return lengths.simplify params

private def extent? (g : SSA.Graph) (joins : Thunk SSA.Substitution)
    (pc row : Nat) : Option SSA.Value := do
  let v ← g.valueAt? pc row
  if v matches .param .. then (joins.get[v]?).filter fixed else count? g v

private def uniform (width : Nat → Option SSA.Value) : List Nat → Bool
  | [] => false
  | first :: rows =>
    let count := width first
    rows.all fun row => row == first || count.isSome && width row == count

/-- Store one extent beside an array of pointers when every selection will
    reconstruct the same descriptor as an array of pairs. Any use that could
    observe the table's representation, including a call or reborrow, needs
    the ordinary slice layout. -/
def plan (p : CheckedProc) : Std.HashMap Nat Nat := Id.run do
  let mut sizes : Std.HashMap Nat Nat := {}
  for ins in p.code do
    if let .step (.host (.table dst _ rows)) .. := ins then
      sizes := sizes.insert dst (max rows.length (sizes.getD dst 0))
  if sizes.isEmpty then return sizes
  let joins := Thunk.mk fun _ => joined p
  for h : pc in [:p.code.size] do
    let .step op .. := p.code[pc] | continue
    if op.implicitFrame then return {}
    match op with
    | .host (.table dst _ rows) =>
      unless uniform (extent? p.graph joins pc) rows do sizes := sizes.erase dst
    | .host (.get dst ..) | .len dst _ => sizes := sizes.erase dst
    | .endLoans .. | .drop .. | .clear .. => pure ()
    | _ => sizes := op.foldOperands sizes (fun c _ i => c.erase i) (fun c _ => c)
  return sizes

def localType (n : Nat) : String :=
  "struct { const uint8_t *rows[" ++ toString n ++ "]; size_t len, width; }"

def init (dst : String) (rows : List String) : String :=
  let pointers := rows.zipIdx.map fun (src,i) => s!"{dst}.rows[{i}] = {src}.data; "
  String.join pointers ++ s!"{dst}.len = {rows.length}; {dst}.width = {rows.head!}.len;"

def element (table index : String) :=
  "VV_LITERAL(vv_bytes){" ++ table ++ ".rows[" ++ index ++ "], " ++ table ++ ".width}"

end Vive.Core.Native.ByteTable
