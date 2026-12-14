-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Core.IR.Program
import Vive.Core.SSA.Substitution

namespace Vive.Core.Native.ByteTable

/-- A count must denote the same length across different loop visits. -/
private def fixed (v : SSA.Value) := v matches .literal .. | .input ..

/-- A fixed array has the same extent on every visit, even through a loan. -/
private def extent? (g : SSA.Graph) (slots : Thunk (Array Slot)) (word : SSA.Word) : Option SSA.Value := do
  let v ← word.value?
  if fixed v then return v
  let .result pc _ true := v | none
  let .step (.len _ array) .. := g.sites[pc]!.instruction | none
  let .array n _ := slots.get[array.home]!.ty.referent | none
  return .literal n.toUInt64

private def count? (g : SSA.Graph) (slots : Thunk (Array Slot)) (calls : Thunk SSA.Substitution) (row : SSA.Value) : Option SSA.Value := do
  let .result at_ _ true := row | none
  match g.sites[at_]!.instruction with
  | .step (.openWindow w) .. => extent? g slots w.count
  | .step (.host (.shareBytes _ src)) .. =>
    let .array n _ := slots.get[src.home]!.ty.referent | none
    return .literal n.toUInt64
  | .step (.object (.view _ _ _ n ⟨layout,.toBytes⟩)) .. =>
    let k ← extent? g slots n
    if layout.size == 1 then return k
    let .literal count := k | none
    let bytes := count.toNat * layout.size
    guard (bytes < UInt64.size)
    return .literal bytes.toUInt64
  | .step (.call ..) .. => calls.get[row]?
  | _ => none

/-- Project the incoming descriptors to counts, then collapse equal columns
    with the ordinary SSA join solver. Never identify the row pointers. -/
private def joined (p : CheckedProc) (slots : Array Slot) (count : SSA.Value → Option SSA.Value) : SSA.Substitution := Id.run do
  let params := p.graph.parameters.filter fun x =>
    x.value.home?.any fun i => slots[i]!.ty == .bytes
  let mut lengths : SSA.Substitution := {}
  for x in params do
    for v in x.inputs do
      if let some k := count v then lengths := lengths.insert v k
    -- A total call can join its result with a vacant refusal edge.
    -- Only the live descriptor contributes a width to an observed row.
    if let [v] := x.inputs.erase .vacant then
      if let some k := lengths[v]? then lengths := lengths.insert x.value k
  return lengths.simplify params

/-- Every row in a worker shares the same slot and join indexes. -/
private structure Lengths where
  direct : SSA.Value → Option SSA.Value
  joins : Thunk SSA.Substitution

private def lengths (p : CheckedProc) (calls : Thunk SSA.Substitution) : Lengths :=
  let slots := p.decl.indexedSlots
  let direct := count? p.graph slots calls
  ⟨direct,deferredIndex fun _ => joined p slots.get direct⟩

private def Lengths.at? (width : Lengths) (v : SSA.Value) :=
  if v matches .param .. then (width.joins.get[v]?).filter fixed else width.direct v

private abbrev Widths := Std.HashMap Nat UInt64

/-- A fresh output has a fixed width only when every successful return
    establishes the same literal. External and refusal exits supply no facts. -/
private def returned (p : CheckedProc) : Widths := Id.run do
  let fresh := fun (s : Slot) => !s.live && s.ty == .bytes
  unless p.decl.nativeLeaf.isNone && p.decl.args.any fresh do return {}
  let slots := p.decl.args.toArray
  let width := lengths p (.pure {})
  let mut common : Option Widths := none
  for site in p.graph.sites do
    unless site.instruction matches .ret true do continue
    let mut row : Widths := {}
    for u in site.returns do
      unless fresh slots[u.home]! do continue
      let some (.literal n) := width.at? u.value | continue
      if common.all (fun known => known[u.home]? == some n) then row := row.insert u.home n
    if row.isEmpty then return {}
    common := some row
  return common.getD {}

/-- Inspect each called body once, only for workers that collect returned views. -/
private def returnedCounts (p : CheckedProc) (find? : String → Option CheckedProc) : SSA.Substitution := Id.run do
  let mut memo : Std.HashMap String Widths := {}
  let mut counts : SSA.Substitution := {}
  for site in p.graph.sites do
    let .step (.call name [] args []) .. := site.instruction | continue
    let widths ← match memo[name]? with
      | some found => pure found
      | none =>
        let found := (find? name).elim {} returned
        memo := memo.insert name found
        pure found
    if widths.isEmpty then continue
    -- Each actual needs its own fresh result. A repeated home is ambiguous.
    let mut seen : Std.HashSet Nat := {}
    for (arg,i) in args.zipIdx do
      if let some v@(.result ..) := arg.output? true then
        if seen.contains arg.home then counts := counts.erase v
        else if let some n := widths[i]? then counts := counts.insert v (.literal n)
      seen := seen.insert arg.home
  return counts

private def uniform (width : Nat → Option SSA.Value) : List Nat → Bool
  | [] => false
  | first :: rows =>
    let count := width first
    rows.all fun row => row == first || count.isSome && width row == count

/-- Store one extent beside an array of pointers when every selection will
    reconstruct the same descriptor as an array of pairs. Any use that could
    observe the table's representation, including a call or reborrow, needs
    the ordinary slice layout. -/
def plan (p : CheckedProc) (find? : String → Option CheckedProc) : Std.HashMap Nat Nat := Id.run do
  let mut sizes : Std.HashMap Nat Nat := {}
  for ins in p.code do
    if let .step (.host (.table dst _ rows)) .. := ins then
      sizes := sizes.insert dst (max rows.length (sizes.getD dst 0))
  if sizes.isEmpty then return sizes
  let width := lengths p (Thunk.mk fun _ => returnedCounts p find?)
  for h : pc in [:p.code.size] do
    let .step op .. := p.code[pc] | continue
    if op.implicitFrame then return {}
    match op with
    | .host (.table dst _ rows) =>
      unless uniform (fun row => (p.graph.valueAt? pc row).bind width.at?) rows do sizes := sizes.erase dst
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
