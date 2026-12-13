-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Core.RangeBounds
import Vive.Core.Range.Search
import Vive.Core.Optimize.BytePredicates

namespace Vive.Core.Range

private def access : Instr → Option (Nat × Nat)
  | .step (.load _ owner (.reg i)) .. | .step (.store owner (.reg i) _) ..
  | .step (.byteLoad _ owner (.reg i) .u8) .. | .step (.byteStore owner (.reg i) _ .u8) .. => some (owner,i)
  | _ => none

private def certify (proc : CheckedProc) (rule : Rule) (gate : Bool) (uses : List Nat) :
    Option (Certificate proc gate) := do
  guard !uses.isEmpty
  match closed : rule.solve proc gate with
  | none => none
  | some table =>
    let c : Certificate proc gate := ⟨rule,table,closed⟩
    guard <| uses.any fun pc => c.admits pc rule.storage (.reg rule.index)
    return c

private def usableGate (d : Proc) (r : Rule) :=
  (d.args[r.storage]?).any (fun s => s.live && (s.ty == .owner || s.ty == .span || s.ty.isByteView)) &&
  (d.args[r.limit]?).any (fun s => s.live && s.ty == .word)

private def onBackedge (code : Array Instr) (pc : Nat) :=
  code.any (start := pc) fun
    | .jump dst => dst ≤ pc
    | .step _ yes no => yes ≤ pc || no ≤ pc
    | _ => false

private def accessSites (code : Array Instr) : List ((Nat × Nat) × Nat) := Id.run do
  let mut sites := []
  for h : pc in [:code.size] do
    if let some pair := access code[pc] then sites := (pair,pc) :: sites
  return sites.reverse

/-- A repeated-byte run clips its own extent before checking any bytes.
    An entry bound would emit a second copy of the same scan. -/
private def repeatedReads (proc : CheckedProc) : Array Nat := Id.run do
  let loops := deferredIndex fun _ => Loops.discover proc
  let mut covered := #[]
  for pc in [:proc.code.size] do
    let some src := ByteScan.Source.read? proc pc | continue
    let some scan := BytePredicates.plan? proc src | continue
    if (scan.byteRun? (loops.get.atHeader? pc)).isSome then covered := covered.push src.load
  return covered

private def candidates (accesses tests : List (Nat × Nat)) : List Rule := Id.run do
  let mut found := #[]
  for (s,i) in accesses do
    for (j,n) in tests do
      if i == j && s != i && s != n then
        found := found.push (Rule.mk s i n)
        if found.size == Search.limit then return found.toList
  return found.toList

/-- Match actual memory uses with comparisons of the same cursor. The forward
    solver independently checks both edges at every PC, including backedges.
    An entry guard is useful only when it removes a check the ungated proof kept. -/
def select (proc : CheckedProc) : Plan proc := Id.run do
  unless Search.eligible proc do return {}
  let sites := accessSites proc.code
  if sites.isEmpty then return {}
  let accesses := (sites.map Prod.fst).eraseDups
  let rules := candidates accesses (Search.pairs proc.code indexLimit?)
  if rules.isEmpty then return {}
  let lengths := proc.code.filterMap fun
    | .step (.len limit storage) .. => some (storage,limit)
    | _ => none
  let gates := ((rules.filter (usableGate proc.decl)).map fun r => (r.storage,r.limit)).eraseDups
  let multi := gates.length > 1
  let byteView := fun i => (proc.decl.args[i]?).any (·.ty.isByteView)
  let clipped := deferredIndex fun _ => repeatedReads proc
  let mut p : Plan proc := {}
  for r in rules do
    let uses := sites.filterMap fun (pair,pc) => if pair == (r.storage,r.index) then some pc else none
    -- With neither an entry guard nor a length read for this pair, cap stays false.
    if lengths.contains (r.storage,r.limit) then
      if let some known := certify proc r false uses then p := { p with known := known :: p.known }
    if (multi || byteView r.storage) && usableGate proc.decl r then
      let pending := uses.filter fun pc =>
        !p.admits false pc r.storage (.reg r.index) && onBackedge proc.code pc && !clipped.get.contains pc
      if let some gated := certify proc r true pending then p := { p with guarded := gated :: p.guarded }
  return if p.guards.length > 1 || p.guards.any (fun g => byteView g.1) then p else { p with guarded := [] }

end Vive.Core.Range
