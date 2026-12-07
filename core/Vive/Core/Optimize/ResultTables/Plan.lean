-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Optimize.ResultTables.Widths

/-! A run of equality tests on one word can select a row of constants.
    Candidate arms perform the same ordered writes and reach a shared
    continuation or return the same status. -/
namespace Vive.Core.ResultTables

inductive Exit where
  | next (pc : Nat)
  | ret (ok : Bool)
  deriving BEq

def exit (q : CheckedProc) (pc : Nat) :=
  if let some (.ret ok) := q.code[pc]? then Exit.ret ok else .next pc

abbrev Writes := List (Nat × UInt64)

inductive Comparison (q : CheckedProc) (pc index : Nat) (k : UInt64) (yes no : Nat) : Prop where
  | left (h : q.code[pc]? = some (.step (.cmp .eq (.reg index) (.lit k)) yes no))
  | right (h : q.code[pc]? = some (.step (.cmp .eq (.lit k) (.reg index)) yes no))

structure Test (q : CheckedProc) (pc : Nat) where
  slot : Nat
  key : UInt64
  yes : Nat
  no : Nat
  site : Comparison q pc slot key yes no

def test? (q : CheckedProc) (pc : Nat) : Option (Test q pc) :=
  match atPC : q.code[pc]? with
  | some (.step (.cmp .eq (.reg x) (.lit k)) y n) => some ⟨x,k,y,n,.left atPC⟩
  | some (.step (.cmp .eq (.lit k) (.reg x)) y n) => some ⟨x,k,y,n,.right atPC⟩
  | _ => none

structure Entry where
  slot : Nat
  key : UInt64
  writes : Writes
  hit : Nat
  miss : Nat
  deriving Inhabited

/-- Count ordinary incoming edges. A second edge or the worker entry
    ends a private path. Its first shared instruction is a continuation. -/
private def incoming (q : CheckedProc) :=
  let counts := (Array.replicate q.code.size 0).setIfInBounds 0 1
  q.code.foldl (fun ns i => i.successors.foldl (fun ns pc => ns.modify pc (· + 1)) ns) counts

private inductive Access where
  | single
  | terminal (finish : Nat) (write : Writes)
  | shared
  deriving Inhabited

/-- Several keys may choose exactly the same terminal assignment.
    Intern that complete result once. A longer shared body stays at
    its original label. -/
private def access (q : CheckedProc) : Array Access :=
  (incoming q).mapIdx fun pc count =>
    if count == 1 then .single else
    match q.code[pc]! with
    | .step (.set dst (.lit value)) next _ =>
      if q.code[next]? matches some (.ret _) then .terminal next [(dst,value)] else .shared
    | _ => .shared

private def follow (q : CheckedProc) (kind : Array Access) (writes : Bool) (pc : Nat) (acc : Writes) :
    Nat → Nat × Writes
  | 0 => (pc,acc.reverse)
  | n+1 =>
    match kind[pc]! with
    | .terminal next last => if writes && acc.isEmpty then (next,last) else (pc,acc.reverse)
    | .shared => (pc,acc.reverse)
    | .single =>
      match q.code[pc]? with
      | some (.jump next) => follow q kind writes next acc n
      | some (.step (.set dst (.lit v)) next _) =>
        if writes then follow q kind writes next ((dst,v)::acc) n else (pc,acc.reverse)
      | _ => (pc,acc.reverse)

private def entry? (q : CheckedProc) (kind : Array Access) (pc : Nat) : Option Entry := do
  let t ← test? q pc
  let (hit,writes) := follow q kind true t.yes [] q.code.size
  guard (!writes.isEmpty)
  let (miss,_) := follow q kind false t.no [] q.code.size
  return ⟨t.slot,t.key,writes,hit,miss⟩

private def agrees (q : CheckedProc) (r s : Entry) :=
  r.slot == s.slot && exit q r.hit == exit q s.hit && r.writes.map Prod.fst == s.writes.map Prod.fst

private def collect (entries : Array (Option Entry)) (inside : Array Bool) (pc : Nat) (acc : List Entry) :
    Nat → List Entry
  | 0 => acc.reverse
  | n+1 =>
    match entries[pc]! with
    | none => acc.reverse
    | some row =>
      let more := row :: acc
      if inside[row.miss]! then collect entries inside row.miss more n else more.reverse

structure Run where
  pc : Nat
  entries : Array Entry
  otherwise? : Option Writes

private def literalDefault? (q : CheckedProc) (kind : Array Access) (entries : Array Entry) : Option Writes := do
  let first := entries[0]!
  guard (exit q first.hit == .ret true)
  let (hit,writes) := follow q kind true entries.back!.miss [] q.code.size
  guard (agrees q first {first with hit,writes})
  return writes

/-- A compatible next comparison has exactly one incoming edge. Mark
    its PC as internal, then collect once per head in successor order.
    This partitions the tests regardless of their physical order.
    A cycle with no external entry has no head. -/
def runs (q : CheckedProc) : Array Run := Id.run do
  if q.code.size < minimumArms then return #[]
  let mut sites := #[]
  for pc in [:q.code.size] do
    if (test? q pc).isSome then sites := sites.push pc
  if sites.size < minimumArms then return #[]
  let kind := access q
  let mut entries := Array.replicate q.code.size none
  for pc in sites do entries := entries.set! pc (entry? q kind pc)
  let mut inside := Array.replicate q.code.size false
  for pc in sites do
    let some row := entries[pc]! | continue
    if (kind[row.miss]! matches .single) && entries[row.miss]!.any (agrees q row) then
      inside := inside.set! row.miss true
  let mut out := #[]
  for pc in sites do
    if inside[pc]! then continue
    let items := collect entries inside pc [] q.code.size
    if items.length ≥ minimumArms then
      let arms := items.toArray
      out := out.push ⟨pc,arms,literalDefault? q kind arms⟩
  return out

structure Field where
  slot : Nat
  shift : Nat
  mask : UInt64

def values (row : Writes) := row.map (·.2.toNat)

def columns (first : Entry) (widths : List Nat) : List Field := Id.run do
  let mut shift := 0
  let mut out := []
  for ((slot,_),bits) in first.writes.zip widths do
    let mask := UInt64.ofNat (2^bits-1)
    out := Field.mk slot shift mask :: out
    shift := shift + bits
  if let last::rest := out then
    out := {last with mask := UInt64.ofNat (2^64-1)}::rest
  return out.reverse

inductive Window where
  | dense | sparse (bias : Bool) | total

structure Plan where
  slot : Nat
  base : UInt64
  fields : List Field
  hit : Nat
  miss : Nat
  window : Window
  data : WordTable

def Plan.holes (p : Plan) := p.window matches .sparse _
def Plan.bias (p : Plan) := p.window matches .sparse true
def Plan.total (p : Plan) := p.window matches .total
def Plan.last (p : Plan) := p.data.words.size - 1

def packed (fields : List Field) (row : Writes) : UInt64 :=
  (fields.zip row).foldl (fun value (c,_,n) => value ||| (n <<< UInt64.ofNat c.shift)) 0

/-- Prefer a lookup to a long chain. Bound the table to four cells per
    arm, packing its output words into the narrowest unsigned C type.
    Fill gaps with the wildcard if the row can represent it. In a
    partial lookup, zero marks a gap. Bias a payload if needed. -/
def propose? (run : Run) : Option Plan := do
  let entries := run.entries
  let first ← entries[0]?
  let seed := first.key.toNat
  let low := entries.foldl (fun b r => min b r.key.toNat) seed
  let high := entries.foldl (fun b r => max b r.key.toNat) seed
  let size := high+1-low
  let shape ← shape? entries.size size (entries.map (values ∘ Entry.writes)) (run.otherwise?.map values)
  let fields := columns first shape.widths
  let mut rows := Array.replicate size none
  for entry in entries do
    let i := entry.key.toNat-low
    guard (rows[i]!.isNone)
    rows := rows.set! i (some (packed fields entry.writes))
  let final := if shape.total then run.otherwise?.map (packed fields) else none
  let holes := size != entries.size && final.isNone
  let bias := holes && rows.any (· == some 0)
  guard (!(bias && rows.any (· == some (UInt64.ofNat (2^64-1)))))
  let values := rows.map fun r => r.elim (final.getD 0) (fun v => if bias then v+1 else v)
  let values := final.elim values values.push
  let window := if final.isSome then Window.total else if holes then .sparse bias else .dense
  let dtype := if bias then width (values.foldl (fun best v => if best < v then v else best) 0) else shape.storage
  return ⟨first.slot,UInt64.ofNat low,fields,first.hit,entries.back!.miss,window,⟨dtype,values⟩⟩

end Vive.Core.ResultTables
