-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.TreeSet.Basic
import Vive.Core.Optimize.Elision.Stream.Certificate
import Vive.Core.Optimize.Elision.Flow

/-! Build a recurrence table for each requested address and arithmetic result. -/
namespace Vive.Core.Optimizer.Elision.Stream
open Loops

private abbrev Incoming := SiteRows (Nat × Arc)

private def incoming (p : CheckedProc) (head : Nat) (members : PCs) (fixed : Guards) (inputs : Frames) : Incoming :=
  let slots := p.decl.slots.length
  members.toList.foldl (init := SiteRows.empty head members.size) fun out pc =>
    (guardedArcs slots p.code[pc]! fixed inputs).foldl (init := out) fun acc (dst,e) =>
      if members.contains dst then acc.insert dst ((pc,e) :: acc.at dst) else acc

/-- Follow a single predecessor directly. At a join the saved paths
    share a tree of the back edges already crossed. -/
private partial def trace (edges : Incoming) (head : Nat) (given : Guards)
    (rows : Table) (pc : Nat) (g : Equation) (active : Std.TreeSet Nat)
    (later : List (Nat × Equation × Std.TreeSet Nat)) : Option Table := do
  let row := rows.at pc
  let seen := row.contains g
  guard (seen || !active.contains pc && (pc != head || g.enters given))
  let rows := if seen then rows else rows.insert pc (g::row)
  match if seen then [] else edges.at pc with
  | [] =>
    match later with
    | [] => return rows
    | (src,d,path)::more => trace edges head given rows src d path more
  | (src,e)::others =>
    let branch := fun src => if src ≥ pc then active.insert pc else active
    let d ← g.before? e (pc == head)
    let pending := if others.isEmpty then some later else others.foldrM (init:=later) fun (next,arc) todo => do
      let need ← g.before? arc (pc == head)
      return (next,need,branch next) :: todo
    match pending with
    | none => none
    | some later => trace edges head given rows src d (branch src) later

def certify (p : CheckedProc) (head : Nat) (members : PCs) (given : Guards) (views : List Nat)
    (demands : List (Nat × Equation)) (inputs : Frames) : Option (Trace p head members given views inputs) := do
  let candidate := fun (narrow : Bool) => do
    let edges := incoming p head members (if narrow then given else []) inputs
    let rows ← demands.foldlM (fun rows (pc,g) => trace edges head given rows pc g {} []) (.empty head members.size)
    if h : Closed p head members given rows views narrow inputs then some (Trace.mk rows narrow h) else none
  (candidate false).orElse fun _ => if given.isEmpty then none else candidate true

def Test.read? (p : CheckedProc) (t : Trip) (flip : Bool) : Option (Test p t) :=
  match here : p.code[t.test]? with
  | some (.step (.cmp cmp a b) yes no) =>
    let taken := yes == t.body
    if sides : (if taken then (yes,no) else (no,yes)) = (t.body,t.exit) ∧
        (if flip then (cmp.edge taken).flip else cmp.edge taken) = t.relation then
      some ⟨cmp,a,b,yes,no,taken,flip,here,sides.1,sides.2⟩ else none
  | _ => none

private def schedule (p : CheckedProc) (head : Nat) (members : PCs) (t : Trip) (given : Guards)
    (spans : List Span) (inputs : Frames) (control : Controls p t head members) (fitted : Arithmetic) (flip : Bool) :
    Option (Schedule p head members t given spans inputs fitted) := do
  let test ← Test.read? p t flip
  let fields ← spans.mapM fun s => (fieldAt p s).map (s.pc,·)
  let indexed := if fitted.isEmpty then #[] else spans.toArray
  let demands ← fitted.foldlM (fun prior (pc,q) => do
    let terms ← q.at? p pc indexed
    return terms.foldl (fun ds g => (pc,g) :: ds) prior) fields
  let cert ← certify p head members given (spans.map (·.view))
    ((t.test,test.counter) :: (t.test,test.limit) :: demands) inputs
  if hit : test.counter ∈ cert.rows.at t.test ∧ test.limit ∈ cert.rows.at t.test ∧
      Indexed p cert.rows spans ∧ RecordedFactors p t.test indexed cert.rows fitted then
    return ⟨test,control,cert,⟨hit.1,hit.2.1⟩,hit.2.2.1,by
      cases fitted with
      | nil => intro item member; contradiction
      | cons _ _ => exact hit.2.2.2⟩
  none

def check (p : CheckedProc) (head : Nat) (members : PCs) (t : Trip) (given : Guards)
    (spans : List Span) (inputs : Frames) (fitted : Arithmetic := []) :
    Option (Schedule p head members t given spans inputs fitted) :=
  if control : Controls p t head members then
    let tryOrder := schedule p head members t given spans inputs control fitted
    (tryOrder false).orElse fun _ => tryOrder true
  else none

def validate (p : CheckedProc) (head : Nat) (members : PCs) (t : Trip) (given : Guards)
    (spans : List Span) (inputs : Frames := .opaque) (fitted : Arithmetic := []) :
    Option (PLift (Certified p head members t given spans inputs fitted)) := do
  if empty : spans.isEmpty ∧ fitted.isEmpty then return ⟨.inl (by simpa using empty)⟩
  if let some c := check p head members t given spans inputs fitted then return ⟨.inr (.inl ⟨c⟩)⟩
  let c ← check p head members t ((t.counter,0) :: given) spans inputs fitted
  let proof ← verifyEntry p head members [zeroAt t.counter]
  return ⟨.inr (.inr ⟨proof.down,⟨c⟩⟩)⟩

end Vive.Core.Optimizer.Elision.Stream
