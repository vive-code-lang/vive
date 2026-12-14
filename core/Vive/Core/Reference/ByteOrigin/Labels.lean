-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Matching
import Vive.Core.Reference.ByteOrigin.Descent
import Vive.Core.Reference.Interleaving.Instructions
import Vive.Core.Check.CallAccess
import Vive.Core.Check.SlotNames
import Vive.Core.Parallel.Site

namespace Vive.Core.Reference.ByteOrigin
open FrameOccupancy.Composition (layout)
open Interleaving
variable {p : Checked} {q : CheckedProc} {i : Nat}

/-- Descriptors may originate in an argument, an embedded byte
    literal, immutable octets or an outstanding local loan. Unresolved slots are
    permitted only while their contents are unobserved. -/
inductive Label where
  | arg (index : Nat)
  | literal
  | loan (index : Nat)
  | unresolved
  | held
  deriving DecidableEq, Repr, Inhabited

abbrev Roots := List Label
abbrev Row := Array Roots
def roots (r : Row) (i : Nat) := r[i]?.getD []

/-- Slot transfers usually keep a single source and can reuse its list. -/
@[inline] def collect (f : α → Roots) : List α → Roots
  | [j] => f j
  | js => js.flatMap f

theorem collect_mem {f : α → Roots} (hit : j ∈ js) (has : x ∈ f j) : x ∈ collect f js := by
  unfold collect
  split
  · simp_all
  · exact List.mem_flatMap.mpr ⟨j,hit,has⟩

def select (row : Row) (ids : List Nat) (j : Nat) := (ids[j]?.map (roots row)).getD []

def tracks (p : Checked) (s : Slot) := !detached p.records (layout p.records s.ty)

def inputs (q : CheckedProc) (i : Nat) : Roots :=
  if i < q.decl.args.length then [.arg i]
  else match q.decl.slots[i]!.byteSource with
    | some (.literal _) => [.literal]
    | some (.input j) => [.arg j]
    | _ => []

def literalMatches (p : Checked) (arg : Slot) := match arg.byteSource with
  | some (.literal b) => (p.byteData[b.region]?.map Array.size) == some b.data.size
  | _ => true

def initialMatches [Measure] (p : Checked) (arg : Slot) :=
  literalMatches p arg && (arg.byteSource.isNone || ordinary arg)

@[inline] def depends (s : Slot) (names : List String) := names.contains s.name ||
  s.origins.any fun origin => origin.roots.any names.contains

def relatives (q : CheckedProc) (names : List String) :=
  Analysis.Indexed.matching q.decl.args (fun s => depends s names)

def allArgs (q : CheckedProc) : Roots := .literal :: (List.range q.decl.args.length).map Label.arg

/-- A new immutable image may escape through a named shared storage input. -/
def holdsStorage (q : CheckedProc) (i : Nat) :=
  let slot := Check.slotAt q.decl i
  slot.ty == .bytes && q.decl.args.any (fun src => slot.roots.contains src.name && src.ty.storedByteRoot)

/-- Returned byte fields respect declared loan sources. An incoming
    parameter can retain its own descriptor on either ordinary exit. -/
def gives (q : CheckedProc) (i : Nat) : Roots :=
  if Schedule.descriptor q i then [.arg i] else
  match (Check.slotAt q.decl i).origins with
  | none => allArgs q
  | some sources =>
    .arg i :: ((relatives q sources.roots).map Label.arg ++ if holdsStorage q i then [.held] else [])

def substitute (caller : Row) (ids : List Nat) : Label → Roots
  | .arg i => select caller ids i
  | .literal => [.literal]
  | .held => [.held]
  | _ => [.unresolved]

@[inline] def outputs (callee : CheckedProc) (before : Row) (ids : List Nat) (j : Nat) :=
  collect (substitute before ids) (gives callee j)

def call (p : Checked) (row : Row) (name : String) (ids : List Nat) (i : Nat) : Roots :=
  match p.findProc? name with
  | none => [.unresolved]
  | some child =>
    roots row i ++ collect (outputs child row ids) (Analysis.Indexed.matching ids (· == i))

def sources (dst src i : Nat) := if i = dst then [src,i] else [i]

def plainRoute (p : Checked) (q : CheckedProc) (tag : Bool) (i : Nat) : Op → Option (List Nat)
  | .object (.reborrow dst src)
  | .scalar dst (.copy src) => some (sources dst src i)
  | .host (.table dst _ rows) => some (if i = dst then rows else [i])
  | .openSlice dst src .. => some (sources dst src i)
  | .host (.field dst src ..) | .host (.get dst src _) => some (sources dst src i)
  | .endLoans ids => some (if i ∈ ids then [] else [i])
  | .clear dst | .drop dst => some (if i = dst then [] else [i])
  | .move src dst => some (if i = dst then [src] else if i = src then [] else [i])
  | .openWindow w => some (if tag && i == w.dst then [w.source] else [i])
  | .pack dst fields | .inject dst _ fields =>
    some (if i = dst then fields else if i ∈ fields then [] else [i])
  | .unpack src fields => some (if i ∈ fields then [src,i] else if i = src then [] else [i])
  | .caseOf src _ fields borrowed =>
    some (if !tag then [i] else if i ∈ fields then [src,i] else if !borrowed && i == src then [] else [i])
  | op => if Schedule.preserves p q.decl i (.step op 0 0) then some [i] else none

def compatible [Measure] (p : Checked) (q : CheckedProc) (i : Nat) (ids : List Nat) :=
  ids.all (fun j => i == j || decide (stride p q i ≤ stride p q j))

/-- Ordinary transfers compose interval inclusions. Object projection
    first interprets the parent count at its declared stride. -/
def routed [Measure] (p : Checked) (q : CheckedProc) (tag : Bool) (i : Nat) : Op → Option (List Nat)
  | .object (.view dst src _ _ repr) =>
    if repr.parentStride ≤ stride p q src ∧ stride p q dst ≤ repr.childStride then some (sources dst src i) else none
  | .object (.project dst src _ pr) =>
    if pr.parent.layout.size ≤ stride p q src ∧ stride p q dst ≤ pr.layout.size ∧
        pr.offset + pr.count * pr.layout.size ≤ pr.parent.layout.size then some (sources dst src i) else none
  | op => (plainRoute p q tag i op).filter (compatible p q i)

def expire (slot : Nat) (l : Label) := if l = .loan slot then Label.unresolved else l

def fromSlots [Measure] (p : Checked) (q : CheckedProc) (row : Row) (tag : Bool) (i : Nat) (op : Op) : Roots :=
  ((routed p q tag i op).map (collect (roots row))).getD [.unresolved]

def after [Measure] (p : Checked) (q : CheckedProc) (row : Row) (tag : Bool) (i : Nat) : Op → Roots
  | .lendOctets j _ | .object (.lend j ..) => if i = j then [.loan j] else roots row i
  | .returnOctets j .. | .object (.restore _ j ..) => (roots row i).map (expire j)
  | .call name _ ids _ => call p row name ids i
  | .host (.shareBytes dst _) => if i = dst then [.held] else roots row i
  | op => fromSlots p q row tag i op

def both (p : Checked) (before : Row) (gate : Parallel.Site) (i : Nat) :=
  call p before gate.left.name gate.left.slots i ++ call p before gate.right.name gate.right.slots i

/-- A pointer can be observed as an argument, through a borrowed
    aggregate, or by a direct read. A dead slot can be cleared. -/
def uses (op : Op) := op.foldOperands ([] : List Nat)
  (fun out role i => if role matches .write | .clear then out else i :: out) (fun out _ => out)

def validInputs (r : Row) (ids : List Nat) := ids.all (fun i => !(roots r i).contains .unresolved)

end Vive.Core.Reference.ByteOrigin
