-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow
import Vive.Core.CallFrameProof
import Vive.Core.Reference.FrameOccupancy.Inventory
import Vive.Core.Reference.Interleaving.Objects
import Vive.Core.Optimize.LoanSplitProof

namespace Vive.Core.Reference.Interleaving.Hosted
open Objects

/-- A live field window and its parent descriptor. The selector's
    index need not stay live after the projection succeeds. -/
structure Column where
  child : Nat
  width : Nat
  slot : Nat
  size : Nat
  coordinate : Coordinate
  deriving DecidableEq

def Column.Holds (c : Column) (dst n : Nat) (s : Slots) :=
  ∀ v, s[dst]! = some (.byteView v) →
    ∃ parent, s[c.slot]! = some (.byteView parent) ∧ ByteOrigin.Within (scale parent c.size) (scale v n) ∧
      c.coordinate.valid parent.start (scale v n)

/-- A projection relates a child to its parent. A returned split
    relates the two children, even after the lender goes out of scope. -/
inductive WindowFact where
  | column (c : Column)
  | split (left right size : Nat)
  deriving DecidableEq

def WindowFact.holds : WindowFact → Slots → Prop
  | .column c, s => c.Holds c.child c.width s
  | .split i j n, s => Native.Transfers.Separation.Separate s i j n

def Known (row : List WindowFact) (s : Slots) := ∀ f ∈ row, f.holds s

namespace Column

def pick (row : List WindowFact) (dst n : Nat) : Option Column :=
  row.findSome? fun
    | .column c => if c.child == dst && c.width == n then some c else none
    | _ => none

theorem picked (h : Known row s) (chosen : pick row d n = some c) : c.Holds d n s := by
  obtain ⟨f,member,hit⟩ := List.exists_of_findSome?_eq_some chosen
  cases f <;> simp only at hit
  · split at hit <;> try contradiction
    rename_i eq
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    cases hit
    rw [←eq.1,←eq.2]
    exact h _ member
  · contradiction

private def basis (row : List WindowFact) (a n : Nat) : Column :=
  (pick row a n).getD ⟨a,n,a,n,.start⟩

private theorem parent_ok (h : Known row s) : (basis row a n).Holds a n s := by
  unfold basis
  cases hit : pick row a n
  · exact fun v seen => ⟨v,seen,.refl _,rfl⟩
  · exact picked h hit

private def inherit (src : Column) (d n : Nat) (pos : Coordinate) :=
  if src.slot ≠ d then some {src with child := d, width := n, coordinate := src.coordinate.after pos} else none

private def issued (row : List WindowFact) (op : Op) : Option Column :=
  match op with
  | .object (.project d a _ pr) =>
    if pr.range.stop ≤ pr.parent.layout.size then
      (basis row a pr.parent.layout.size).inherit d pr.layout.size (Coordinate.ofOp op) else none
  | .object (.view d a _ _ o) => (basis row a o.parentStride).inherit d o.childStride (Coordinate.ofOp op)
  | .openWindow w => (basis row w.source 1).inherit w.dst 1 .unknown
  | _ => none

private theorem put {s : Slots} {c : Column} (held : s[c.slot]! = some (.byteView parent)) (ne : c.slot ≠ c.child)
    (inside : ByteOrigin.Within (scale parent c.size) (scale w c.width))
    (loc : c.coordinate.valid parent.start (scale w c.width)) :
    c.Holds c.child c.width (s.set! c.child (some (.byteView w))) := by
  intro v value
  have bound := Ownership.inFrame value
  simp [Array.set!_eq_setIfInBounds] at bound
  simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,bound] at value
  cases value
  refine ⟨parent,?_,inside,loc⟩
  simpa [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Ne.symm ne] using held

private theorem reborrow {size : Nat} (h : Known row s) (issue : (basis row a size).inherit d n pos = some c)
    (read : readByteView s a = .ok v) (part : ByteOrigin.Within (scale v size) (scale w n))
    (loc : pos.valid v.start (scale w n)) :
    c.Holds c.child c.width (s.set! d (some (.byteView w))) := by
  obtain ⟨_,held,inside,at_⟩ := parent_ok (a := a) (n := size) h _ (readByteView_iff.mp read)
  unfold inherit at issue
  split at issue <;> try contradiction
  cases issue
  exact put (c := {(basis row a size) with child := d, width := n, coordinate := (basis row a size).coordinate.after pos})
    held (by assumption) (inside.then part) (Coordinate.follow at_ part loc)

private theorem primitive (h : Known row s) (raw : runOp policy s m op = .ok out) (ok : out.ok)
    (seen : issued row op = some c) : c.Holds c.child c.width out.slots := by
  unfold issued at seen
  split at seen <;> try contradiction
  · rename_i dst src idx pr
    split at seen <;> try contradiction
    rename_i room
    obtain ⟨_,read,next⟩ := Result.bind_ok raw
    obtain ⟨_,index,_⟩ := Result.bind_ok next
    rcases projecting (policy := policy) (mem := m) (dst := dst) read index room with refused | ⟨_,done,inside,loc⟩
    · cases raw.symm.trans refused; contradiction
    cases raw.symm.trans done
    exact reborrow h seen read inside loc
  · rename_i dst src off count shape
    obtain ⟨_,read,next⟩ := Result.bind_ok raw
    obtain ⟨_,lower,next⟩ := Result.bind_ok next
    obtain ⟨_,len,_⟩ := Result.bind_ok next
    rcases opening (policy := policy) (mem := m) (dst := dst) (opening := shape) read lower len with bad | ⟨_,done,sub,at_⟩
    · cases raw.symm.trans bad; contradiction
    cases raw.symm.trans done
    exact reborrow h seen read sub at_
  · rcases window_effect raw with ⟨refused,_⟩ | ⟨_,_,_,read,write,sub⟩
    · rw [refused] at ok; contradiction
    rw [write]
    exact reborrow h seen (readByteView_iff.mpr read) (by simpa using sub) True.intro

end Column

namespace WindowFact

private def returned (p : Checked) (q : CheckedProc) (xs : List Nat) (ws : List CallWindow) : Option WindowFact := do
  let pair ← LoanSplit.candidate q.decl Ty.isWindow
  let left ← LoanSplit.output? xs ws pair.left
  let right ← LoanSplit.output? xs ws pair.right
  let size := width p.records q.decl pair.parent
  guard (pair.checked (pair.issues p.findProc? size) q)
  return .split left right size

private theorem no_native (leaf : q.decl.nativeLeaf = some provider) (hit : returned p q xs ws = some fact) : False := by
  simp only [returned,Option.bind_eq_bind,Option.bind_eq_some] at hit
  obtain ⟨_,_,_,_,_,_,_,ok,_⟩ := hit
  simp [guard,LoanSplit.checked,leaf] at ok

private theorem returned_ok (ok : returned p q xs ws = some fact)
    (prep : prepareCall s xs ws = .ok (some (args,parents)))
    (body : Provider.History p policy grant q (entrySlots q args) pc values)
    (exit : q.code[pc]? = some (.ret true)) :
    fact.holds (restoreArgs (moveArgs s xs) xs (restoreParents parents values)) := by
  simp only [returned,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,left,_,right,_,valid,rfl⟩ := ok
  exact LoanSplit.issued (by simpa [guard] using valid) left right prep body exit

@[inline] private def issued (p : Checked) (old : List WindowFact) (op : Op) : Option WindowFact :=
  match op with
  | .call name _ xs ws => (p.findProc? name).bind fun q => returned p q xs ws
  | _ => (Column.issued old op).map .column

@[inline] private def keep (writes : Option (List Nat)) (f : WindowFact) : Bool :=
  let intact i := writes.any fun xs => !xs.contains i
  match f with
  | .column c => intact c.child && intact c.slot
  | .split i j _ => intact i && intact j

@[inline] private def step (p : Checked) (old : List WindowFact) (op : Op) (ok : Bool) :=
  let live := if old.isEmpty then [] else old.filter (keep (ScalarInputs.clobbers ok op))
  (if ok then issued p old op else none).toList ++ live

/-- The second arm can start with the same frame as the first. -/
@[inline] private def captures (q : CheckedProc) (ins : Option Instr) (row : List WindowFact) :=
  match ins with
  | some (.step .joinStart i _) =>
    match q.code[i]? with
    | some (.step _ j _) => [(j,row)]
    | _ => []
  | _ => []

private def edges (p : Checked) (q : CheckedProc) (pc : Nat) (row : List WindowFact) :=
  let ins := q.code[pc]?
  captures q ins row ++ CallFrame.outcomes ins row (step p row)

private def Edge (p : Checked) (q : CheckedProc) (pc : Nat) (s : Slots) (next : Nat) (t : Slots) :=
  ∀ before, Known before s → ∃ after, (next,after) ∈ edges p q pc before ∧ Known after t

private theorem edge (site : q.code[pc]? = some (.step op yes no))
    (possible : ok = true ∨ CallFrame.canRefuse op)
    (kept : ∀ i, CallFrame.keeps {} i ok op → t[i]? = s[i]?)
    (write : ∀ row, Known row s → ok = true → ∀ c, issued p row op = some c → c.holds t) :
    Edge p q pc s (if ok then yes else no) t := by
  intro before h
  refine ⟨_,List.mem_append_right _ (CallFrame.outcome site possible),?_⟩
  intro c seen
  rcases List.mem_append.mp seen with fresh | retained
  · split at fresh <;> try contradiction
    exact write before h ‹_› c (Option.mem_toList.mp fresh)
  split at retained <;> try contradiction
  obtain ⟨old,both⟩ := List.mem_filter.mp retained
  have held := h c old
  cases c <;> simp only [keep,Bool.and_eq_true,←CallFrame.keeps_empty] at both
  all_goals
    simpa only [holds,Column.Holds,Native.Transfers.Separation.Separate,CallInventory.value_eq_join,
      kept _ both.1,kept _ both.2] using held

private theorem visit (h : Provider.History p policy grant q initial pc s) :
    Analysis.Visit (Edge p q) initial pc s := by
  induction h with
  | entry => exact .entry
  | jump _ site prior =>
    exact prior.next (fun row known => ⟨row,by simp [edges,site],known⟩)
  | op _ site raw prior =>
    apply prior.next
    apply edge site (CallFrame.ordinary raw) (fun _ => CallFrame.primitive_frame raw)
    intro row known ok fact seen
    unfold issued at seen
    split at seen
    · cases raw
    · obtain ⟨_,hit,rfl⟩ := Option.map_eq_some.mp seen
      exact Column.primitive known raw ok hit
  | scheduled _ site obs prior =>
    exact prior.next (edge site (CallFrame.scheduled obs)
      (fun _ => CallFrame.scheduled_frame obs) (by cases obs <;> simp [issued,Column.issued]))
  | denied _ site why prior =>
    exact prior.next (edge (ok := false) site (.inr (CallFrame.denied (Provider.mayDeny why))) (fun _ _ => rfl) (by simp))
  | windowRefused _ site _ prior =>
    exact prior.next (edge (ok := false) site (.inr rfl) (fun _ _ => rfl) (by simp))
  | call _ site prep found run exitAt prior _ =>
    apply prior.next
    apply edge site (.inr rfl) (fun _ => CallFrame.unpassed)
    intro _ _ ok fact seen
    simp only [issued,Checked.findProc?_eq,found,Option.bind_some] at seen
    exact returned_ok seen prep run (ok ▸ exitAt)
  | native _ site prep found leaf _ prior =>
    apply prior.next
    apply edge site (.inr rfl) (fun _ => CallFrame.unpassed)
    intro _ _ _ _ got
    simp only [issued,Checked.findProc?_eq,found,Option.bind_some] at got
    exact (no_native leaf got).elim

private def merge (a b : List WindowFact) := a.filter b.contains

def atPC (p : Checked) (q : CheckedProc) (pc : Nat) : List WindowFact :=
  let table := Analysis.forward q.code.size [] merge (edges p q)
  (table.bind (Analysis.factAt · pc)).getD []

private theorem checked (trace : Analysis.Visit (Edge p q) start pc s) : Known (atPC p q pc) s := by
  have joined {a b t} (same : merge a b == a) (h : Known b t) : Known a t := by
    rw [←eq_of_beq same]
    intro fact member
    exact h fact (List.contains_iff_mem.mp (List.mem_filter.mp member).2)
  unfold atPC
  cases ok : Analysis.forward q.code.size [] merge (edges p q) with
  | none => simp [Known]
  | some row =>
    obtain ⟨_,where_,h⟩ := Analysis.facts_on_visit (meaning := Known) (step := Edge p q) ok
      (by simp [Known]) joined (fun fact next => next _ fact) trace
    simpa [where_] using h

theorem observed (h : Provider.History p policy grant q start pc s) : Known (atPC p q pc) s :=
  checked (visit h)

theorem arms (h : Provider.History p policy grant q start pc s)
    (fork : q.code[pc]? = some (.step .joinStart l no)) (left : q.code[l]? = some (.step op r n)) :
    Known (atPC p q l) s ∧ Known (atPC p q r) s := by
  refine ⟨observed (.scheduled h fork .gate),checked ((visit h).next ?_)⟩
  intro row known
  exact ⟨row,List.mem_append_left _ (by simp [captures,fork,left]),known⟩

end WindowFact
end Vive.Core.Reference.Interleaving.Hosted
