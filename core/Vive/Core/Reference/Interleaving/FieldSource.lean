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
  | split (left right : Nat × Nat)
  deriving DecidableEq

/-- A holder and its element width describe a byte footprint. -/
def touches (key : Nat × Nat) (s : Slots) (r : ByteRegion) (pos : Nat) :=
  ∃ v, s[key.1]! = some (.byteView v) ∧ covers (ByteOrigin.extent v key.2) r pos

def WindowFact.holds : WindowFact → Slots → Prop
  | .column c, s => c.Holds c.child c.width s
  | .split a b, s => ∀ r pos, touches a s r pos → ¬ touches b s r pos

def Known (row : List WindowFact) (s : Slots) := ∀ f ∈ row, f.holds s

/-- A split gives separation in either order, at the two verified widths. -/
def WindowFact.pairs (x y : Nat × Nat) : WindowFact → Bool
  | .split a b => (x == a && y == b) || (x == b && y == a)
  | _ => false

theorem Known.pair (known : Known row s) (hit : row.any (WindowFact.pairs a b)) :
    (WindowFact.split a b).holds s := by
  obtain ⟨fact,mem,yes⟩ := List.any_eq_true.mp hit
  have held := known _ mem
  cases fact <;> simp only [WindowFact.pairs,Bool.false_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at yes
  rcases yes with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact held
  · exact fun r pos u v => held r pos v u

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

private def issued (p : Checked) (q : CheckedProc) (row : List WindowFact) (op : Op) : Option Column :=
  match op with
  | .object (.project d a _ pr) =>
    if pr.range.stop ≤ pr.parent.layout.size then
      (basis row a pr.parent.layout.size).inherit d pr.layout.size (Coordinate.ofOp op) else none
  | .object (.view d a _ _ o) => (basis row a o.parentStride).inherit d o.childStride (Coordinate.ofOp op)
  | .object (.reborrow d a) =>
    let n := Hosted.width p.records q.decl a
    (basis row a n).inherit d n .start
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
    (seen : issued p q row op = some c) : c.Holds c.child c.width out.slots := by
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
  · rename_i dst src
    have dest : c.child = dst := by
      simp only [inherit] at seen
      split at seen <;> cases seen; rfl
    intro child live
    have parent := Objects.reborrowed raw (dest ▸ live)
    obtain ⟨_,read,done⟩ := Result.bind_ok raw
    cases Option.some.inj ((liveAt_iff.mp read).symm.trans parent)
    cases done
    exact reborrow h seen (readByteView_iff.mpr parent) (.refl _) rfl child live
  · rcases window_effect raw with ⟨refused,_⟩ | ⟨_,_,_,read,write,sub⟩
    · rw [refused] at ok; contradiction
    rw [write]
    exact reborrow h seen (readByteView_iff.mpr read) (by simpa using sub) True.intro

end Column

namespace WindowFact

private structure Plan (p : Checked) (q : CheckedProc) (pair : LoanSplit) where
  left : Nat
  right : Nat
  sound : ∀ {policy grant start pc s}, Provider.History p policy grant q start pc s →
    q.code[pc]? = some (.ret true) → (split (pair.left,left) (pair.right,right)).holds s

private abbrev Search (p : Checked) := (q : CheckedProc) → (pair : LoanSplit) → Option (Plan p q pair)

private def direct (p : Checked) : Search p := fun q pair =>
  let n := width p.records q.decl pair.parent
  if yes : pair.checked (pair.issues p.findProc? n) q then
    some ⟨n,n,fun run exit region pos ⟨_,a,u⟩ ⟨_,b,v⟩ => LoanSplit.issued yes run exit _ _ a b region pos u v⟩
  else none

private def returned (find : Search p) (q : CheckedProc) (xs : List Nat) (ws : List CallWindow) : Option WindowFact := do
  guard q.decl.nativeLeaf.isNone
  let pair ← LoanSplit.candidate q.decl Ty.isWindow
  let left ← LoanSplit.output? xs ws pair.left
  let right ← LoanSplit.output? xs ws pair.right
  let plan ← find q pair
  return .split (left,plan.left) (right,plan.right)

private theorem no_native (leaf : q.decl.nativeLeaf = some provider) (hit : returned find q xs ws = some fact) : False := by
  simp [returned,guard,leaf] at hit
  contradiction

private theorem returned_ok {find : Search p} (ok : returned find q xs ws = some fact)
    (prep : prepareCall s xs ws = .ok (some (args,parents)))
    (body : Provider.History p policy grant q (entrySlots q args) pc values)
    (exit : q.code[pc]? = some (.ret true)) :
    fact.holds (restoreArgs (moveArgs s xs) xs (restoreParents parents values)) := by
  simp only [returned,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,left,_,right,plan,_,rfl⟩ := ok
  intro r i ⟨v,l,u⟩ ⟨w,j,t⟩
  exact plan.sound body exit r i ⟨v,LoanSplit.published left prep l,u⟩ ⟨w,LoanSplit.published right prep j,t⟩

/-- Resolve a callee once per site, before dataflow iteration. -/
private def returnedAt (find : Search p) : Instr → Option WindowFact
  | .step (.call name _ xs ws) .. => (p.findProc? name).bind fun q => returned find q xs ws
  | _ => none

@[inline] private def issued (p : Checked) (q : CheckedProc) (call : Option WindowFact)
    (old : List WindowFact) (op : Op) : Option WindowFact :=
  match op with
  | .call .. => call
  | _ => (Column.issued p q old op).map .column

/-- If the parent ends, follow a surviving field whose entire extent lies within it. -/
@[inline] private def survivor (row : List WindowFact) (intact : Nat → Bool) (key : Nat × Nat) :=
  if intact key.1 then some key else row.findSome? fun
    | .column c => if (c.slot,c.size) == key && intact c.child then some (c.child,c.width) else none
    | _ => none

private theorem survives (h : Known row s) (same : ∀ i, intact i → t[i]? = s[i]?)
    (pick : survivor row intact src = some dst) (hit : touches dst t r pos) : touches src s r pos := by
  unfold survivor at pick
  split at pick
  · cases pick
    simpa only [touches,CallInventory.value_eq_join,same _ ‹_›] using hit
  obtain ⟨f,mem,part⟩ := List.exists_of_findSome?_eq_some pick
  cases f <;> simp only at part <;> try contradiction
  split at part <;> try contradiction
  rename_i fits
  simp only [Bool.and_eq_true,beq_iff_eq] at fits
  cases part
  rw [←fits.1]
  obtain ⟨v,read,touch⟩ := hit
  rw [CallInventory.value_eq_join,same _ fits.2,←CallInventory.value_eq_join] at read
  obtain ⟨parent,live,inside,_⟩ := h _ mem v read
  rw [←ByteOrigin.extent_scale,←ByteOrigin.extent_scale] at inside
  exact ⟨parent,live,touch.inside inside⟩

@[inline] private def retained (row : List WindowFact) (intact : Nat → Bool) (f : WindowFact) : Option WindowFact :=
  match f with
  | .column c => if intact c.child && intact c.slot then some f else none
  | .split a b => do return .split (← survivor row intact a) (← survivor row intact b)

private theorem retained_ok (h : Known row s) (same : ∀ i, intact i → t[i]? = s[i]?)
    (initial : f.holds s) (hit : retained row intact f = some c) : c.holds t := by
  cases f <;> simp only [retained] at hit
  · split at hit <;> try contradiction
    rename_i both
    cases hit
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
    simpa only [holds,Column.Holds,CallInventory.value_eq_join,same _ a,same _ b] using initial
  · simp only [Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,a,_,b,rfl⟩ := hit
    exact fun r pos x y => initial r pos (survives h same a x) (survives h same b y)

@[inline] private def step (p : Checked) (q : CheckedProc) (call : Option WindowFact)
    (old : List WindowFact) (op : Op) (ok : Bool) :=
  let live := if old.isEmpty then [] else
    match ScalarInputs.clobbers ok op with
    | none => []
    | some [] => old
    | some xs => old.filterMap (retained old fun i => !xs.contains i)
  (if ok then issued p q call old op else none).toList ++ live

/-- The second arm can start with the same frame as the first. -/
@[inline] private def captures (q : CheckedProc) (ins : Option Instr) (row : List WindowFact) :=
  match ins with
  | some (.step .joinStart i _) =>
    match q.code[i]? with
    | some (.step _ j _) => [(j,row)]
    | _ => []
  | _ => []

private def edges (p : Checked) (q : CheckedProc) (calls : Array (Option WindowFact)) (pc : Nat) (row : List WindowFact) :=
  let ins := q.code[pc]?
  captures q ins row ++ CallFrame.outcomes ins row (step p q calls[pc]! row)

private abbrev links (find : Search p) (q : CheckedProc) :=
  edges p q (q.code.map (returnedAt find))

private def Edge (find : Search p) (q : CheckedProc) (pc : Nat) (s : Slots) (next : Nat) (t : Slots) :=
  ∀ before, Known before s → ∃ after, (next,after) ∈ links find q pc before ∧ Known after t

private theorem edge {find : Search p} (site : q.code[pc]? = some (.step op yes no))
    (possible : ok = true ∨ CallFrame.canRefuse op)
    (kept : ∀ i, CallFrame.keeps {} i ok op → t[i]? = s[i]?)
    (write : ∀ row, Known row s → ok = true → ∀ c, issued p q (returnedAt find (.step op yes no)) row op = some c → c.holds t) :
    Edge find q pc s (if ok then yes else no) t := by
  intro before h
  refine ⟨_,List.mem_append_right _ (CallFrame.outcome site possible),?_⟩
  intro c seen
  rcases List.mem_append.mp seen with fresh | retained
  · split at fresh <;> try contradiction
    apply write before h ‹_› c
    simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,site] using Option.mem_toList.mp fresh
  split at retained <;> try contradiction
  split at retained <;> try contradiction
  · rename_i untouched
    have unchanged : t = s := Array.ext_getElem? fun i => kept i (by simp [CallFrame.keeps_empty,untouched])
    exact unchanged.symm ▸ h c retained
  · rename_i writes changed
    obtain ⟨_,old,hit⟩ := List.mem_filterMap.mp retained
    exact retained_ok h (fun i h => kept i (by simpa [CallFrame.keeps_empty,changed] using h)) (h _ old) hit

private theorem visit (find : Search p) (h : Provider.History p policy grant q initial pc s) :
    Analysis.Visit (Edge find q) initial pc s := by
  refine CallFrame.follow (fun q => Analysis.Visit (Edge find q)) (fun _ _ => .entry)
    (fun site prior => ?_) (fun _ site _ prior possible kept done => ?_) h
  · exact prior.next (fun row known => ⟨row,by simp [links,edges,site],known⟩)
  apply prior.next
  apply edge site possible kept
  intro row known yes fact hit
  cases done yes with
  | primitive raw ok =>
    unfold issued at hit
    split at hit
    · cases raw
    · obtain ⟨_,seen,rfl⟩ := Option.map_eq_some.mp hit
      exact Column.primitive known raw ok seen
  | scheduled obs => cases obs <;> simp [issued,Column.issued] at hit
  | native found leaf => exact (no_native leaf (by simpa only [issued,returnedAt,found,Option.bind_some] using hit)).elim
  | call prep found run exit =>
    exact returned_ok (by simpa only [issued,returnedAt,found,Option.bind_some] using hit) prep run exit

private def merge (a b : List WindowFact) := a.filter b.contains

private def solve (find : Search p) (q : CheckedProc) :=
  let calls := q.code.map (returnedAt find)
  Analysis.forward q.code.size [] merge (edges p q calls)

private def row (table : Option (Array (Option (List WindowFact)))) (pc : Nat) :=
  (table.bind (Analysis.factAt · pc)).getD []

private theorem checked (trace : Analysis.Visit (Edge find q) start pc s) : Known (row (solve find q) pc) s := by
  have joined {a b t} (same : merge a b == a) (h : Known b t) : Known a t := by
    rw [←eq_of_beq same]
    intro fact member
    exact h fact (List.contains_iff_mem.mp (List.mem_filter.mp member).2)
  unfold row
  cases ok : solve find q with
  | none => simp [Known]
  | some table =>
    obtain ⟨_,where_,h⟩ := Analysis.facts_on_visit (meaning := Known) (step := Edge find q) ok
      (by simp [Known]) joined (fun fact next => next _ fact) trace
    simpa [where_] using h

/-- A wrapper may return narrower children with unequal element widths. -/
private def adapted (find : Search p) : Search p := fun q pair =>
  let l := width p.records q.decl pair.left
  let r := width p.records q.decl pair.right
  let table := solve find q
  if pass : Analysis.Indexed.allArray q.code (fun pc ins => match ins with
      | .ret true => (row table pc).any (pairs (pair.left,l) (pair.right,r))
      | _ => true) then
    some ⟨l,r,fun h exit => (checked (visit find h)).pair (Analysis.Indexed.allArray_at pass exit)⟩
  else none

/-- Follow acyclic wrappers. Repeated procedure names cannot justify a new split. -/
private def descend (p : Checked) (ancestors : List String) : Nat → Search p
  | 0 => direct p
  | k+1 => fun q pair =>
    direct p q pair <|>
      if ancestors.contains q.decl.name then none
      else adapted (descend p (q.decl.name :: ancestors) k) q pair

private def search (p : Checked) := descend p [] p.procs.length

def atPC (p : Checked) (q : CheckedProc) (pc : Nat) := row (solve (search p) q) pc

theorem observed (h : Provider.History p policy grant q start pc s) : Known (atPC p q pc) s :=
  checked (visit (search p) h)

theorem arms (h : Provider.History p policy grant q start pc s)
    (fork : q.code[pc]? = some (.step .joinStart l no)) (left : q.code[l]? = some (.step op r n)) :
    Known (atPC p q l) s ∧ Known (atPC p q r) s := by
  refine ⟨observed (.scheduled h fork .gate),checked ((visit (search p) h).next ?_)⟩
  intro row known
  exact ⟨row,List.mem_append_left _ (by simp [captures,fork,left]),known⟩

end WindowFact
end Vive.Core.Reference.Interleaving.Hosted
