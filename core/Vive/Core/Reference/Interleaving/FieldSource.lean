-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow
import Vive.Core.CallFrameProof
import Vive.Core.DeferredIndex
import Vive.Core.Reference.FrameOccupancy.Inventory
import Vive.Core.Reference.Interleaving.Objects
import Vive.Core.Reference.Interleaving.WindowSources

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
    ∃ parent, s[c.slot]! = some (.byteView parent) ∧ ByteOrigin.Within (parent.extent c.size) (v.extent n) ∧
      c.coordinate.valid parent.start (v.extent n)

/-- A holder and its element width describe a byte footprint. -/
structure WindowSlot where
  slot : Nat
  size : Nat
  deriving DecidableEq

/-- A field retains its coordinate. A returned loan can keep a live
    ancestor or separate two children after their lender goes out of scope. -/
inductive WindowFact where
  | column (c : Column)
  | split (left right : WindowSlot)
  | inside (child parent : WindowSlot)
  deriving DecidableEq

def touches (key : WindowSlot) (s : Slots) (r : ByteRegion) (pos : Nat) :=
  ∃ v, s[key.slot]! = some (.byteView v) ∧ covers (v.extent key.size) r pos

private theorem touches_same {s t : Slots} (eq : t[key.slot]? = s[key.slot]?) :
    touches key t r pos ↔ touches key s r pos := by simp only [touches,CallInventory.value_eq_join,eq]

def WindowFact.holds : WindowFact → Slots → Prop
  | .column c, s => c.Holds c.child c.width s
  | .split a b, s => ∀ r pos, touches a s r pos → ¬ touches b s r pos
  | .inside a b, s => ∀ r pos, touches a s r pos → touches b s r pos

def Known (row : List WindowFact) (s : Slots) := ∀ f ∈ row, f.holds s

/-- Each child knows its sibling at exactly the published width. -/
@[inline] def WindowFact.peer? (src : WindowSlot) : WindowFact → Option WindowSlot
  | .split a b => if a == src then some b else if b == src then some a else none
  | _ => none

@[inline] def WindowFact.pairs (a b : WindowSlot) (f : WindowFact) :=
  (f.peer? a).any (· == b)

private theorem WindowFact.peer (held : f.holds s) (found : peer? a f = some b) : (split a b).holds s := by
  cases f <;> simp only [peer?] at found <;> try contradiction
  split at found
  · cases found
    cases beq_iff_eq.mp ‹_›
    exact held
  split at found <;> try contradiction
  cases found
  cases beq_iff_eq.mp ‹_›
  exact fun r pos u v => held r pos v u

theorem Known.pair (known : Known row s) (hit : row.any (WindowFact.pairs a b)) :
    (WindowFact.split a b).holds s := by
  obtain ⟨fact,mem,yes⟩ := List.any_eq_true.mp hit
  apply WindowFact.peer (known _ mem)
  unfold WindowFact.pairs at yes
  cases e : fact.peer? a <;> simp_all

namespace Column

@[specialize] private def select (fits : Column → Bool) : List WindowFact → Option Column
  | [] => none
  | .column c :: rest => if fits c then some c else select fits rest
  | _ :: rest => select fits rest

private theorem selected {fits : Column → Bool} (h : Known row s) (seen : select fits row = some c) :
    fits c ∧ c.Holds c.child c.width s := by
  induction row with
  | nil => contradiction
  | cons f fs ih =>
    have next := ih (fun x mem => h x (.tail f mem))
    cases f <;> simp only [select] at seen
    · split at seen
      · cases seen
        exact ⟨‹_›,h _ (.head _)⟩
      exact next seen
    all_goals exact next seen

def pick (row : List WindowFact) (dst n : Nat) : Option Column :=
  select (fun c => c.child == dst && c.width == n) row

theorem picked (h : Known row s) (chosen : pick row d n = some c) : c.Holds d n s := by
  obtain ⟨fits,held⟩ := selected h chosen
  simp only [Bool.and_eq_true,beq_iff_eq] at fits
  exact fits.1 ▸ fits.2 ▸ held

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
    (inside : ByteOrigin.Within (parent.extent c.size) (w.extent c.width))
    (loc : c.coordinate.valid parent.start (w.extent c.width)) :
    c.Holds c.child c.width (s.set! c.child (some (.byteView w))) := by
  intro v value
  cases Value.byteView.inj (Option.some.inj (Slots.written value))
  refine ⟨parent,?_,inside,loc⟩
  simpa [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Ne.symm ne] using held

private theorem reborrow {size : Nat} (h : Known row s) (issue : (basis row a size).inherit d n pos = some c)
    (read : readByteView s a = .ok v) (part : ByteOrigin.Within (v.extent size) (w.extent n))
    (loc : pos.valid v.start (w.extent n)) :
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

/-- The closest surviving origin of the occupied bytes. -/
def source (key : WindowSlot) : List WindowFact → WindowSlot
  | [] => key
  | .inside child parent :: tail => if key == child then parent else source key tail
  | _ :: tail => source key tail

theorem covered (h : Known row s) (hit : touches key s r pos) : touches (source key row) s r pos := by
  induction row with
  | nil => exact hit
  | cons f fs ih =>
    have next := ih (fun a seen => h a (.tail f seen))
    cases f <;> simp only [source] <;> try exact next
    split
    · exact h _ (.head _) _ _ ((beq_iff_eq.mp ‹_›) ▸ hit)
    exact next

private def origin (row : List WindowFact) (key : WindowSlot) :=
  let c := Column.basis row key.slot key.size
  source ⟨c.slot,c.size⟩ row

private theorem original (h : Known row s) (hit : touches key s r pos) : touches (origin row key) s r pos := by
  obtain ⟨v,seen,part⟩ := hit
  obtain ⟨p,live,sub,_⟩ := Column.parent_ok (n := key.size) h v seen
  exact covered h ⟨p,live,part.inside sub⟩

/-- A result carries containment, separation, or both. -/
private inductive Loan where
  | pair (left right : WindowSlot) (parent? : Option WindowSlot)
  | child (dst parent : WindowSlot)

private def Loan.holds : Loan → Slots → Slots → Prop
  | .pair l r src?, s, t => (split l r).holds t ∧ ∀ src, src? = some src → ∀ region pos,
      touches l t region pos ∨ touches r t region pos → touches src s region pos
  | .child dst parent, s, t => ∀ r pos, touches dst t r pos → touches parent s r pos

private abbrev untouched (writes : List Nat) (slot : Nat) := !writes.contains slot

private def Loan.children (src : WindowSlot) : Loan → List WindowSlot
  | .child dst p => if p == src then [dst] else []
  | .pair a b p => if p == some src then [a,b] else []

private theorem Loan.inside {c : Loan} (law : c.holds s t) (hit : dst ∈ Loan.children src c)
    (read : touches dst t r pos) : touches src s r pos := by
  cases c <;> simp only [Loan.children] at hit <;> split at hit <;> try contradiction
  case child.isTrue equal =>
    cases beq_iff_eq.mp equal
    cases List.mem_singleton.mp hit
    exact law r pos read
  case pair.isTrue equal =>
    apply law.2 _ (beq_iff_eq.mp equal) r pos
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · exact .inl read
    · exact .inr read

private structure Publication where
  loans : List Loan
  writes : List Nat
  deriving Inhabited

private structure Publication.Valid (call : Publication) (s t : Slots) : Prop where
  same : ∀ i, untouched call.writes i → t[i]? = s[i]?
  held : ∀ c ∈ call.loans, c.holds s t

/-- Children inherit separation from a peer of their lender. The
    same call may publish children of both lenders at once. -/
@[inline] private def inherit (old : List WindowFact) (call : Publication) (origins : Bool)
    (src : WindowSlot) (children : List WindowSlot) : List WindowFact :=
  (if origins then
    let parent := origin old src
    if untouched call.writes parent.slot then children.map (.inside · parent) else []
   else []) ++ old.flatMap fun f =>
    match f.peer? src with
    | some peer =>
      -- Derive each pair of new children from one side of the old split.
      let next := if origins && src.slot < peer.slot then call.loans.flatMap (Loan.children peer) else []
      (next.flatMap fun v => children.map (.split · v)) ++
        (if untouched call.writes peer.slot then children.map (.split · peer) else [])
    | none => []

private theorem inherited (known : Known row s) (valid : Publication.Valid call s t)
    (law : ∀ child ∈ children, ∀ r pos, touches child t r pos → touches src s r pos)
    (hit : f ∈ inherit row call origins src children) : f.holds t := by
  rcases List.mem_append.mp hit with result | peer
  · split at result <;> try contradiction
    dsimp only at result
    split at result <;> try contradiction
    rename_i kept
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp result
    intro r pos child
    rw [touches_same (valid.same _ kept)]
    exact original known (law _ mem r pos child)
  obtain ⟨pair,mem,both⟩ := List.mem_flatMap.mp peer
  split at both <;> try contradiction
  rename_i sibling found
  rcases List.mem_append.mp both with issued | both
  · obtain ⟨_,hit,next⟩ := List.mem_flatMap.mp issued
    split at hit <;> try contradiction
    obtain ⟨_,mem',child⟩ := List.mem_flatMap.mp hit
    obtain ⟨_,given,rfl⟩ := List.mem_map.mp next
    exact fun r pos x y => WindowFact.peer (known _ mem) found r pos (law _ given r pos x)
      (Loan.inside (valid.held _ mem') child y)
  split at both <;> try contradiction
  rename_i live
  obtain ⟨_,granted,rfl⟩ := List.mem_map.mp both
  intro r pos child peer
  rw [touches_same (valid.same _ live)] at peer
  exact WindowFact.peer (known _ mem) found r pos (law _ granted r pos child) peer

@[inline] private def Loan.apply (c : Loan) (old : List WindowFact) (call : Publication) (origins : Bool) :=
  match c with
  | .child dst src => inherit old call origins src [dst]
  | .pair l r parent? => split l r :: parent?.elim [] (fun src => inherit old call origins src [l,r])

private theorem Loan.applied (known : Known row s) (valid : Publication.Valid call s t)
    (mem : loan ∈ call.loans) (hit : f ∈ loan.apply row call origins) : f.holds t := by
  have law := valid.held _ mem
  cases loan with
  | child => exact inherited known valid (by simpa [holds] using law) hit
  | pair a b src =>
    rcases List.mem_cons.mp hit with rfl | hit
    · exact law.1
    cases src <;> try contradiction
    apply inherited known valid _ hit
    intro k mem r pos touch
    exact Loan.inside law (by simpa [children] using mem) touch

/-- Use the same checked descriptor discipline as the dispatch. -/
def Scoped (p : Checked) (q : CheckedProc) :=
  ∃ names mode, Control p names mode ∧ views p names ∧ Registered p names q

private theorem Scoped.calls {pc : Nat} (here : Scoped p q)
    (site : q.code[pc]? = some (.step (.call name ts xs ws) y n)) (found : p.findProc? name = some f) : Scoped p f := by
  obtain ⟨names,mode,safe,held,known⟩ := here
  exact ⟨names,mode,safe,held,name,((safe.body known).calls site found).1,found⟩

private structure Grant (p : Checked) (q : CheckedProc) (xs : List Nat) (ws : List CallWindow) where
  loan : Loan
  sound : ∀ {policy s args parents pc values}, Scoped p q →
    prepareCall s xs ws = .ok (some (args,parents)) →
    Path p policy q (entrySlots q args) pc values → q.code[pc]? = some (.ret true) →
    loan.holds s (restoreArgs (moveArgs s xs) xs (restoreParents parents values))

private abbrev Search (p : Checked) :=
  (q : CheckedProc) → (xs : List Nat) → (ws : List CallWindow) → List (Grant p q xs ws)

/-- A slot survives only if every formal receiving it keeps the descriptor. -/
private def replaced : List Nat → List Slot → List Nat
  | i :: xs, s :: fs =>
    let rest := replaced xs fs
    if Schedule.incoming s then rest else i :: rest
  | xs, _ => xs

private theorem preserved {j : Nat} (intact : i ∉ replaced xs fs) (pair : (i,j) ∈ xs.zipIdx) :
    fs[j]?.any Schedule.incoming := by
  rw [List.mem_zipIdx_iff_getElem?] at pair
  induction xs generalizing fs j with
  | nil => simp at pair
  | cons x xs ih =>
    cases fs with
    | nil => exact False.elim (intact (List.mem_of_getElem? pair))
    | cons f fs =>
      by_cases h : Schedule.incoming f <;> cases j <;> simp_all [replaced]

/-- Resolve new loans and surviving inputs before dataflow iteration. -/
private def returnedAt (find : Search p) : Instr → Publication
  | .step (.call name _ xs ws) .. =>
    match p.findProc? name with
    | some q =>
      let loans := if q.decl.nativeLeaf.isSome then [] else (find q xs ws).map Grant.loan
      ⟨loans,replaced xs q.decl.args⟩
    | _ => ⟨[],xs⟩
  | _ => ⟨[],[]⟩

/-- Lending children leaves the original pair available when their loans end. -/
@[inline] private def clobbers (call : Publication) (ok : Bool) : Op → Option (List Nat)
  | .call .. => some call.writes
  | op => ScalarInputs.clobbers ok op

private theorem unchanged {find : Search p} {pc : Nat} (here : Scoped p q)
    (site : q.code[pc]? = some (.step op y n))
    (kept : ∀ i, CallFrame.keeps {} i ok op → t[i]? = s[i]?)
    (done : CallFrame.Action p policy (Supply p) op s ok t)
    (writes : clobbers (returnedAt find (.step op y n)) ok op = some changed)
    (intact : i ∉ changed) : t[i]? = s[i]? := by
  unfold clobbers at writes
  split at writes
  · cases done with
    | refused => rfl
    | primitive raw => cases raw
    | scheduled obs => cases obs
    | native prep found leaf given =>
      simp only [returnedAt,found,Option.some.injEq] at writes
      subst changed
      obtain ⟨_,_,_,held,known⟩ := here.calls site found
      exact rebind prep fun _ pair => at_native held known leaf given (preserved intact pair)
    | call prep found body exit =>
      simp only [returnedAt,found,Option.some.injEq] at writes
      subst changed
      obtain ⟨_,_,safe,held,known⟩ := here.calls site found
      exact rebindCall prep body fun _ pair => Path.descriptor body safe held known (preserved intact pair)
  · exact kept _ (by simpa [CallFrame.keeps_empty,writes] using intact)

@[inline] private def issued (p : Checked) (q : CheckedProc) (call : Publication) (origins : Bool)
    (old : List WindowFact) (op : Op) : List WindowFact :=
  match op with
  | .call .. => call.loans.flatMap fun loan => loan.apply old call origins
  | _ => ((Column.issued p q old op).map .column).toList

/-- If the parent ends, follow a surviving field whose entire extent lies within it. -/
@[inline] private def survivor (row : List WindowFact) (changed : List Nat) (key : WindowSlot) :=
  if untouched changed key.slot then some key else
    (Column.select (fun c => WindowSlot.mk c.slot c.size == key && untouched changed c.child) row).map
      (fun c => ⟨c.child,c.width⟩)

private theorem survives (h : Known row s) (same : ∀ i, untouched changed i → t[i]? = s[i]?)
    (pick : survivor row changed src = some dst) (hit : touches dst t r pos) : touches src s r pos := by
  unfold survivor at pick
  split at pick
  · cases pick
    simpa only [touches,CallInventory.value_eq_join,same _ ‹_›] using hit
  obtain ⟨field,seen,rfl⟩ := Option.map_eq_some.mp pick
  obtain ⟨fits,held⟩ := Column.selected h seen
  simp only [Bool.and_eq_true,beq_iff_eq] at fits
  rw [←fits.1]
  obtain ⟨v,read,touch⟩ := hit
  rw [CallInventory.value_eq_join,same _ fits.2,←CallInventory.value_eq_join] at read
  obtain ⟨parent,live,inside,_⟩ := held v read
  exact ⟨parent,live,touch.inside inside⟩

@[inline] private def retained (row : List WindowFact) (changed : List Nat) (f : WindowFact) : Option WindowFact :=
  match f with
  | .column c => if untouched changed c.child && untouched changed c.slot then some f else none
  | .inside a b =>
    if untouched changed b.slot then (survivor row changed a).map (.inside · b) else none
  | .split a b =>
    if untouched changed a.slot && untouched changed b.slot then some f
    else do return .split (← survivor row changed a) (← survivor row changed b)

private theorem retained_ok (h : Known row s) (same : ∀ i, untouched changed i → t[i]? = s[i]?)
    (initial : f.holds s) (hit : retained row changed f = some c) : c.holds t := by
  cases f <;> simp only [retained] at hit <;> split at hit <;> try contradiction
  case inside.isTrue live =>
    obtain ⟨dst,chosen,rfl⟩ := Option.map_eq_some.mp hit
    intro r pos x
    rw [touches_same (same _ live)]
    exact initial r pos (survives h same chosen x)
  case column.isTrue both | split.isTrue both =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
    cases hit
    simpa only [holds,Column.Holds,touches,CallInventory.value_eq_join,same _ a,same _ b] using initial
  simp only [Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,a,_,b,rfl⟩ := hit
  exact fun r pos x y => initial r pos (survives h same a x) (survives h same b y)

@[inline] private def step (p : Checked) (q : CheckedProc) (call : Publication) (origins : Bool)
    (old : List WindowFact) (op : Op) (ok : Bool) :=
  let live := if old.isEmpty then [] else
    match clobbers call ok op with
    | none => []
    | some [] => old
    | some xs => old.filterMap (retained old xs)
  (if ok then issued p q call origins old op else []) ++ live

/-- The second arm can start with the same frame as the first. -/
@[inline] private def captures (q : CheckedProc) (ins : Option Instr) (row : List WindowFact) :=
  match ins with
  | some (.step .joinStart i _) =>
    match q.code[i]? with
    | some (.step _ j _) => [(j,row)]
    | _ => []
  | _ => []

private def edges (p : Checked) (q : CheckedProc) (calls : Array Publication) (origins : Bool) (pc : Nat) (row : List WindowFact) :=
  let ins := q.code[pc]?
  captures q ins row ++ CallFrame.outcomes ins row (step p q calls[pc]! origins row)

private abbrev links (find : Search p) (q : CheckedProc) (origins : Bool) :=
  edges p q (q.code.map (returnedAt find)) origins

private def Edge (find : Search p) (q : CheckedProc) (origins : Bool) (pc : Nat) (s : Slots) (next : Nat) (t : Slots) :=
  ∀ before, Known before s → ∃ after, (next,after) ∈ links find q origins pc before ∧ Known after t

private theorem edge {find : Search p} (site : q.code[pc]? = some (.step op yes no))
    (possible : ok = true ∨ CallFrame.canRefuse op)
    (kept : ∀ {i changed}, clobbers (returnedAt find (.step op yes no)) ok op = some changed → i ∉ changed → t[i]? = s[i]?)
    (write : ∀ row, Known row s → ok = true → ∀ c ∈ issued p q (returnedAt find (.step op yes no)) origins row op, c.holds t) :
    Edge find q origins pc s (if ok then yes else no) t := by
  intro before h
  refine ⟨_,List.mem_append_right _ (CallFrame.outcome site possible),?_⟩
  intro c seen
  have at_ : (q.code.map (returnedAt find))[pc]! = returnedAt find (.step op yes no) := by
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,site]
  change c ∈ step p q _ _ before op ok at seen
  rw [at_] at seen
  rcases List.mem_append.mp seen with fresh | retained
  · split at fresh <;> try contradiction
    exact write before h ‹_› c fresh
  split at retained <;> try contradiction
  split at retained <;> try contradiction
  · rename_i untouched
    have unchanged : t = s := Array.ext_getElem? fun i => kept untouched (by simp)
    exact unchanged.symm ▸ h c retained
  · rename_i writes changed
    obtain ⟨_,old,hit⟩ := List.mem_filterMap.mp retained
    exact retained_ok h (fun i h => kept changed (by simpa [untouched] using h)) (h _ old) hit

private theorem visit (find : Search p) (scope : Scoped p q) (h : Path p policy q initial pc s) :
    Analysis.Visit (Edge find q origins) initial pc s := by
  refine CallFrame.follow (fun q start i t => Scoped p q → Analysis.Visit (Edge find q origins) start i t)
    (fun _ _ _ => .entry) (fun site prior here => ?_) (fun _ site _ prior possible kept done here => ?_) h scope
  · exact (prior here).next (fun row known => ⟨row,by simp [links,edges,site],known⟩)
  apply (prior here).next
  apply edge site possible (fun writes intact => unchanged here site kept done writes intact)
  intro row known yes fact hit
  cases yes ▸ done with
  | primitive raw ok =>
    unfold issued at hit
    split at hit
    · cases raw
    · obtain ⟨_,seen,rfl⟩ := Option.map_eq_some.mp (Option.mem_toList.mp hit)
      exact Column.primitive known raw ok seen
  | scheduled obs => cases obs <;> simp [issued,Column.issued] at hit
  | native _ found leaf _ => simp [issued,returnedAt,found,leaf,-Checked.findProc?_eq] at hit
  | call prep found run exit =>
    simp only [issued,returnedAt,found] at hit
    split at hit <;> try contradiction
    obtain ⟨_,mem,issued⟩ := List.mem_flatMap.mp hit
    refine Loan.applied known ⟨?_,?_⟩ mem issued
    · intro i intact
      exact unchanged (find := find) here site kept done
        (by rw [clobbers,returnedAt,found]) (by simpa [untouched] using intact)
    intro loan from_
    obtain ⟨claim,_,rfl⟩ := List.mem_map.mp from_
    exact claim.sound (here.calls site found) prep run exit

/-- Partitions may reach a join with the two roles exchanged. -/
private def merge (a b : List WindowFact) := a.filter fun f => match f with
  | .split l r => b.any (pairs l r)
  | _ => b.contains f

private def solve (find : Search p) (q : CheckedProc) (origins : Bool) :=
  let calls := q.code.map (returnedAt find)
  Analysis.forward q.code.size [] merge (edges p q calls origins)

private def row (table : Option (Array (Option (List WindowFact)))) (pc : Nat) :=
  (table.bind (Analysis.factAt · pc)).getD []

abbrev Rows := Thunk (Option (Array (Option (List WindowFact))))

@[inline] def Rows.atPC (table : Rows) (pc : Nat) := row table.get pc

/-- Share the successful return rows across all output pairs.
    Intermediate rows can be discarded before the first pair is checked. -/
private def returns (find : Search p) (q : CheckedProc) (origins : Bool) :=
  let table := solve find q origins
  Analysis.Indexed.filterMapArray q.code fun pc ins =>
    if ins matches .ret true then some (row table pc) else none

private theorem atReturn {find : Search p} {q : CheckedProc} {pc : Nat}
    (pass : (returns find q origins).all test) (exit : q.code[pc]? = some (.ret true)) :
    test (row (solve find q origins) pc) := by
  apply List.all_eq_true.mp pass
  exact List.mem_filterMap.mpr ⟨(.ret true,pc),List.mem_zipIdx_iff_getElem?.mpr (by simpa using exit),rfl⟩

private theorem checked (trace : Analysis.Visit (Edge find q origins) start pc s) : Known (row (solve find q origins) pc) s := by
  have joined {a b t} (same : merge a b == a) (h : Known b t) : Known a t := by
    rw [←eq_of_beq same]
    intro fact member
    have found := (List.mem_filter.mp member).2
    cases fact with
    | split => exact h.pair found
    | column | inside => exact h _ (List.contains_iff_mem.mp found)
  unfold row
  cases ok : solve find q origins with
  | none => simp [Known]
  | some table =>
    obtain ⟨_,where_,h⟩ := Analysis.facts_on_visit (meaning := Known) (step := Edge find q origins) ok
      (by simp [Known]) joined (fun fact next => next _ fact) trace
    simpa [where_] using h

private theorem contained {s t : Slots} {a b n : Nat} (inside : ByteOrigin.Descends s[a]! t[b]! n)
    (hit : touches ⟨b,n⟩ t r pos) : touches ⟨a,n⟩ s r pos := by
  obtain ⟨v,seen,touch⟩ := hit
  obtain ⟨parent,read,part⟩ := inside v seen
  exact ⟨parent,read,touch.inside part⟩

@[inline] private def direct (p : Checked) (q : CheckedProc) (xs : List Nat) (ws : List CallWindow)
    (l r : Slot × Nat) : Option (Grant p q xs ws) := do
  guard (l.1.ty == r.1.ty || width p.records q.decl l.2 == width p.records q.decl r.2)
  let root ← LoanSplit.parent? q.decl Ty.isWindow l.1 r.1
  let pair := LoanSplit.mk root l.2 r.2
  let n := width p.records q.decl root
  match mapped : pair.actual? xs ws n with
  | none => none
  | some a =>
    if ok : pair.checked (pair.issues p.findProc? n) q then
      some ⟨.pair ⟨a.left,n⟩ ⟨a.right,n⟩ (some ⟨a.parent,n⟩),by
        intro policy s args parents pc values _ prep body exit
        have law := LoanSplit.actual_sound mapped prep (LoanSplit.children ok body exit)
        refine ⟨fun region pos ⟨_,x,u⟩ ⟨_,y,v⟩ => law.separate _ _ x y region pos u v,?_⟩
        intro key eq region pos hit
        cases eq
        exact hit.elim (contained law.1) (contained law.2.1)⟩
    else none

/-- Check each lender once for all pairs of published outputs. -/
private structure Output (p : Checked) (q : CheckedProc) (xs : List Nat) (ws : List CallWindow) where
  index : Nat
  slot : Nat
  size : Nat
  published : LoanSplit.output? xs ws index = some slot
  source : Option {r // granted p q xs ws slot size = some r}

private def Output.read (p : Checked) (q : CheckedProc) (xs : List Nat) (ws : List CallWindow)
    (i : Nat) : Option (Output p q xs ws) :=
  match hit : LoanSplit.output? xs ws i with
  | none => none
  | some slot =>
    let n := width p.records q.decl i
    some ⟨i,slot,n,hit,if ws.isEmpty then none else (granted p q xs ws slot n).attach⟩

private theorem narrower (u : InputRange) (hit : u.hit s r pos) (unit : u.window?.all (·.stride == u.size)) :
    touches ⟨u.slot,u.size⟩ s r pos := by
  obtain ⟨parent,_,read,portion,inside,_⟩ := hit
  exact ⟨parent,read,inside.inside (portion.within fun w here => Nat.le_of_eq (by simpa [here] using unit))⟩

/-- An annotation nominates the lender. Every successful return must
    retain its descriptor and enclose the result at the two byte strides. -/
private def Output.inherited {find : Search p} (r : Output p q xs ws)
    (table : Thunk (List (List WindowFact))) (solved : table.get = returns find q origins) :
    Option (Grant p q xs ws) := do
  let name ← q.decl.args[r.index]?.bind (·.exactRoot?)
  let j ← q.decl.args.findIdx? (·.name == name)
  let src ← xs[j]?.attach
  let size := width p.records q.decl j
  if ok : Schedule.descriptor q j ∧ (∀ w ∈ ws, w.position = j → w.stride = size) ∧
      table.get.all (fun facts => origin facts ⟨r.index,r.size⟩ == ⟨j,size⟩) then
    return ⟨.child ⟨r.slot,r.size⟩ ⟨src.val,size⟩,by
      intro policy s args parents pc values scope prep body exit region pos ⟨v,read,hit⟩
      have known := checked (origins := origins) (visit find scope body)
      rw [solved] at ok
      have touch := original (key := ⟨r.index,r.size⟩) known ⟨v,LoanSplit.published r.published prep read,hit⟩
      have same : origin (row (solve find q origins) pc) ⟨r.index,r.size⟩ = ⟨j,size⟩ :=
        beq_iff_eq.mp (atReturn ok.2.2 exit)
      rw [same] at touch
      obtain ⟨_,_,safe,stable,here⟩ := scope
      have unchanged := body.descriptor safe stable here ok.1
      obtain ⟨x,seen,within⟩ := (touches_same (key := ⟨j,size⟩) unchanged).mp touch
      have bound : j < args.size := by rw [prepare_size prep]; exact (List.getElem?_eq_some_iff.mp src.property).1
      rw [entrySlots_value bound] at seen
      exact contained (ByteOrigin.Descends.narrowed prep src.property ok.2.1) ⟨x,seen,within⟩⟩
  none

private def Output.apart (l r : Output p q xs ws) (ready : Windows xs ws) : Option (Grant p q xs ws) := do
  let x ← l.source
  let y ← r.source
  if yes : x.val.apart y.val (fun _ _ => false) then
    return ⟨.pair ⟨l.slot,l.size⟩ ⟨r.slot,r.size⟩ (some ⟨x.val.slot,x.val.size⟩),by
      intro policy s args parents pc values _ prep run exit
      have origins := granted_supplies ready exit prep run
      refine ⟨?_,?_⟩
      · intro region pos ⟨v,seen,u⟩ ⟨w,read,t⟩
        exact yes.excludes (by simp [Roots.sound])
          (origins _ _ _ x.property _ _ _ seen u) (origins _ _ _ y.property _ _ _ read t)
      · intro src eq region pos child
        cases eq
        rcases child with ⟨_,read,hit⟩ | ⟨_,read,hit⟩
        · exact narrower _ (origins _ _ _ x.property _ _ _ read hit) yes.1
        · have common := yes.2.2
          split at common <;> try contradiction
          rw [‹x.val.slot = y.val.slot›,common.1]
          exact narrower _ (origins _ _ _ y.property _ _ _ read hit) yes.2.1⟩
  none

/-- Returned fields retain their relative positions in a live record.
    Their element widths and the two selected rows may differ. -/
private def separated (row : List WindowFact) (x y : WindowSlot) :=
  row.any (pairs x y) ||
    let a := Column.basis row x.slot x.size
    let b := Column.basis row y.slot y.size
    a.slot == b.slot && a.coordinate.separate b.coordinate

private theorem separate (known : Known facts s) (pass : separated facts x y) : (split x y).holds s := by
  rcases Bool.or_eq_true_iff.mp pass with cut | fields
  · exact known.pair cut
  obtain ⟨same,apart⟩ := Bool.and_eq_true_iff.mp fields
  intro region pos ⟨a,u,v⟩ ⟨b,w,t⟩
  obtain ⟨_,l,_,left⟩ := Column.parent_ok (n := x.size) known a u
  obtain ⟨_,r,_,right⟩ := Column.parent_ok (n := y.size) known b w
  rw [beq_iff_eq.mp same,r] at l
  cases l
  exact Coordinate.apart apart left right v t

/-- A common input can establish a pair directly. Otherwise try
    the preflight or require the pair at every successful return. -/
private def grants (find : Search p) (origins : Bool) (outputs : List (Slot × Nat)) : Search p := fun q xs ws => Id.run do
  if let [l,r] := outputs then
    if let some issued := direct p q xs ws l r then return [issued]
  let table := deferredIndex fun _ => returns find q origins
  let rows := outputs.filterMap fun (_,i) => Output.read p q xs ws i
  let valid := decide (Windows xs ws)
  let issued : List (Grant p q xs ws) := rows.flatMap fun l => rows.filterMap fun r => do
    guard (l.index < r.index)
    if ok : valid then
      if let some issued := l.apart r (of_decide_eq_true ok) then return issued
    if pass : table.get.all (fun facts => separated facts ⟨l.index,l.size⟩ ⟨r.index,r.size⟩) then
      return ⟨.pair ⟨l.slot,l.size⟩ ⟨r.slot,r.size⟩ none,fun scope prep body exit =>
        ⟨fun region pos ⟨v,x,u⟩ ⟨w,y,t⟩ =>
          separate (checked (origins := origins) (visit find scope body)) (atReturn pass exit) region pos
            ⟨v,LoanSplit.published l.published prep x,u⟩ ⟨w,LoanSplit.published r.published prep y,t⟩,by simp⟩⟩
    none
  unless origins do return issued
  let held := issued.flatMap fun g => match g.loan with
    | .pair l r (some _) => [l.slot,r.slot]
    | _ => []
  return issued ++ rows.filterMap fun r =>
    if held.contains r.slot then none else r.inherited table (find := find) (origins := origins) rfl

/-- The producing call uses each actual once. Follow outputs used
    again by a call, a projection or the enclosing return. -/
private def uses (p : Checked) (q : CheckedProc) (returned : List (Slot × Nat)) :=
  let size := q.decl.args.length + q.decl.locals.length
  let record (row : Array Nat) (slot : Nat) := row.modify slot (·+1)
  let initial := returned.foldl (fun row (_,i) => record row i) (Array.replicate size 0)
  q.code.foldl (fun row ins => match ins with
    | .step (.call _ _ xs _) .. => xs.foldl record row
    | .step op .. => ((Column.issued p q [] op).map Column.slot).elim row (record row)
    | _ => row) initial

/-- Follow acyclic wrappers. Look up individual lenders only if pairs do not suffice. -/
private def descend (p : Checked) (origins : Bool) (ancestors : List String) : Nat → CheckedProc → List (Slot × Nat) → Search p
  | 0,_,_ => fun _ _ _ => []
  | k+1,parent,needed =>
    let counts := Thunk.mk fun _ => uses p parent needed
    fun q xs ws =>
      let outputs := LoanSplit.outputs q.decl Ty.isWindow
      let outputs := if outputs.tail.tail.isEmpty then outputs
        else outputs.filter fun (_,i) => xs[i]?.any (fun slot => counts.get.getD slot 0 > 1)
      if (if origins then outputs.isEmpty else outputs.tail.isEmpty) || ancestors.contains q.decl.name then []
      else grants (descend p origins (q.decl.name :: ancestors) k q outputs) origins outputs q xs ws

private def search (p : Checked) (q : CheckedProc) (origins : Bool) := descend p origins [] p.procs.length q []

/-- All dispatches in one procedure can share the same checked rows. -/
def rows (p : Checked) (q : CheckedProc) (origins := false) : Rows := Thunk.mk fun _ => solve (search p q origins) q origins

def Evidence (p : Checked) (q : CheckedProc) (pc : Nat) (s : Slots) :=
  ∀ origins, Known ((rows p q origins).atPC pc) s

theorem observed (scope : Scoped p q) (h : Path p policy q start pc s) : Evidence p q pc s :=
  fun origins => checked (visit (search p q origins) scope h)

theorem arms (scope : Scoped p q) (h : Path p policy q start pc s)
    (fork : q.code[pc]? = some (.step .joinStart l no)) (left : q.code[l]? = some (.step op r n)) :
    Evidence p q l s ∧ Evidence p q r s := by
  refine ⟨observed scope (.scheduled h fork .gate),fun origins => checked ((visit (search p q origins) scope h).next ?_)⟩
  intro row known
  exact ⟨row,List.mem_append_left _ (by simp [captures,fork,left]),known⟩

end WindowFact
end Vive.Core.Reference.Interleaving.Hosted
