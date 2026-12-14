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

@[inline] def Column.childKey (c : Column) : WindowSlot := ⟨c.child,c.width⟩
@[inline] def Column.range (c : Column) : InputRange := ⟨c.slot,c.size,none,c.coordinate⟩

private def Column.forChild (c : Column) (dst : WindowSlot) :=
  {c with child := dst.slot, width := dst.size}

private theorem Column.same {c : Column} {t s : Slots} (eq : t[c.slot]? = s[c.slot]?) :
    c.range.hit t r pos ↔ c.range.hit s r pos := by
  simp only [range,InputRange.hit,Portion,Slots.read_congr eq]

structure WindowPair where
  left : WindowSlot
  right : WindowSlot
  deriving DecidableEq

/-- Exchanges of two distinct roles or lenders describe the same pair. -/
def WindowPair.ordered (a b : WindowSlot) : WindowPair :=
  if a.slot < b.slot then ⟨a,b⟩ else ⟨b,a⟩

/-- A field retains its coordinate. A returned loan can keep a live
    ancestor or separate two children after their lender goes out of scope. -/
inductive WindowFact where
  | column (c : Column)
  | split (left right : WindowSlot)
  | inside (c : Column)
  | linked (children parents : WindowPair)
  deriving DecidableEq

private theorem touches_same {s t : Slots} (eq : t[key.slot]? = s[key.slot]?) :
    touches key t r pos ↔ touches key s r pos := by simp only [touches,Slots.read_congr eq]

def WindowPair.hit (k : WindowPair) (s : Slots) (r : ByteRegion) (pos : Nat) :=
  touches k.1 s r pos ∧ touches k.2 s r pos

private theorem WindowPair.ordered_hit : (ordered a b).hit s r pos ↔ touches a s r pos ∧ touches b s r pos := by
  unfold ordered
  split <;> simp only [hit,and_comm]

/-- Overlap of the results would require overlap of the original inputs,
    whichever assignment of lenders the return selected. -/
def WindowPair.within (c p : WindowPair) (s t : Slots) :=
  ∀ r pos, c.hit t r pos → p.hit s r pos

def WindowFact.holds : WindowFact → Slots → Prop
  | .column c, s => c.Holds c.child c.width s
  | .split a b, s => ∀ r pos, touches a s r pos → ¬ touches b s r pos
  | .linked x y, s => x.within y s s
  | .inside c, s => ∀ r pos, touches c.childKey s r pos → c.range.hit s r pos

def Known (row : List WindowFact) (s : Slots) := ∀ f ∈ row, f.holds s

/-- Each child knows its sibling at exactly the published width. -/
@[inline] def WindowFact.peer? (src : WindowSlot) : WindowFact → Option WindowSlot
  | .split a b => if a == src then some b else if b == src then some a else none
  | _ => none

def WindowFact.paired (a b : WindowSlot) : List WindowFact → Bool
  | [] => false
  | f :: rest => (f.peer? a).any (· == b) || paired a b rest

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

theorem Known.pair (known : Known row s) (hit : WindowFact.paired a b row) :
    (WindowFact.split a b).holds s := by
  induction row with
  | nil => contradiction
  | cons f rest ih =>
    rcases Bool.or_eq_true_iff.mp hit with here | later
    · apply WindowFact.peer (known _ (.head _))
      cases e : f.peer? a <;> simp_all
    · exact ih (fun _ mem => known _ (.tail _ mem)) later

@[inline] def WindowFact.available (roots : Roots) (a b : WindowSlot) : WindowFact → Bool
  | .linked roles ⟨l,r⟩ =>
    roles == WindowPair.ordered a b && l.slot != r.slot && (roots l.range r.range || roots r.range l.range)
  | f => (f.peer? a).any (· == b)

theorem Known.available (known : Known row s) (roots : Roots.sound rule s)
    (hit : row.any (WindowFact.available rule a b)) : (WindowFact.split a b).holds s := by
  obtain ⟨f,mem,yes⟩ := List.any_eq_true.mp hit
  unfold WindowFact.available at yes
  split at yes
  · rename_i roles l r
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.or_eq_true] at yes
    intro region pos x y
    obtain ⟨⟨v,left,u⟩,⟨w,right,z⟩⟩ := known _ mem region pos (yes.1.1 ▸ WindowPair.ordered_hit.mpr ⟨x,y⟩)
    rcases yes.2 with forward | backward
    · exact roots _ _ yes.1.2 forward _ _ left right region pos u z
    · exact roots _ _ yes.1.2.symm backward _ _ right left region pos z u
  apply WindowFact.peer (known _ mem)
  cases e : f.peer? a <;> simp_all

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

private def basis (row : List WindowFact) (a n : Nat) :=
  (select (fun c => c.child == a && c.width == n) row).getD ⟨a,n,a,n,.start⟩

private theorem parent_ok (h : Known row s) : (basis row a n).Holds a n s := by
  unfold basis
  cases hit : select .. with
  | none => exact fun v seen => ⟨v,seen,.refl _,rfl⟩
  | some c =>
    obtain ⟨fits,held⟩ := selected h hit
    simp only [Bool.and_eq_true,beq_iff_eq] at fits
    exact fits.1 ▸ fits.2 ▸ held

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
  simpa only [Slots.set_other (Ne.symm ne)] using held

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
  · split at seen <;> try contradiction
    obtain ⟨_,read,bad|⟨_,done,inside,loc⟩⟩ := Objects.selected raw ‹_›
    · cases bad; contradiction
    cases done
    exact reborrow h seen read inside loc
  · obtain ⟨_,read,bad|⟨_,done,inside,loc⟩⟩ := Objects.viewed raw
    · cases bad; contradiction
    cases done
    exact reborrow h seen read inside loc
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

/-- A returned cut inherits the field its lender occupied. Only
    containment of the touched byte is needed after the lender expires. -/
private def outer (row : List WindowFact) (c : Column) : Column :=
  match row with
  | [] => c
  | .inside d :: rest => if d.childKey == c.range.key then d else outer rest c
  | _ :: rest => outer rest c

private theorem outer_hit (h : Known row s) (hit : c.range.hit s r pos) :
    (outer row c).range.hit s r pos := by
  induction row with
  | nil => exact hit
  | cons f rest ih =>
    have next := ih (fun _ mem => h _ (.tail _ mem))
    cases f <;> try exact next
    simp only [outer]
    split
    · exact h _ (.head _) r pos ((beq_iff_eq.mp ‹_›).symm ▸ hit.touch rfl)
    · exact next

private theorem field_hit (h : Known row s) (hit : touches key s r pos) :
    (Column.basis row key.slot key.size).range.hit s r pos := by
  obtain ⟨v,seen,part⟩ := hit
  obtain ⟨p,live,sub,loc⟩ := Column.parent_ok (n := key.size) h v seen
  exact ⟨p,p,live,rfl,part.inside sub,_,loc,part⟩

private def parent (row : List WindowFact) (key : WindowSlot) :=
  outer row (Column.basis row key.slot key.size)

private def origin (row : List WindowFact) (key : WindowSlot) := (parent row key).range.key

private theorem original (h : Known row s) (hit : touches key s r pos) : touches (origin row key) s r pos :=
  (outer_hit h (field_hit h hit)).touch rfl

private def parents? (row : List WindowFact) (xy : WindowPair) :=
  row.findSome? fun
    | .linked roles parents => if roles == xy then some parents else none
    | _ => none

private def earlier (row : List WindowFact) (xy : WindowPair) := (parents? row xy).getD xy

private theorem earlier_hit (h : Known row s) (both : xy.hit s r pos) : (earlier row xy).hit s r pos := by
  unfold earlier
  cases found : parents? .. with
  | none => exact both
  | some p =>
    obtain ⟨f,mem,ok⟩ := List.exists_of_findSome?_eq_some found
    cases f <;> try contradiction
    dsimp only at ok
    split at ok <;> try contradiction
    cases ok
    exact h _ mem r pos ((beq_iff_eq.mp ‹_›).symm ▸ both)

/-- Follow a repeated exchange through its live field projections. -/
private def lenders (row : List WindowFact) (xy : WindowPair) :=
  earlier row (WindowPair.ordered (origin row xy.1) (origin row xy.2))

private theorem lenders_hit (h : Known row s) (hit : xy.hit s r pos) : (lenders row xy).hit s r pos :=
  earlier_hit h (WindowPair.ordered_hit.mpr ⟨original h hit.1,original h hit.2⟩)

/-- A result carries containment, separation, or both. -/
private inductive Loan where
  | pair (left right : WindowSlot) (parent? : Option WindowSlot)
  | child (dst parent : WindowSlot)
  | relay (children parents : WindowPair)

private def Loan.holds : Loan → Slots → Slots → Prop
  | .pair l r src?, s, t => (split l r).holds t ∧ ∀ src, src? = some src → ∀ region pos,
      touches l t region pos ∨ touches r t region pos → touches src s region pos
  | .relay x y, s, t => x.within y s t
  | .child dst parent, s, t => ∀ r pos, touches dst t r pos → touches parent s r pos

private abbrev untouched (writes : List Nat) (slot : Nat) := !writes.contains slot

private def Loan.children (src : WindowSlot) : Loan → List WindowSlot
  | .relay .. => []
  | .child dst p => if p == src then [dst] else []
  | .pair a b p => if p == some src then [a,b] else []

private theorem Loan.inside {c : Loan} (law : c.holds s t) (hit : dst ∈ Loan.children src c)
    (read : touches dst t r pos) : touches src s r pos := by
  cases c <;> simp only [Loan.children] at hit <;> try contradiction
  all_goals split at hit <;> try contradiction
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
  total : Bool
  deriving Inhabited

private structure Publication.Valid (call : Publication) (s t : Slots) : Prop where
  same : ∀ i, untouched call.writes i → t[i]? = s[i]?
  held : ∀ c ∈ call.loans, c.holds s t

private def hasColumn : List WindowFact → Bool
  | [] => false
  | .column _ :: _ => true
  | _ :: remaining => hasColumn remaining

/-- Children inherit separation from a peer of their lender. The
    same call may publish children of both lenders at once. -/
private def inherit (old : List WindowFact) (call : Publication) (origins : Bool)
    (src : WindowSlot) (children : List WindowSlot) : List WindowFact :=
  (if origins || hasColumn old then
    let parent := parent old src
    if untouched call.writes parent.slot then children.map (fun dst => .inside (parent.forChild dst)) else []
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
    exact (Column.same (valid.same _ kept)).mpr (outer_hit known (field_hit known (law _ mem r pos child)))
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

private def unchangedPair (changed : List Nat) (pair : WindowPair) :=
  untouched changed pair.1.slot && untouched changed pair.2.slot

private theorem hit_same (same : ∀ i, untouched changed i → t[i]? = s[i]?)
    (intact : unchangedPair changed xy) : xy.hit t r pos ↔ xy.hit s r pos :=
  and_congr (touches_same (same _ (Bool.and_eq_true_iff.mp intact).1))
    (touches_same (same _ (Bool.and_eq_true_iff.mp intact).2))

@[inline] private def issuedRoots (roots : Roots) (facts : List WindowFact) : Roots :=
  fun a b => roots a b || facts.any (available roots a.key b.key)

private theorem issuedRoots_ok (known : Known facts s) (base : Roots.sound roots s) :
    (issuedRoots roots facts).sound s := by
  intro a b ne rule x y l r
  rcases Bool.or_eq_true_iff.mp rule with inputs | loans
  · exact base _ _ ne inputs _ _ l r
  exact fun region pos u v => known.available base loans region pos ⟨x,l,u⟩ ⟨y,r,v⟩

/-- For each pair, keep a direct split even if one child also belongs to
    a field. A different pair may need the field occupied by a lender. -/
def separated (row : List WindowFact) (x y : WindowSlot) (roots : Roots := fun _ _ => false) :=
  paired x y row ||
    let rules := issuedRoots roots row
    let a := Column.basis row x.slot x.size
    let b := Column.basis row y.slot y.size
    decide ((outer row a).range.apart (outer row b).range rules) ||
      decide (a.range.apart b.range rules)

theorem separate (known : Known facts s) (base : Roots.sound roots s)
    (pass : separated facts x y roots) : (split x y).holds s := by
  rcases Bool.or_eq_true_iff.mp pass with cut | fields
  · exact known.pair cut
  intro region pos x y
  have l := field_hit known x
  have r := field_hit known y
  have rules := issuedRoots_ok known base
  rcases Bool.or_eq_true_iff.mp fields with parents | direct
  · exact (of_decide_eq_true parents).excludes rules (outer_hit known l) (outer_hit known r)
  exact (of_decide_eq_true direct).excludes rules l r

private theorem returnedPair (known : Known facts s) (pass : separated facts x y) :
    (split x y).holds s :=
  separate known (by simp [Roots.sound]) pass

private def Loan.apply (c : Loan) (old : List WindowFact) (call : Publication) (origins : Bool) :=
  match c with
  | .relay x own =>
    let y := lenders old own
    if separated old own.1 own.2 then [split x.1 x.2]
    else if unchangedPair call.writes y then [linked x y] else []
  | .child dst src => inherit old call origins src [dst]
  | .pair l r parent? => split l r :: parent?.elim [] (fun src => inherit old call origins src [l,r])

private theorem Loan.applied (known : Known row s) (valid : Publication.Valid call s t)
    (mem : loan ∈ call.loans) (hit : f ∈ loan.apply row call origins) : f.holds t := by
  have law := valid.held _ mem
  cases loan with
  | relay =>
    simp only [apply] at hit
    split at hit
    · cases List.mem_singleton.mp hit
      intro r pos u v
      obtain ⟨a,b⟩ := law r pos ⟨u,v⟩
      exact returnedPair known ‹_› r pos a b
    split at hit <;> try contradiction
    cases List.mem_singleton.mp hit
    exact fun r pos uv => (hit_same valid.same ‹_›).mpr (lenders_hit known (law r pos uv))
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
  | .step (.call name _ xs ws) yes no =>
    match p.findProc? name with
    | some q =>
      let loans := if q.decl.nativeLeaf.isSome then [] else (find q xs ws).map Grant.loan
      let total := yes == no && !loans.isEmpty && ws.isEmpty && q.decl.nativeLeaf.isNone && q.code.all (fun i => !(i matches .ret false))
      ⟨loans,replaced xs q.decl.args,total⟩
    | _ => ⟨[],xs,false⟩
  | _ => ⟨[],[],false⟩

/-- If both labels coincide but the callee can only return success,
    there is no refusal edge to cancel publication. -/
private theorem completed {find : Search p} (done : CallFrame.Action p policy grant op s ok t)
    (total : (returnedAt find (.step op yes no)).total) : ok = true := by
  unfold returnedAt at total
  split at total <;> try contradiction
  rename_i site
  cases site
  split at total <;> try contradiction
  rename_i q found
  simp only [Bool.and_eq_true,List.isEmpty_iff] at total
  obtain ⟨⟨⟨_,empty⟩,local_⟩,exits⟩ := total
  cases done with
  | refused possible => cases empty; cases possible
  | primitive raw => cases raw
  | scheduled raw => cases raw
  | native _ here leaf _ =>
    cases Option.some.inj (found.symm.trans here)
    rw [leaf] at local_; contradiction
  | call _ here _ exit =>
    cases Option.some.inj (found.symm.trans here)
    obtain ⟨bound,ret⟩ := Array.getElem?_eq_some_iff.mp exit
    have active := Array.all_eq_true.mp exits _ bound
    rw [ret] at active
    cases ok <;> first | rfl | contradiction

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
      Column.childKey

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
  simp only [Column.childKey,Slots.read_congr (same _ fits.2)] at read
  obtain ⟨parent,live,inside,_⟩ := held v read
  exact ⟨parent,live,touch.inside inside⟩

private def children (row : List WindowFact) (changed : List Nat) (a b : WindowSlot) : Option WindowPair := do
  return WindowPair.ordered (← survivor row changed a) (← survivor row changed b)

private theorem children_hit (h : Known row s) (same : ∀ i, untouched changed i → t[i]? = s[i]?)
    (pick : children row changed a b = some xy) (hit : xy.hit t r pos) : touches a s r pos ∧ touches b s r pos := by
  simp only [children,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at pick
  obtain ⟨_,u,_,v,rfl⟩ := pick
  obtain ⟨x,y⟩ := WindowPair.ordered_hit.mp hit
  exact ⟨survives h same u x,survives h same v y⟩

@[inline] private def retained (row : List WindowFact) (changed : List Nat) (f : WindowFact) : Option WindowFact :=
  match f with
  | .linked x y => if unchangedPair changed y then
      if unchangedPair changed x then some f else (children row changed x.1 x.2).map (.linked · y)
    else none
  | .column c => if untouched changed c.child && untouched changed c.slot then some f else none
  | .inside c => if untouched changed c.slot then
      if untouched changed c.child then some f
      else (survivor row changed c.childKey).map (fun dst => .inside (c.forChild dst))
    else none
  | .split a b =>
    if untouched changed a.slot && untouched changed b.slot then some f
    else if row.isEmpty then none else (children row changed a b).map fun k => .split k.1 k.2

private theorem retained_ok (h : Known row s) (same : ∀ i, untouched changed i → t[i]? = s[i]?)
    (initial : f.holds s) (hit : retained row changed f = some c) : c.holds t := by
  cases f <;> simp only [retained] at hit <;> split at hit <;> try contradiction
  case inside.isTrue live =>
    split at hit
    · rename_i child
      cases hit
      exact fun r pos x => (Column.same (same _ live)).mpr (initial r pos ((touches_same (same _ child)).mp x))
    obtain ⟨dst,chosen,rfl⟩ := Option.map_eq_some.mp hit
    intro r pos x
    exact (Column.same (same _ live)).mpr (initial r pos (survives h same chosen x))
  case linked.isTrue live =>
    split at hit
    · rename_i intact
      cases hit
      exact fun r pos uv => (hit_same same live).mpr (initial r pos ((hit_same same intact).mp uv))
    obtain ⟨dst,chosen,rfl⟩ := Option.map_eq_some.mp hit
    exact fun r pos uv => (hit_same same live).mpr (initial r pos (children_hit h same chosen uv))
  case column.isTrue both | split.isTrue both =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
    cases hit
    simpa only [holds,Column.Holds,touches,CallInventory.value_eq_join,same _ a,same _ b] using initial
  split at hit <;> try contradiction
  obtain ⟨dst,chosen,rfl⟩ := Option.map_eq_some.mp hit
  intro r pos x y
  obtain ⟨a,b⟩ := children_hit h same chosen ⟨x,y⟩
  exact initial r pos a b

/-- Keep the two lenders together across branches that exchange them. -/
private def linkedRoles (row live : List WindowFact) (x : WindowSlot) : List WindowFact :=
  let a := origin row x
  live.filterMap fun
    | .column d =>
      let y := d.childKey
      some (linked (WindowPair.ordered x y) (earlier row (WindowPair.ordered a (origin row y))))
    | _ => none

@[inline] private def assigned (q : CheckedProc) (origins : Bool) (fresh live : List WindowFact) :=
  match fresh with
  | [.column c] =>
    let row := WindowFact.column c :: live
    if origins && (q.decl.args[c.child]?).any (fun (a : Slot) => a.origins matches some (.alternatives ..))
    then linkedRoles row live c.childKey ++ row else row
  | _ => fresh ++ live

private theorem assigned_valid (known : Known (fresh ++ live) s) : Known (assigned q origins fresh live) s := by
  unfold assigned
  split <;> try exact known
  dsimp only
  split <;> try exact known
  intro f hit
  rcases List.mem_append.mp hit with pair | held
  · obtain ⟨field,_,found⟩ := List.mem_filterMap.mp pair
    cases field <;> try contradiction
    cases found
    intro r pos both
    obtain ⟨x,y⟩ := WindowPair.ordered_hit.mp both
    exact earlier_hit known (WindowPair.ordered_hit.mpr ⟨original known x,original known y⟩)
  exact known f held

@[inline] private def step (p : Checked) (q : CheckedProc) (call : Publication) (origins : Bool)
    (old : List WindowFact) (op : Op) (ok : Bool) :=
  let live := if old.isEmpty then [] else
    match clobbers call ok op with
    | none => []
    | some [] => old
    | some xs =>
      let fields := if hasColumn old then old else []
      old.filterMap (retained fields xs)
  let fresh := if ok || call.total then issued p q call origins old op else []
  assigned q origins fresh live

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
    (completed : (returnedAt find (.step op yes no)).total → ok = true)
    (write : ∀ row, Known row s → ok = true → ∀ c ∈ issued p q (returnedAt find (.step op yes no)) origins row op, c.holds t) :
    Edge find q origins pc s (if ok then yes else no) t := by
  intro before h
  refine ⟨_,List.mem_append_right _ (CallFrame.outcome site possible),?_⟩
  have at_ : (q.code.map (returnedAt find))[pc]! = returnedAt find (.step op yes no) := by
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,site]
  change Known (step p q _ _ before op ok) t
  rw [at_]
  unfold step
  apply assigned_valid
  intro c seen
  rcases List.mem_append.mp seen with fresh | retained
  · split at fresh <;> try contradiction
    exact write before h ((Bool.or_eq_true_iff.mp ‹_›).elim id completed) c fresh
  split at retained <;> try contradiction
  split at retained <;> try contradiction
  · rename_i untouched
    have unchanged : t = s := Array.ext_getElem? fun i => kept untouched (by simp)
    exact unchanged.symm ▸ h c retained
  · rename_i writes changed
    obtain ⟨_,old,hit⟩ := List.mem_filterMap.mp retained
    apply retained_ok _ (fun i h => kept changed (by simpa [untouched] using h)) (h _ old) hit
    split <;> first | exact h | simp [Known]

private theorem visit (find : Search p) (scope : Scoped p q) (h : Path p policy q initial pc s) :
    Analysis.Visit (Edge find q origins) initial pc s := by
  refine CallFrame.follow (fun q start i t => Scoped p q → Analysis.Visit (Edge find q origins) start i t)
    (fun _ _ _ => .entry) (fun site prior here => ?_) (fun _ site _ prior possible kept done here => ?_) h scope
  · exact (prior here).next (fun row known => ⟨row,by simp [links,edges,site],known⟩)
  apply (prior here).next
  apply edge site possible (fun writes intact => unchanged here site kept done writes intact) (completed done)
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

private def lender : WindowFact → WindowFact
  | .inside c => .inside {c with coordinate := .unknown}
  | f => f

private theorem lender_ok (h : holds f s) : holds (lender f) s := by
  cases f <;> try exact h
  intro r pos hit
  obtain ⟨parent,x,read,part,touch,_⟩ := h r pos hit
  exact ⟨parent,x,read,part,touch,_,True.intro,touch⟩

@[inline] private def present (row : List WindowFact) (f : WindowFact) :=
  match f with
  | .split l r => paired l r row
  | _ => row.contains f

private def sameLender (row : List WindowFact) (f : WindowFact) :=
  (f matches .inside _) && row.any (fun g => lender g == lender f)

/-- Across a branch, roles can be exchanged and a loan can come from
    different fields of the same lender. -/
private def merge (a b : List WindowFact) := a.filterMap fun f =>
  if present b f then some f
  else if sameLender b f then some (lender f)
  else none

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
    obtain ⟨f,_,found⟩ := List.mem_filterMap.mp member
    split at found
    · cases found
      cases fact with
      | split => exact h.pair ‹_›
      | column | inside | linked => exact h _ (List.contains_iff_mem.mp ‹_›)
    split at found <;> try contradiction
    rename_i agrees
    cases found
    obtain ⟨g,mem,eq⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp agrees).2
    exact beq_iff_eq.mp eq ▸ lender_ok (h _ mem)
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

private def direct (p : Checked) (q : CheckedProc) (xs : List Nat) (ws : List CallWindow)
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

private def named? (q : CheckedProc) (i : Nat) : Option Nat := do
  let name ← q.decl.args[i]?.bind (·.exactRoot?)
  q.decl.args.findIdx? (·.name == name)

/-- A checked lender supplies every byte occupied by the published result. -/
private structure Lender (p : Checked) (q : CheckedProc) (xs : List Nat) (ws : List CallWindow) (dst size : Nat) where
  input : InputRange
  supplies : ∀ {policy s args parents pc values region pos}, Windows xs ws →
    prepareCall s xs ws = .ok (some (args,parents)) →
    Path p policy q (entrySlots q args) pc values → q.code[pc]? = some (.ret true) →
    touches ⟨dst,size⟩ (restoreArgs (moveArgs s xs) xs (restoreParents parents values)) region pos →
    input.hit s region pos

private def Lender.read (p : Checked) (q : CheckedProc) (xs : List Nat) (ws : List CallWindow)
    (index dst n : Nat) : Option (Lender p q xs ws dst n) := do
  let i ← named? q index
  if ok : i < xs.length ∧ width p.records q.decl i = n ∧ LoanSplit.lent q xs ws i dst n then
    let j : Fin xs.length := ⟨i,ok.1⟩
    return ⟨⟨xs[j],n,Entry.window ws i,.unknown⟩,fun ready prep run exit hit =>
      InputRange.entered ready prep j (contained (LoanSplit.returned ok.2.2 prep ok.1 run exit) hit)⟩
  none

/-- Check each lender once for all pairs of published outputs. -/
private structure Output (p : Checked) (q : CheckedProc) (xs : List Nat) (ws : List CallWindow) where
  index : Nat
  slot : Nat
  size : Nat
  published : LoanSplit.output? xs ws index = some slot
  source : Option (Lender p q xs ws slot size)

@[inline] private def Output.formal (r : Output p q xs ws) : WindowSlot := ⟨r.index,r.size⟩
@[inline] private def Output.actual (r : Output p q xs ws) : WindowSlot := ⟨r.slot,r.size⟩

private theorem Output.delivered (r : Output p q xs ws) (prep : prepareCall s xs ws = .ok (some (args,parents)))
    (hit : touches r.actual (restoreArgs (moveArgs s xs) xs (restoreParents parents values)) region pos) :
    touches r.formal values region pos := by
  obtain ⟨v,read,covered⟩ := hit
  exact ⟨v,LoanSplit.published r.published prep read,covered⟩

private def Output.read (p : Checked) (q : CheckedProc) (xs : List Nat) (ws : List CallWindow)
    (i : Nat) : Option (Output p q xs ws) :=
  match hit : LoanSplit.output? xs ws i with
  | none => none
  | some slot =>
    let n := width p.records q.decl i
    some ⟨i,slot,n,hit,if ws.isEmpty then none else Lender.read p q xs ws i slot n⟩

private def lender? (q : CheckedProc) (xs : List Nat) (ws : List CallWindow) (key : WindowSlot) : Option InputRange :=
  if Schedule.descriptor q key.slot then xs[key.slot]?.map (fun i => ⟨i,key.size,Entry.window ws key.slot,.unknown⟩)
  else none

private theorem lent (source : lender? q xs ws key = some src) (ready : Windows xs ws)
    (scope : Scoped p q) (prep : prepareCall s xs ws = .ok (some (args,parents)))
    (body : Path p policy q (entrySlots q args) pc out) (touch : touches key out region pos) :
    src.hit s region pos := by
  unfold lender? at source
  split at source <;> try contradiction
  rename_i ok
  obtain ⟨i,read,rfl⟩ := Option.map_eq_some.mp source
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp read
  obtain ⟨_,_,safe,stable,here⟩ := scope
  obtain ⟨x,seen,within⟩ := (touches_same (body.descriptor safe stable here ok)).mp touch
  rw [entrySlots_value (by rw [prepare_size prep]; exact bound)] at seen
  exact InputRange.entered ready prep ⟨key.slot,bound⟩ ⟨x,seen,within⟩

/-- An annotation nominates the lender. Every successful return must
    retain its descriptor and enclose the result at the two byte strides. -/
private def Output.inherited {find : Search p} (r : Output p q xs ws) (ready : Windows xs ws)
    (table : Thunk (List (List WindowFact))) (solved : table.get = returns find q origins) :
    Option (Grant p q xs ws) := do
  let j ← named? q r.index
  let size := width p.records q.decl j
  let src ← (lender? q xs ws ⟨j,size⟩).attach
  if ok : src.val.aligned ∧ table.get.all (fun facts => origin facts r.formal == ⟨j,size⟩) then
    return ⟨.child r.actual src.val.key,by
      intro policy s args parents pc values scope prep body exit region pos hit
      have known := checked (origins := origins) (visit find scope body)
      rw [solved] at ok
      have touch := original known (r.delivered prep hit)
      have same : origin (row (solve find q origins) pc) r.formal = ⟨j,size⟩ :=
        beq_iff_eq.mp (atReturn ok.2 exit)
      rw [same] at touch
      exact (lent src.property ready scope prep body touch).touch ok.1⟩
  none

private def Output.relay {find : Search p} (l r : Output p q xs ws) (ready : Windows xs ws)
    (ends : List (List WindowFact))
    (solved : ends = returns find q origins) : Option (Grant p q xs ws) := do
  let xy := WindowPair.ordered l.formal r.formal
  let ab ← parents? (← ends.head?) xy
  let a ← (lender? q xs ws ab.1).attach
  let b ← (lender? q xs ws ab.2).attach
  if held : a.val.aligned ∧ b.val.aligned ∧ ends.all (·.contains (.linked xy ab)) then
    let loan := if a.val.apart b.val (fun _ _ => false) then Loan.pair l.actual r.actual none
      else Loan.relay (WindowPair.ordered l.actual r.actual) (WindowPair.ordered a.val.key b.val.key)
    return ⟨loan,by
      intro policy s args parents pc values scope prep body exit
      rw [solved] at held
      have mem : linked xy ab ∈ row (solve find q origins) pc :=
        List.contains_iff_mem.mp (atReturn held.2.2 exit)
      let out := restoreArgs (moveArgs s xs) xs (restoreParents parents values)
      have overlap {region pos} (u : touches l.actual out region pos) (v : touches r.actual out region pos) :
          a.val.hit s region pos ∧ b.val.hit s region pos := by
        have both : xy.hit values region pos :=
          WindowPair.ordered_hit.mpr ⟨l.delivered prep u,r.delivered prep v⟩
        obtain ⟨x,y⟩ := checked (visit find scope body) _ mem region pos both
        exact ⟨lent a.property ready scope prep body x,lent b.property ready scope prep body y⟩
      unfold loan
      split
      · rename_i apart
        refine ⟨?_,by simp⟩
        intro region pos u v
        obtain ⟨x,y⟩ := overlap u v
        exact apart.excludes (by simp [Roots.sound]) x y
      intro region pos both
      obtain ⟨u,v⟩ := WindowPair.ordered_hit.mp both
      obtain ⟨x,y⟩ := overlap u v
      exact WindowPair.ordered_hit.mpr ⟨x.touch held.1,y.touch held.2.1⟩⟩
  none

private def Output.apart (l r : Output p q xs ws) (ready : Windows xs ws) : Option (Grant p q xs ws) := do
  let x ← l.source
  let y ← r.source
  if yes : x.input.apart y.input (fun _ _ => false) then
    return ⟨.pair l.actual r.actual (some x.input.key),by
      intro policy s args parents pc values _ prep run exit
      refine ⟨fun region pos u v => yes.excludes (by simp [Roots.sound])
        (x.supplies ready prep run exit u) (y.supplies ready prep run exit v),?_⟩
      intro src eq region pos child
      cases eq
      rcases child with u | v
      · exact (x.supplies ready prep run exit u).touch yes.1
      · rcases yes.2.2 with ⟨same,width,_⟩ | ⟨_,never⟩ <;> try contradiction
        simp only [InputRange.key,same,width]
        exact (y.supplies ready prep run exit v).touch yes.2.1⟩
  none

/-- Use the call preflight or require a pair at every successful return. -/
private def grants (find : Search p) (origins : Bool) (outputs : List (Slot × Nat)) : Search p := fun q xs ws => Id.run do
  let table := deferredIndex fun _ => returns find q origins
  let rows := outputs.filterMap fun (_,i) => Output.read p q xs ws i
  let valid := decide (Windows xs ws)
  let issued : List (Grant p q xs ws) := rows.flatMap fun l => rows.filterMap fun r => do
    guard (l.index < r.index)
    if ok : valid then
      if let some issued := l.apart r (of_decide_eq_true ok) then return issued
    if pass : table.get.all (fun facts => separated facts l.formal r.formal) then
      return ⟨.pair l.actual r.actual none,fun scope prep body exit =>
        ⟨fun region pos x y => returnedPair (checked (visit find scope body)) (atReturn pass exit) region pos
          (l.delivered prep x) (r.delivered prep y),by simp⟩⟩
    if origins then
      if ok : valid then l.relay r (of_decide_eq_true ok) table.get (find := find) (origins := origins) rfl else none
    else none
  unless origins do return issued
  let held := issued.flatMap fun g => match g.loan with
    | .pair l r (some _) => [l.slot,r.slot]
    | _ => []
  return issued ++ rows.filterMap fun r =>
    if held.contains r.slot then none else
      if ok : valid then r.inherited (of_decide_eq_true ok) table (find := find) (origins := origins) rfl else none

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
    let counts := deferredIndex fun _ => uses p parent needed
    fun q xs ws => Id.run do
      let outputs := LoanSplit.outputs q.decl Ty.isWindow
      let outputs := if outputs.tail.tail.isEmpty then outputs
        else outputs.filter fun (_,i) => xs[i]?.any (fun slot => counts.get.getD slot 0 > 1)
      if (if origins then outputs.isEmpty else outputs.tail.isEmpty) || ancestors.contains q.decl.name then return []
      if let [l,r] := outputs then
        if let some issued := direct p q xs ws l r then return [issued]
      let follow := origins || outputs.any (fun (out,_) => out.origins matches some (.alternatives ..))
      return grants (descend p follow (q.decl.name :: ancestors) k q outputs) follow outputs q xs ws

private def search (p : Checked) (q : CheckedProc) (origins : Bool) := descend p origins [] p.procs.length q []

/-- All dispatches in one procedure can share the same checked rows. -/
def rows (p : Checked) (q : CheckedProc) (origins := false) : Rows := deferredIndex fun _ => solve (search p q origins) q origins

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
