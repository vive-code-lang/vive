import Vive.Values.RangeFacts

/-! Select byte accesses bounded by a checked remaining-length test.
    Facts intersect at joins, including ordinary refusals and loop backedges. -/
namespace Vive.Values.Remaining

structure Rule where
  view : Nat
  index : Nat
  limit : Nat
  room : Nat
  width : Nat
  deriving DecidableEq, Inhabited

structure Facts where
  cap : Bool := false
  ordered : Bool := false
  room : Bool := false
  wide : Bool := false
  one : Bool := false
  deriving DecidableEq, Inhabited

protected def join (x y : Facts) : Facts :=
  ⟨x.cap && y.cap, x.ordered && y.ordered, x.room && y.room, x.wide && y.wide, x.one && y.one⟩

protected def Rule.cursor (r : Rule) : Range.Rule := ⟨r.view,r.index,r.limit⟩
protected def Rule.margin (r : Rule) : Range.Rule := ⟨r.view,r.room,r.limit⟩

protected def preserve (f : Facts) (i rem : Range.Effect) : Facts :=
  let stable := i.sameIndex && i.sameLimit
  ⟨i.measured || (i.sameLength && i.sameLimit && f.cap), stable && f.ordered,
   stable && rem.sameIndex && f.room, stable && f.wide, i.compared || (stable && f.one)⟩

protected inductive Action (r : Rule) : Op → Bool → Type where
  | zero (ok) : Remaining.Action r (.set r.index (.lit 0)) ok
  | difference (ok) : Remaining.Action r (.bin .sub r.room (.reg r.limit) (.reg r.index)) ok
  | bump (k ok) : Remaining.Action r (.bin .add r.index (.reg r.index) (.lit k)) ok
  | atLeast (k) (width : k.toNat = r.width) : Remaining.Action r (.cmp .le (.lit k) (.reg r.room)) true
  | notBelow (k) (width : k.toNat = r.width) : Remaining.Action r (.cmp .lt (.reg r.room) (.lit k)) false
  | unequal : Remaining.Action r (.cmp .eq (.reg r.index) (.reg r.limit)) false
  | ordered : Remaining.Action r (.cmp .le (.reg r.index) (.reg r.limit)) true
  | keep {op ok} : Remaining.Action r op ok

open Vive.Values.Remaining (Action join preserve)

protected def Rule.action (r : Rule) : (op : Op) → (ok : Bool) → Action r op ok
  | .set d (.lit 0), ok => if h : d = r.index then h ▸ Action.zero ok else .keep
  | .bin .sub d (.reg n) (.reg i), ok =>
    if h : d = r.room ∧ n = r.limit ∧ i = r.index then by rcases h with ⟨rfl,rfl,rfl⟩; exact .difference ok else .keep
  | .bin .add d (.reg i) (.lit k), ok =>
    if h : d = r.index ∧ i = r.index then by rcases h with ⟨rfl,hs⟩; subst i; exact .bump k ok else .keep
  | .cmp .le (.lit k) (.reg rem), true =>
    if h : k.toNat = r.width ∧ rem = r.room then by rcases h with ⟨hw,rfl⟩; exact .atLeast k hw else .keep
  | .cmp .lt (.reg rem) (.lit k), false =>
    if h : k.toNat = r.width ∧ rem = r.room then by rcases h with ⟨hw,rfl⟩; exact .notBelow k hw else .keep
  | .cmp .eq (.reg i) (.reg n), false =>
    if h : i = r.index ∧ n = r.limit then by rcases h with ⟨rfl,rfl⟩; exact .unequal else .keep
  | .cmp .le (.reg i) (.reg n), true =>
    if h : i = r.index ∧ n = r.limit then by rcases h with ⟨rfl,rfl⟩; exact .ordered else .keep
  | _, _ => .keep

protected def Action.apply (r : Rule) (base f : Facts) {op ok} : Action r op ok → Facts
  | .zero _ | .ordered => {base with ordered := true}
  | .difference _ => {base with room := f.ordered}
  | .bump k _ => {base with ordered := (k.toNat == r.width && f.wide) || (k == 1 && f.one)}
  | .atLeast .. | .notBelow .. => {base with wide := base.wide || f.room}
  | .unequal => {base with one := base.one || f.ordered}
  | .keep => base

protected def Rule.transfer (r : Rule) (op : Op) (ok : Bool) (f : Facts) : Facts :=
  (r.action op ok).apply r (preserve f (r.cursor.effect ok op) (r.margin.effect ok op)) f

/-- Scalar upper bounds relative to this rule's view. Copies and unsigned
    comparison edges can carry a measured extent to a different loop limit. -/
protected def keptBounds (view : Nat) (bounds : List Nat) (ok : Bool) (op : Op) : List Nat :=
  match Range.writtenSlots ok op with
  | some changed => if view ∈ changed then [] else bounds.filter (!changed.contains ·)
  | none => []

open Vive.Values.Remaining (keptBounds)

protected def boundedAfter (view : Nat) (bounds : List Nat) (ok : Bool) (op : Op) : List Nat :=
  let kept := keptBounds view bounds ok op
  match op with
  | .len d src => if src == view && d != view then kept.insert d else kept
  | .set d (.reg src) => if d != view && bounds.contains src then kept.insert d else kept
  | .cmp .lt (.reg a) (.reg b) =>
    if ok then (if bounds.contains b then kept.insert a else kept)
    else (if bounds.contains a then kept.insert b else kept)
  | _ => kept

protected def zeroAssigned (index : Nat) : Op → Bool
  | .set d (.lit w) => d == index && w == 0
  | _ => false

open Vive.Values.Remaining (zeroAssigned)

protected def Rule.zeroAfter (r : Rule) (zero ok : Bool) (op : Op) :=
  zeroAssigned r.index op || (r.cursor.effect ok op).sameIndex && zero

structure Observations where
  remaining : Facts := {}
  bounded : List Nat := []
  cursorZero : Bool := false
  deriving DecidableEq, Inhabited

protected def intersect (x y : Observations) : Observations :=
  ⟨join x.remaining y.remaining, x.bounded.filter y.bounded.contains, x.cursorZero && y.cursorZero⟩

open Vive.Values.Remaining (intersect boundedAfter)

protected def Rule.refresh (r : Rule) (f : Observations) : Facts :=
  { f.remaining with cap := f.remaining.cap || f.bounded.contains r.limit,
                     ordered := f.remaining.ordered || f.cursorZero }

protected def Rule.normalize (r : Rule) (f : Observations) : Observations :=
  { f with remaining := r.refresh f }

protected def Rule.advance (r : Rule) (op : Op) (ok : Bool) (f : Observations) : Observations :=
  r.normalize ⟨r.transfer op ok (r.refresh f), boundedAfter r.view f.bounded ok op,r.zeroAfter f.cursorZero ok op⟩

protected def Rule.edges (r : Rule) (p : CheckedProc) (pc : Nat) (f : Observations) :=
  match p.code[pc]? with
  | some (.jump dst) => [(dst,f)]
  | some (.step op yes no) => [(yes,r.advance op true f),(no,r.advance op false f)]
  | _ => []

structure Certificate (proc : CheckedProc) where
  rule : Rule
  distinct : [rule.view,rule.index,rule.limit,rule.room].Nodup
  table : Array (Option Observations)
  closed : Optimize.forward proc.code.size {} intersect (rule.edges proc) = some table

protected def Certificate.admits (c : Certificate proc) (pc view index width : Nat) :=
  view == c.rule.view && index == c.rule.index && (c.table[pc]?).join.any fun observations =>
    let f := c.rule.refresh observations
    f.cap && ((width == c.rule.width && f.wide) || (width == 1 && f.one))

abbrev Plan (proc : CheckedProc) := List (Certificate proc)

def Plan.admits (p : Plan proc) (pc view : Nat) (idx : Arg) (width : Nat) :=
  match idx with
  | .reg i => p.any fun c => c.admits pc view i width
  | _ => false

private def access : Instr → Option (Nat × Nat × Nat)
  | .step (.byteLoad _ view (.reg i) layout) .. | .step (.byteStore view (.reg i) _ layout) .. =>
    some (view,i,layout.bytes)
  | _ => none

/-- Discovery ignores control flow and invalidation. Every supported way to
    inherit a measured bound adds an edge; only the certificate can admit use. -/
private def reachableLimits (links : Std.HashMap Nat (List Nat)) (seeds : List Nat)
    (slots : Nat) : Std.HashSet Nat := Id.run do
  let mut reached : Std.HashSet Nat := {}
  let mut pending := []
  for seed in seeds do
    unless reached.contains seed do
      reached := reached.insert seed
      pending := seed :: pending
  -- Checked registers are slots, and each enters the worklist only once.
  for _ in [:slots] do
    let next :: rest := pending | break
    pending := rest
    for dest in links.getD next [] do
      unless reached.contains dest do
        reached := reached.insert dest
        pending := dest :: pending
  return reached

def analyze (p : CheckedProc) : Plan p := Id.run do
  unless p.code.any (fun ins => (access ins).any fun (_, _, width) => 1 < width) do return []
  let mut uses := #[]
  let mut subs : Std.HashMap Nat (List (Nat × Nat)) := {}
  let mut measured : Std.HashMap Nat (List Nat) := {}
  let mut links : Std.HashMap Nat (List Nat) := {}
  let mut tests : Std.HashSet (Nat × Nat) := {}
  for pc in [:p.code.size] do
    let ins := p.code[pc]!
    if let some (view,i,w) := access ins then uses := uses.push (pc,view,i,w)
    match ins with
    | .step (.bin .sub rem (.reg n) (.reg i)) .. =>
      subs := subs.insert i ((rem,n) :: subs.getD i [])
    | .step (.len n view) .. => measured := measured.alter view fun prev => n :: prev.getD []
    | .step (.set dst (.reg src)) .. => links := links.alter src fun prev => dst :: prev.getD []
    | .step (.cmp .lt (.reg a) (.reg b)) .. =>
      links := links.alter a fun prev => b :: prev.getD []
      links := links.alter b fun prev => a :: prev.getD []
    | .step (.cmp .le (.lit k) (.reg rem)) .. | .step (.cmp .lt (.reg rem) (.lit k)) .. =>
      tests := tests.insert (rem,k.toNat)
    | _ => pure ()
  if uses.isEmpty || subs.isEmpty || tests.isEmpty then return []
  let mut limits : Std.HashMap Nat (Std.HashSet Nat) := {}
  for (_,view,_,width) in uses do
    if width > 1 && !limits.contains view then
      limits := limits.insert view (reachableLimits links (measured.getD view []) p.decl.slots.length)
  let mut rules : List Rule := []
  for (_,view,i,width) in uses do
    if width > 1 then
      for (rem,n) in subs.getD i [] do
        if (limits[view]?).any (·.contains n) && tests.contains (rem,width) then
          rules := rules.insert ⟨view,i,n,rem,width⟩
  return rules.filterMap fun r => do
    if h : [r.view,r.index,r.limit,r.room].Nodup then
      match closed : Optimize.forward p.code.size {} intersect (r.edges p) with
      | some table =>
        let c : Certificate p := ⟨r,h,table,closed⟩
        guard <| uses.any fun (pc,v,i,w) => c.admits pc v i w
        return c
      | none => none
    else none

end Vive.Values.Remaining
