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

protected def Rule.edges (r : Rule) (p : CheckedProc) (pc : Nat) (f : Facts) :=
  match p.code[pc]? with
  | some (.jump dst) => [(dst,f)]
  | some (.step op yes no) => [(yes,r.transfer op true f),(no,r.transfer op false f)]
  | _ => []

structure Certificate (proc : CheckedProc) where
  rule : Rule
  distinct : [rule.view,rule.index,rule.limit,rule.room].Nodup
  table : Array (Option Facts)
  closed : Optimize.forward proc.code.size {} join (rule.edges proc) = some table

protected def Certificate.admits (c : Certificate proc) (pc view index width : Nat) :=
  view == c.rule.view && index == c.rule.index && (c.table[pc]?).join.any fun f =>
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

def analyze (p : CheckedProc) : Plan p := Id.run do
  let mut uses := #[]
  let mut subs : Std.HashMap Nat (List (Nat × Nat)) := {}
  let mut lengths : Std.HashSet (Nat × Nat) := {}
  let mut tests : Std.HashSet (Nat × Nat) := {}
  for pc in [:p.code.size] do
    let ins := p.code[pc]!
    if let some (view,i,w) := access ins then uses := uses.push (pc,view,i,w)
    match ins with
    | .step (.bin .sub rem (.reg n) (.reg i)) .. =>
      subs := subs.insert i ((rem,n) :: subs.getD i [])
    | .step (.len n view) .. => lengths := lengths.insert (n,view)
    | .step (.cmp .le (.lit k) (.reg rem)) .. | .step (.cmp .lt (.reg rem) (.lit k)) .. =>
      tests := tests.insert (rem,k.toNat)
    | _ => pure ()
  if uses.isEmpty || subs.isEmpty || tests.isEmpty then return []
  let mut rules : List Rule := []
  for (_,view,i,width) in uses do
    if width > 1 then
      for (rem,n) in subs.getD i [] do
        if lengths.contains (n,view) && tests.contains (rem,width) then
          rules := rules.insert ⟨view,i,n,rem,width⟩
  return rules.filterMap fun r => do
    if h : [r.view,r.index,r.limit,r.room].Nodup then
      match closed : Optimize.forward p.code.size {} join (r.edges p) with
      | some table =>
        let c : Certificate p := ⟨r,h,table,closed⟩
        guard <| uses.any fun (pc,v,i,w) => c.admits pc v i w
        return c
      | none => none
    else none

end Vive.Values.Remaining
