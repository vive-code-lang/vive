import Vive.Core.RangeFacts
import Vive.Analysis.Distance

/-! Facts and certificates for accesses guarded by a remaining-length test. -/
namespace Vive.Core.Remaining

open Vive.Analysis (Distance)

structure Rule where
  view : Nat
  index : Nat
  limit : Nat
  room : Nat
  deriving DecidableEq, Hashable, Inhabited

structure Facts where
  cap : Bool := false
  room : Bool := false
  distance : Distance := .unknown
  deriving DecidableEq, Inhabited

protected def join (x y : Facts) : Facts :=
  ⟨x.cap && y.cap, x.room && y.room, x.distance.join y.distance⟩

protected def Rule.cursor (r : Rule) : Range.Rule := ⟨r.view,r.index,r.limit⟩
protected def Rule.margin (r : Rule) : Range.Rule := ⟨r.view,r.room,r.limit⟩

protected def preserve (f : Facts) (i rem : Range.Effect) : Facts :=
  let stable := i.sameIndex && i.sameLimit
  let kept := if stable then f.distance else .unknown
  ⟨i.measured || (i.sameLength && i.sameLimit && f.cap), stable && rem.sameIndex && f.room,
   kept⟩

protected inductive Action (r : Rule) : Op → Bool → Type where
  | zero (ok) : Remaining.Action r (.set r.index (.lit 0)) ok
  | difference (ok) : Remaining.Action r (.bin .sub r.room (.reg r.limit) (.reg r.index)) ok
  | bump (k ok) : Remaining.Action r (.bin .add r.index (.reg r.index) (.lit k)) ok
  | literalLeft (cmp k ok) : Remaining.Action r (.cmp cmp (.lit k) (.reg r.room)) ok
  | literalRight (cmp k ok) : Remaining.Action r (.cmp cmp (.reg r.room) (.lit k)) ok
  | cursorLeft (cmp ok) : Remaining.Action r (.cmp cmp (.reg r.index) (.reg r.limit)) ok
  | cursorRight (cmp ok) : Remaining.Action r (.cmp cmp (.reg r.limit) (.reg r.index)) ok
  | keep {op ok} : Remaining.Action r op ok

open Vive.Core.Remaining (Action join preserve)

protected def Rule.action (r : Rule) : (op : Op) → (ok : Bool) → Action r op ok
  | .set d (.lit 0), ok => if h : d = r.index then h ▸ Action.zero ok else .keep
  | .bin .sub d (.reg n) (.reg i), ok =>
    if h : d = r.room ∧ n = r.limit ∧ i = r.index then by rcases h with ⟨rfl,rfl,rfl⟩; exact .difference ok else .keep
  | .bin .add d (.reg i) (.lit k), ok =>
    if h : d = r.index ∧ i = r.index then by rcases h with ⟨rfl,hs⟩; subst i; exact .bump k ok else .keep
  | .cmp cmp (.lit k) (.reg rem), ok =>
    if h : rem = r.room then h ▸ Action.literalLeft cmp k ok else .keep
  | .cmp cmp (.reg rem) (.lit k), ok =>
    if h : rem = r.room then h ▸ Action.literalRight cmp k ok else .keep
  | .cmp cmp (.reg i) (.reg n), ok =>
    if h : i = r.index ∧ n = r.limit then by rcases h with ⟨rfl,rfl⟩; exact .cursorLeft cmp ok
    else if h : i = r.limit ∧ n = r.index then by rcases h with ⟨rfl,rfl⟩; exact .cursorRight cmp ok
    else .keep
  | _, _ => .keep

def Facts.observe (base f : Facts) (minimum : Nat) : Facts :=
  if f.room then {base with distance := base.distance.strengthen minimum} else base

protected def Action.apply (r : Rule) (base f : Facts) {op ok} : Action r op ok → Facts
  | .zero _ => {base with distance := base.distance.strengthen 0}
  | .difference _ => {base with room := f.distance.admits 0}
  | .bump k _ => {base with distance := f.distance.consume k.toNat}
  | .literalLeft cmp k ok => base.observe f ((cmp.edge ok).flip.lowerBound k.toNat)
  | .literalRight cmp k ok => base.observe f ((cmp.edge ok).lowerBound k.toNat)
  | .cursorLeft cmp ok => {base with distance := base.distance.assume (cmp.edge ok)}
  | .cursorRight cmp ok => {base with distance := base.distance.assume (cmp.edge ok).flip}
  | .keep => base

protected def Rule.transfer (r : Rule) (op : Op) (ok : Bool) (f : Facts) : Facts :=
  (r.action op ok).apply r (preserve f (r.cursor.effect ok op) (r.margin.effect ok op)) f

/-- Scalar upper bounds relative to this rule's view. Copies and unsigned
    comparison edges can carry a measured extent to a different loop limit. -/
protected def keptBounds (view : Nat) (bounds : List Nat) (ok : Bool) (op : Op) : List Nat :=
  match Range.writtenSlots ok op with
  | some changed => if view ∈ changed then [] else bounds.filter (!changed.contains ·)
  | none => []

open Vive.Core.Remaining (keptBounds)

protected def inherit (bounds kept : List Nat) (rel : IR.WordRelation) (a b : Nat) : List Nat :=
  if rel.impliesLE && bounds.contains b then kept.insert a else kept

protected def boundedAfter (view : Nat) (bounds : List Nat) (ok : Bool) (op : Op) : List Nat :=
  let kept := keptBounds view bounds ok op
  match op with
  | .len d src => if src == view && d != view then kept.insert d else kept
  | .set d (.reg src) => if d != view && bounds.contains src then kept.insert d else kept
  | .cmp cmp (.reg a) (.reg b) =>
    let rel := cmp.edge ok
    Remaining.inherit bounds (Remaining.inherit bounds kept rel a b) rel.flip b a
  | _ => kept

protected def zeroAssigned (index : Nat) : Op → Bool
  | .set d (.lit w) => d == index && w == 0
  | _ => false

open Vive.Core.Remaining (zeroAssigned)

protected def Rule.zeroAfter (r : Rule) (zero ok : Bool) (op : Op) :=
  zeroAssigned r.index op || (r.cursor.effect ok op).sameIndex && zero

structure Observations where
  remaining : Facts := {}
  bounded : List Nat := []
  cursorZero : Bool := false
  deriving DecidableEq, Inhabited

protected def intersect (x y : Observations) : Observations :=
  ⟨join x.remaining y.remaining, x.bounded.filter y.bounded.contains, x.cursorZero && y.cursorZero⟩

open Vive.Core.Remaining (intersect boundedAfter)

protected def Rule.refresh (r : Rule) (f : Observations) : Facts :=
  { f.remaining with cap := f.remaining.cap || f.bounded.contains r.limit,
                     distance := if f.cursorZero then f.remaining.distance.strengthen 0 else f.remaining.distance }

protected def Rule.normalize (r : Rule) (f : Observations) : Observations :=
  { f with remaining := r.refresh f }

private structure Transfer (r : Rule) where
  op : Op
  ok : Bool
  action : Action r op ok
  index : Range.Effect
  margin : Range.Effect
  zero : Bool

private def Rule.compile (r : Rule) (op : Op) (ok : Bool) : Transfer r :=
  ⟨op,ok,r.action op ok,r.cursor.effect ok op,r.margin.effect ok op,zeroAssigned r.index op⟩

private def Transfer.apply {r : Rule} (t : Transfer r) (f : Observations) :=
  let facts := r.refresh f
  r.normalize ⟨t.action.apply r (preserve facts t.index t.margin) facts,
    boundedAfter r.view f.bounded t.ok t.op, t.zero || t.index.sameIndex && f.cursorZero⟩

protected def Rule.advance (r : Rule) (op : Op) (ok : Bool) (f : Observations) :=
  (r.compile op ok).apply f

protected def Rule.edges (r : Rule) (p : CheckedProc) (pc : Nat) (f : Observations) :=
  match p.code[pc]? with
  | some (.jump dst) => [(dst,f)]
  | some (.step op yes no) => [(yes,r.advance op true f),(no,r.advance op false f)]
  | _ => []

/-- Compile each edge's operand roles and cursor effects once for the worklist
    and its independent closure check. The table keeps the original checked PCs. -/
private def Rule.project (r : Rule) (p : CheckedProc) : Array (List (Nat × (Observations → Observations))) :=
  p.code.map fun ins => match ins with
    | .jump dst => [(dst,id)]
    | .step op yes no => [(yes,(r.compile op true).apply),(no,(r.compile op false).apply)]
    | _ => []

private def propagate (graph : Array (List (Nat × (Observations → Observations)))) (pc : Nat) (f : Observations) :=
  (graph[pc]?.getD []).map fun (dst,update) => (dst,update f)

protected def Rule.solve (r : Rule) (p : CheckedProc) :=
  Analysis.forward p.code.size {} intersect (propagate (r.project p))

theorem Rule.solve_eq (r : Rule) (p : CheckedProc) :
    r.solve p = Analysis.forward p.code.size {} intersect (r.edges p) := by
  have same : propagate (r.project p) = r.edges p := by
    funext pc f
    cases h : p.code[pc]? with
    | none => simp [propagate,Rule.project,Rule.edges,Rule.advance,Array.getElem?_map,h]
    | some ins => cases ins <;> simp [propagate,Rule.project,Rule.edges,Rule.advance,Array.getElem?_map,h]
  simp [Rule.solve,same]

structure Certificate (proc : CheckedProc) where
  rule : Rule
  distinct : [rule.view,rule.index,rule.limit,rule.room].Nodup
  table : Array (Option Observations)
  closed : rule.solve proc = some table

protected def Certificate.admits (c : Certificate proc) (pc view index width : Nat) :=
  view == c.rule.view && index == c.rule.index && (c.table[pc]?).join.any fun observations =>
    let f := c.rule.refresh observations
    f.cap && f.distance.admits width

abbrev Plan (proc : CheckedProc) := List (Certificate proc)

def Plan.admits (p : Plan proc) (pc view : Nat) (idx : Arg) (width : Nat) :=
  match idx with
  | .reg i => p.any fun c => c.admits pc view i width
  | _ => false

end Vive.Core.Remaining
