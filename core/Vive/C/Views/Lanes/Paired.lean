-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Lanes.Shape

/-! A capped batch accumulates two one-bit predicates. Each predicate
    may take a different path through the scalar worker. -/
namespace Vive.C.Views.Lanes
open Scalar (Place Expr)

private def bytesAt (bindings : List (String × UInt8)) : Scalar.Lookup
  | .outer (.name k) => (bindings.lookup k).map fun x => ⟨octet,some x.toNat,false⟩
  | _ => none

def Counts.bits (c : Counts) (x : UInt8) : Option (UInt8 × UInt8) := do
  let vars ← c.bindings.foldlM (fun old (k,e) => do
    let v ← e.eval (bytesAt old)
    return (k,(octet.convert v.val).toNat.toUInt8) :: old) [("lv0",x)]
  return (← vars.lookup c.a.term,← vars.lookup c.b.term)

namespace Paired
inductive Phase where
  | enter | read | flag (second : Bool) | sum (second : Bool) | step | done
  deriving DecidableEq, Repr

abbrev Bits := UInt8 × UInt8
def side (flags : Bits) (second : Bool) := if second then flags.2 else flags.1
def arm (c : Counts) (second : Bool) := if second then c.b else c.a
def next (second : Bool) := if second then Phase.step else Phase.flag true
abbrev lone (p : Plan) (e : Expr) := ∀ o ∈ Scalar.Scoped.references e, o = .outer p.last
abbrev update (t : Track) := Expr.binary .add (word t.total) (word t.value)

inductive Action (p : Plan) (c : Counts) (x : UInt8) (flags : Bits) : Phase → Block → Phase → String → Prop where
  | jump : Action p c x flags k (.jump l) k l
  | below : Action p c x flags .enter (.branch (less p) y n) .read y
  | sample (ok : loads p check t) : Action p c x flags .read (.byte check t) (.flag false) t.success
  | branch (reads : lone p e) (dir : test (sensor p.last x) e = some yes) :
      Action p c x flags (.flag b) (.branch e y n) (.flag b) (if yes then y else n)
  | flag (reads : lone p e) (got : value (sensor p.last x) e = some (side flags b).toUInt64) :
      Action p c x flags (.flag b) (.assign (arm c b).value e l) (.sum b) l
  | sum : Action p c x flags (.sum b) (.assign (arm c b).total (update (arm c b)) l) (next b) l
  | advance (unit : p.range.advances e) : Action p c x flags .step (.assign p.range.cursor e l) .done l

private def pick (p : Plan) (c : Counts) (x : UInt8) (flags : Bits) (status : Phase) (block : Block) :
    Option {t : Phase × String // Action p c x flags status block t.1 t.2} :=
  match status,block with
  | k,.jump l => some ⟨(k,l),.jump⟩
  | .enter,.branch e y _ => if ok : e = less p then some ⟨(.read,y),ok.symm ▸ .below⟩ else none
  | .read,.byte check t =>
    if ok : loads p check t then some ⟨(.flag false,t.success),.sample ok⟩ else none
  | .flag b,.branch e y n =>
    if reads : lone p e then do
      let ⟨yes,dir⟩ ← (test (sensor p.last x) e).attach
      return ⟨(.flag b,if yes then y else n),.branch reads dir⟩
    else none
  | .flag b,.assign dst e l =>
    if h : dst = (arm c b).value ∧ lone p e ∧ value (sensor p.last x) e = some (side flags b).toUInt64 then
      some ⟨(.sum b,l),h.1.symm ▸ .flag h.2.1 h.2.2⟩ else none
  | .sum b,.assign dst e l =>
    if h : dst = (arm c b).total ∧ e = update (arm c b) then
      some ⟨(next b,l),h.1.symm ▸ h.2.symm ▸ .sum⟩ else none
  | .step,.assign dst e l =>
    if h : dst = p.range.cursor ∧ p.range.advances e then
      some ⟨(.done,l),h.1.symm ▸ .advance h.2⟩ else none
  | _,_ => none

def cycle (w : Worker) (p : Plan) (c : Counts) (x : UInt8) (flags : Bits) :=
  route w (pick p c x flags) (p.fallback,.done) p.fallback .enter w.blocks.length
inductive Role where
  | cursor | sample | flag (second : Bool) | total (second : Bool)
  deriving DecidableEq, Repr

abbrev registers : List Role := [.cursor,.sample,.flag false,.flag true,.total false,.total true]

def Role.place (p : Plan) (c : Counts) : Role → Place
  | .cursor => p.range.cursor
  | .sample => p.last
  | .flag b => (arm c b).value
  | .total b => (arm c b).total

abbrev slots (w : Worker) (p : Plan) (c : Counts) (src : Nat) (pos : Role → Nat) :=
  ∀ j ∈ registers, word? w.vars (j.place p c) = some (pos j) ∧ p.range.limit.away w.vars (pos j) ∧
    src ≠ pos j ∧ ∀ k ∈ registers, pos j = pos k → j = k

structure Layout (w : Worker) (p : Plan) (c : Counts) where
  src : Nat
  pos : Role → Nat
  view : view? w.vars p.range.source = some src
  bound : slots w p c src pos

abbrev Row := UInt8 × Bits

def cost (w : Worker) (p : Plan) (c : Counts) (row : Row) :=
  ((cycle w p c row.1 row.2).map Subtype.val).getD 0

def good (w : Worker) (p : Plan) (c : Counts) (x : UInt8) :=
  (c.bits x).any fun flags => flags.1.toNat ≤ 1 && flags.2.toNat ≤ 1 && (cycle w p c x flags).isSome

structure Shape (w : Worker) (p : Plan) (c : Counts) extends Layout w p c where
  limit : 0 < c.cap ∧ c.cap < 2^32
  verified : bytes.all (good w p c)

def read (w : Worker) (p : Plan) (c : Counts) : Option (Shape w p c) := do
  let ⟨src,found⟩ ← (view? w.vars p.range.source).attach
  let pos := fun j : Role => (word? w.vars (j.place p c)).getD 0
  if ok : slots w p c src pos ∧ (0 < c.cap ∧ c.cap < 2^32) ∧ bytes.all (good w p c) then
    return ⟨⟨src,pos,found,ok.1⟩,ok.2.1,ok.2.2⟩
  none

def sample (c : Counts) (x : UInt8) : Option Row := (c.bits x).map (x,·)
def column (b : Bool) (rows : List Row) := rows.map fun row => side row.2 b

def add (vars : Vars) (s : Slots) (total : Place) (part_ : UInt64) : Option Slots := do
  let old ← value (lookup vars s) (word total)
  putWord vars s total (old+part_)

/-- Publish both partial counts after the sampled byte and last flags. -/
def commit (vars : Vars) (p : Plan) (c : Counts) (s : Slots) (next_ : UInt64)
    (last : Row) (left right : UInt64) : Option Slots := do
  let s ← putWord vars s p.last last.1.toUInt64
  let s ← putWord vars s c.a.value last.2.1.toUInt64
  let s ← putWord vars s c.b.value last.2.2.toUInt64
  let s ← add vars s c.a.total left
  let s ← add vars s c.b.total right
  putWord vars s p.range.cursor next_

def iterate (w : Worker) (p : Plan) (c : Counts) (data : Descriptor) (heap : Heap)
    (s : Slots) (i : UInt64) (n : Nat) : Option (Nat × Slots) := do
  if n == 0 then return (0,s)
  let batch := min n c.cap
  if _pos : 0 < batch then
    let rows ← (← samples data heap i batch).mapM (sample c)
    let left ← Method.add32.subtotal (column false rows)
    let right ← Method.add32.subtotal (column true rows)
    let j := i + batch.toUInt64
    let out ← commit w.vars p c s j (← rows.getLast?) left right
    let (ticks,after_) ← iterate w p c data heap out j (n-batch)
    return ((rows.map (cost w p c)).sum + ticks,after_)
  none
termination_by n
decreasing_by simp_wf; omega

def run (w : Worker) (p : Plan) (c : Counts) (s : Slots) (heap : Heap) : Option (Nat × Slots) := do
  let idx ← value (lookup w.vars s) (word p.range.cursor)
  let hi ← value (lookup w.vars s) p.range.limit.expr
  if p.range.test idx hi then
    let data ← getView w.vars s p.range.source
    let count := p.range.count idx hi data.len
    iterate w p c data heap s idx count.toNat
  else return (0,s)

end Paired

def Plan.replay (p : Plan) (w : Worker) (s : Slots) (heap : Heap) : Option (Nat × Slots) :=
  match p.counts with
  | none => (p.run w.vars s heap).map fun r => (if r.1 == 0 then 0 else r.1*cost w p,r.2)
  | some c => Paired.run w p c s heap

end Vive.C.Views.Lanes
