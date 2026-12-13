-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Borrow
import Vive.Core.Reference.Library.WordMap.Remove.Model
import Vive.Core.Reference.Library.WordMap.Remove.Close.Kernel

/-! Follow the selected deletion adapters through lookup, taking one
    resident, and closing the resulting vacancy before repacking the owner. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Remove

open Adapter
variable {words : Bool}

structure Sample (found : Bool) extends Borrow.Request where
  value : UInt64
  lookup : table.get key = if found then some value else none

def Sample.of (r : Borrow.Request) : Sample (r.table.get r.key).isSome :=
  ⟨r,(r.table.get r.key).getD 0,by cases r.table.get r.key <;> rfl⟩

def Sample.pos (x : Sample s) := x.table.cursor x.key
def Sample.item (x : Sample s) := Pair.mk x.key x.value
def Sample.taken (x : Sample s) := x.table.put x.pos none
def Sample.repaired (x : Sample s) := erased x.table x.pos

theorem Sample.hit (x : Sample true) : x.table.at? x.pos = some x.item := by
  rw [pos,x.valid.terminal,x.lookup]; rfl

inductive Mark where | key | value | hash | mask | pos | next
  deriving DecidableEq
inductive Store where | before | taken | repaired | value
  deriving DecidableEq
abbrev Part := Payload Mark Store
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Store

def values (words : Bool) (x : Sample s) : Env Mark Store where
  scalar
    | .key => x.key | .value => x.value
    | .hash => digest x.key | .mask => mask x.table.width
    | .pos => x.pos.toUInt64 | .next => x.repaired.hole.toUInt64
  object
    | .before => x.table.storage (x.contents words)
    | .taken => x.taken.storage (x.contents words)
    | .repaired => x.repaired.table.storage (x.contents words)
    | .value => (x.contents words) x.item
  policy := x.policy
  memory _ := x.mem
  units := x.table.width
abbrev env (words : Bool) (x : Sample s) := (values words x).structured

def reg (v : Mark) : Slot := .word (.ref v)
def lit (n : UInt64) : Slot := .word (.lit n)
def field (r : Mark) : Part := .word (.ref r)
def owner (storage : Store) : Part := .tuple [.atom storage,field .mask]
def map (found : Bool) : Slot := .object (owner (if found then .repaired else .before))
def payload (words : Bool) : Part := if words then field .value else .atom .value
def bucket (words : Bool) : Part := .tuple [field .hash,field .key,payload words]

theorem physical (x : Sample s) : (env words x).value (map s) = some ((result x.table x.key).owner (x.contents words)) := by
  have w := (guarantee x.valid x.key).width
  unfold Table.owner
  rw [w,result,x.lookup]
  cases s <;> rfl

def keyRef : Slot := .object (.ref (field .key))

private def probe (words : Bool) : Lookup Mark Store := ⟨.before,.mask,.key,.hash,.pos,payload words⟩

private theorem resident (x : Sample s) : (probe words).Describes (env words x) s := by
  refine ⟨x.table,x.key,(x.contents words),x.valid,x.table.depth_le _,rfl,?_,?_⟩
  · rw [x.lookup]; cases s <;> rfl
  · unfold Candidate.result
    rw [x.lookup];cases words <;> cases s <;> rfl

private def hole : Frame := #[.object (.atom .taken),reg .mask,reg .pos]
private def complete : Frame := #[.object (.atom .repaired),reg .mask,reg .next]

private theorem close_input (x : Sample true) : (env words x).slots hole = Close.args (x.contents words) x.taken x.pos := by
  unfold Close.args
  rw [show x.taken.width = x.table.width from Table.put_width ..]; rfl

private theorem close_output (x : Sample true) : (env words x).slots complete = Close.result (x.contents words) x.repaired := by
  unfold Close.result Close.args
  rw [show x.repaired.table.width = x.table.width from (corrected x.valid x.hit).layout]; rfl

private def close (c : Close.Certificate p proc) : Summary (env words (s := true)) p (entry (env words) proc hole) m :=
  ⟨true,complete,m,⟨1,20⟩,false,fun x => by
    obtain ⟨b,chain⟩ := start x.valid x.hit
    have done := c.repairs (read := (x.contents words)) (policy := x.policy) (m := x.mem) chain
    rw [Table.put_width,Nat.add_comm] at done
    simp only [entry,close_input,close_output]
    exact done,by intro h; contradiction⟩

private def worker? [DecidableEq Instr] (p : Checked) (found : Bool) : Summarize (env words (s := found)) p :=
  fun proc args m => do
    if hit : found = true then
      if h : args = hole then return hit ▸ h ▸ close (← Close.certify? p proc)
    (probe words).worker? p resident proc args m

private theorem take {f : Frame} (x : Sample true) (a : f.object? store = some (.atom .before)) (j : f.number? i = some (.ref .pos)) :
    runOp policy ((env words x).slots f) mem (.stake store i dst) =
      .ok ⟨true,(env words x).slots ((f.set! store (.object (.atom .taken))).set! dst (.object (bucket words))),mem⟩ := by
  have live : liveAt ((env words x).slots f) store = .ok (x.table.storage (x.contents words)) := (env words x).held a
  have pos : readArg ((env words x).slots f) i = .ok x.pos.toUInt64 := (env words x).arg j
  rw [Table.take live pos (x.valid.cursor_fit x.key) x.hit,Env.put,Env.put];cases words <;> rfl

def reader [DecidableEq Instr] (p : Checked) (words s : Bool) : Reader (env words (s := s)) p where
  worker := worker? p s
  primitive op f m := match op with
    | .stake a i b =>
      if h : s = true ∧ f.object? a = some (.atom .before) ∧ f.number? i = some (.ref .pos) then
        let out := (f.set! a (.object (.atom .taken))).set! b (.object (bucket words))
        some ⟨true,out,m,fun x => by obtain ⟨rfl,store,pos⟩ := h; exact take x store pos⟩
      else none
    | op => structured? (values words) op f m

end Remove

end Vive.Core.Reference.Library.WordMap
