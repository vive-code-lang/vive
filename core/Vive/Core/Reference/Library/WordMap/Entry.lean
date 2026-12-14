-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Remove.Read
import Vive.Core.Reference.Library.WordMap.Write.Read

/-! Entry selection ends just after taking a hit. Removing through that
    ticket resumes the same probe-chain repair as direct removal. -/
namespace Vive.Core.Reference.Library.WordMap.Entry
open Adapter
open Remove (Mark Part Frame field keyRef)
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

def ticket (t : Table K) (query : K) (hit : Bool) (read : Pair K → Value := wordValue) : Value :=
  let key := QueryKey.selected t query
  let i := t.cursor key
  let row := if hit then (t.put i none).storage read else t.storage read
  .record [.record [row,.word (mask t.width)],.word i.toUInt64,.word (KeyForm.hash key),KeyForm.stored (if hit then key else query)]

inductive Mode where | existing | offer
def spec (k : Mode) (words : Bool) (x : Borrow.Request K) : Call :=
  let give (args out : Slots) (ok : Bool) (m : Memory) : Call := ⟨args,x.mem,x.policy,x.bound,ok,out,m⟩
  let held (hit : Bool) := ticket x.table x.query hit (x.contents words)
  match k with
  | .existing =>
    let query := some (Value.reference (KeyForm.stored x.query))
    let args := #[some (x.table.owner (x.contents words)),query,none,none]
    match x.table.get x.key with
    | some v => give args #[none,query,some (held true),some ((x.contents words) ⟨x.key,v⟩)] true x.mem
    | none => give args args false x.mem
  | .offer =>
    let result := match x.table.get x.key with
      | some v => Value.record [.word 0,held true,(x.contents words) ⟨x.key,v⟩]
      | none => Value.record [.word 1,held false]
    give #[some (x.table.owner (x.contents words)),some (KeyForm.stored x.query),none] #[none,none,some result] true
      (if (x.table.get x.key).isSome then release (KeyForm.stored x.query) x.mem else x.mem)

private def mark (hit : Bool) : Part :=
  .tuple [Remove.owner (if hit then .taken else .before),field .pos,field .hash,.atom (if hit then .key else .query)]
private def pat (k : Mode) (words b : Bool) : Pattern Mark Part :=
  match k with
  | .existing =>
    let args : Frame := #[Remove.map false,keyRef,.vacant,.vacant]
    ⟨args,b,if b then #[.vacant,keyRef,.object (mark true),(Remove.payload words).symbol] else args,0⟩
  | .offer =>
    let result : Part := if b then .tuple [.word (.lit 0),mark true,Remove.payload words] else .tuple [.word (.lit 1),mark false]
    ⟨#[Remove.map false,.object (.atom .query),.vacant],true,#[.vacant,.vacant,.object result],if b then 2 else 0⟩
def paths [QueryKey.Reader K] [Home.Select K] [DecidableEq Instr] (k : Mode) (words : Bool) (p : Checked) : Family (spec (K:=K) k words) Bool Mark Part p where
  all := [false,true]
  covers := by decide
  input := fun b => Remove.Sample b K
  request _ x := x.toRequest
  complete x := ⟨_,Remove.Sample.of x,rfl⟩
  world _ := Remove.env words
  pattern := pat k words
  meaning b x := by simp only [spec,x.lookup];cases words <;> cases k <;> cases b <;> rfl
  reader := Remove.reader p words
def certify? [QueryKey.Reader K] [Home.Select K] [DecidableEq Instr] (k : Mode) (words : Bool) (p : Checked) (q : CheckedProc) := (paths (K:=K) k words p).certify? q

def remove (x : Remove.Sample true K) : Call :=
  ⟨#[some (ticket x.table x.query true x.read),none,none],x.mem,x.policy,x.bound,true,
    #[none,some ((Remove.result x.table x.key).owner x.read),some (KeyForm.stored x.key)],x.mem⟩
def remove? [QueryKey.Reader K] [Home.Select K] [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation (remove (K:=K)) p q) := do
  let c ← (Remove.reader (K:=K) p false true).check q #[.object (mark true),.vacant,.vacant]
    #[.vacant,Remove.map true,.object (.atom .key)] true
  return ⟨c.cost,fun x => by
    unfold remove
    have same : (Remove.env false x).value (Remove.map true) = some ((Remove.result x.table x.key).owner x.read) := Remove.physical x
    rw [←same]
    exact c.executes x⟩
end Vive.Core.Reference.Library.WordMap.Entry

namespace Vive.Core.Reference.Library.WordMap.Entry.Insert
open Adapter
open Write (Case Mark Part Sample)
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

abbrev Absent (K : Type := UInt64) [KeyForm K] [DecidableEq K] [QueryKey K] := {r : Write.Request K // r.table.get r.key=none}
def spec (x : Absent K) : Call :=
  let r := x.val
  let a := #[some (ticket r.table r.query false r.read),some (r.proposal .insert),none]
  let b := if r.allocation.ok then #[none,none,some ((r.final .insert).owner r.read)] else a
  ⟨a,r.mem,r.policy,r.units,r.allocation.ok,b,r.allocation.mem⟩

private abbrev Path := {s : Case // s≠.hit}
private def all : List Path := [⟨.free,by decide⟩,⟨.exhausted,by decide⟩,⟨.denied,by decide⟩,⟨.grown,by decide⟩]
private theorem covers (s : Path) : s∈all := by
  rcases s with ⟨k,h⟩;cases k <;> simp [all]
  exact h rfl
private def absent (k : Path) (x : Sample k.val K) : Absent K := ⟨x.r,x.miss k.property⟩
private theorem complete (r : Absent K) : ∃ k x, absent k x=r := by
  obtain ⟨s,x,e⟩ := Write.Sample.covers r.val
  have h : s≠.hit := by
    intro hit
    have eq := x.found
    simp [e,Write.Request.found,r.property,hit] at eq
  exact ⟨⟨s,h⟩,x,Subtype.ext e⟩

private def bank (store : Write.State) (mask_ : Mark) : Part := .tuple [.atom store,.word (.ref mask_)]
private def held (store : Write.State) (mask_ : Mark) : Write.Slot :=
  .object (.tuple [bank store mask_,.word (.ref .pos),.word (.ref .hash),.atom .query])
private def input := #[held .original .mask,Write.store .proposal,.vacant]
private def out (s : Case) : Write.Frame :=
  if s.ok then #[.vacant,.vacant,.object (bank .written (Write.mark s))]
  else #[held (Write.ready s) (Write.mark s),Write.store .proposal,.vacant]
private def pattern (k : Path) : Pattern Mark Part := ⟨input,k.val.ok,out k.val,Write.mem k.val⟩

private theorem metadata (x : Sample s K) :
    (Write.env .insert x).scalar (Write.mark s)=mask x.r.next.width ∧
    (Write.env .insert x).memory (Write.mem s)=x.r.allocation.mem := by
  unfold Write.mark Write.mem
  cases h : s.moves
  · obtain ⟨a,m⟩ := x.stayed h
    rw [a,m];exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

private theorem output (k : Path) (x : Sample k.val K) :
    (Write.env .insert x).slots (out k.val)=(spec (absent k x)).out := by
  have meta := (metadata x).1
  simp only [out,spec,absent,x.ok]
  cases h : k.val.ok
  · have same : x.r.next=x.r.table := Rehash.unchanged (x.ok.trans h)
    have eq : (Write.env .insert x).value (held (Write.ready k.val) (Write.mark k.val))=
        some (ticket x.r.table x.r.query false x.r.read) := by
      change some (Value.record [.record [(Write.env .insert x).object (.atom (Write.ready k.val)),.word ((Write.env .insert x).scalar (Write.mark k.val))],
        .word (x.r.table.cursor x.r.key).toUInt64,.word (KeyForm.hash x.r.key),KeyForm.stored x.r.query]) = _
      rw [Write.current x,meta,same];rfl
    rw [←eq];rfl
  · have wrote : x.r.writes .insert := by
      simp [Write.Request.writes,Write.Request.found,x.miss k.property,x.ok,h]
    have final : x.r.final .insert=x.r.written := by simp [Write.Request.final,wrote]
    have eq : (Write.env .insert x).value (.object (bank .written (Write.mark k.val)))=some ((x.r.final .insert).owner x.r.read) := by
      change some (Value.record [x.r.written.storage x.r.read,.word ((Write.env .insert x).scalar (Write.mark k.val))]) = _
      rw [Table.owner,x.r.final_width,meta,final];rfl
    rw [←eq];rfl

def paths [QueryKey.Reader K] [Home.Select K] [DecidableEq Instr] (p : Checked) : Family (spec (K:=K)) Path Mark Part p where
  all := all
  covers := covers
  input s := Sample s.val K
  request := absent
  complete := complete
  world _ := Write.env .insert
  pattern := pattern
  meaning k x := by
    simp only [pattern,Pattern.eval,output,(metadata x).2,←x.ok]
    rfl
  reader s := (Write.paths (K:=K) p .insert).reader s.val
def certify? [QueryKey.Reader K] [Home.Select K] [DecidableEq Instr] (p : Checked) (q : CheckedProc) := (paths (K:=K) p).certify? q
end Vive.Core.Reference.Library.WordMap.Entry.Insert
