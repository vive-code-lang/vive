-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Write.Read
import Vive.Core.Reference.Library.Adapter.Projection

/-! Interning a key is a copy-or-insert with the live count as the proposal. -/
namespace Vive.Core.Reference.Library.WordMap.Intern
open Adapter Write
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

def numbering (r : Request K) := r.read=wordValue ∧ r.value=r.table.len.toUInt64

private theorem representation (w : UInt64) : Snapshot.Represents (some .word) (.word w) := by
  have fits := w.toNat_lt_size
  change w.toNat < 2^64 at fits
  refine ⟨w.toNat,?_,?_⟩
  · change 0 ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ 2^64-1
    omega
  · change Value.word w=.word (intWord w.toNat)
    congr 1
    apply UInt64.toNat_inj.mp
    have := intWord_mod w.toNat
    omega

private def layout : Adapter.Layout :=
  ⟨[.input 0,.input 1,.vacant],.tag (.output 3) 0,[.output 0,.vacant,.output 4],[.output 0,.output 1,.vacant]⟩

def spec := layout.spec (fun x : Subtype (numbering (K:=K)) => Write.spec .copyOrInsert x.val)

private abbrev Numbered (s : Case) := {x : Write.Sample s K // numbering x.r}
private abbrev world (s : Case) (x : Numbered (K:=K) s) := Write.env x.val

private def numbers (s : Case) : Snapshot.Resident (some .word) (world (K:=K) s) :=
  ⟨fun v => v==.proposal || v==.resident,fun x v use_ => by
    rcases Bool.or_eq_true_iff.mp use_ with proposal | resident
    · cases eq_of_beq proposal
      change Snapshot.Represents _ (x.val.r.read x.val.r.item)
      rw [x.property.1]
      exact representation _
    · cases eq_of_beq resident
      change Snapshot.Represents _ (x.val.r.resident)
      rw [Borrow.Request.resident,x.property.1]
      exact representation _⟩

private def count? (s : Case) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (world (K:=K) s) op f m) := match op with
  | .slen n i =>
    if h : f.object? i=some (.ref (.atom .original)) then
      some ⟨true,f.set! n (store .proposal),m,fun x => by
        let e := world s x
        have src : liveAt (e.slots f) i=.ok (.reference (x.val.r.table.storage x.val.r.read)) := e.held h
        have value : e.value (store .proposal)=word x.val.r.table.len.toUInt64 := by
          change some (x.val.r.read x.val.r.item)=_
          rw [x.property.1,wordValue,Request.item,x.property.2]
        change runOp e.policy (e.slots f) (e.memory m) _=.ok ⟨true,e.slots _,e.memory m⟩
        simp only [runOp,readIndexed,src,Env.put,value,bind,Except.bind,pure,Except.pure]
        rfl⟩
    else none
  | _ => none

def certify? [Home.Select K] [QueryKey.Reader K] [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Implementation (spec (K:=K)) p q) :=
  let paths := (Write.paths (K:=K) p .copyOrInsert).restrict numbering
  let c := Snapshot.family paths numbers
  let read (s) : Reader (c.world s) p :=
    let base : Reader (world (K:=K) s) p := c.reader s
    {base with primitive:=fun op f m => count? (K:=K) s op f m <|> base.primitive op f m}
  {c with reader:=read}.project? layout q

end Vive.Core.Reference.Library.WordMap.Intern
