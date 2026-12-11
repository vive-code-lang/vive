-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry.Outputs
import Vive.Compiler.Correspondence.Lexical.Borrowed.Prepared

namespace ViveProofs.Scheduling.Lexical.Host
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (Packet emitted ABI)
open ViveProofs.HostEntry (Reported Status resultValues)

/-- Names accompanying the lexical packet, in formal order. Only
    the positions in the declared success exit are observable. -/
def labels (d : Proc) (params : List Slot) (values : Packet) : List (String × UInt64) :=
  (((params.filter (!·.live)).zip values).filter (fun (s,_) => d.liveOnExit true s)).map
    fun (s,value) => (s.name,value)

def readFields (d : Proc) (slots : Slots) (index : Nat) (params : List Slot) : Result (List (String × UInt64)) :=
  ((vacantParams (params.zipIdx index)).filter (fun (s,_) => d.liveOnExit true s)).mapM
    fun (s,i) => do return (s.name,← readScalar slots i)

private theorem read_labels (ss : List Slot) {ws : Packet}
    (abi : ss.map Slot.live = List.replicate n true ++ List.replicate ws.length false)
    (ready : ∀ j, (h : j < ws.length) → slots[index+n+j]? = some (some (.word ws[j]))) :
    readFields d slots index ss = .ok (labels d ss ws) := by
  induction ss generalizing n index ws with
  | nil => rfl
  | cons s ss ih =>
    cases n with
    | succ n =>
      obtain ⟨live,abi⟩ := List.cons.inj abi
      have next := ih (index := index+1) abi (by
        intro j h
        simpa [Nat.add_assoc,Nat.add_comm 1] using ready j h)
      simpa [readFields,labels,live,vacantParams] using next
    | zero =>
      cases ws with
      | nil => cases abi
      | cons w ws =>
        obtain ⟨vacant,abi⟩ := List.cons.inj abi
        have next := ih (index := index+1) (n := 0) abi (by
          intro j h
          simpa [Nat.add_assoc,Nat.add_comm 1] using ready (j+1) (by simp [h]))
        have h : slots[index]? = some (some (.word w)) := ready 0 (by simp)
        have value : readScalar slots index = .ok w := by
          simp [readScalar,ObjectCodec.raw?,liveAt,h,bind,pure,Except.bind,Except.pure]
        cases emit : d.liveOnExit true s
        · simpa [readFields,labels,vacantParams,vacant,emit] using next
        · simp [readFields,labels,vacantParams,bind,pure,Except.bind,Except.pure] at next
          simp [readFields,labels,vacantParams,vacant,emit,value,next,bind,pure,Except.bind,Except.pure]

theorem resultValues_eq (abi : ABI q n count) (out : emitted n count (some ws) slots) :
    resultValues q.decl slots = .ok (labels q.decl q.decl.args ws) := by
  have width := out.1 ws rfl
  subst count
  apply read_labels q.decl.args abi
  intro j h
  simpa [h] using out.2 j h

/-- The public report is calculated from the lexical answer and
    its final store. Refusal publishes the updated bytes too. -/
def report (d : Proc) (literalCount : Nat) (answer : Option Packet) (m : Memory) : RunReport × Array ByteArray :=
  (⟨answer.isSome,labels d d.args (answer.getD []),m.attempts,m.owners,m.released,m.held,none⟩,
    m.regions.drop literalCount)

private theorem status_iff (abi : ABI q n width) (out : emitted n width answer slots) :
    Status q.decl (.returned answer.isSome slots) ok words fault ↔
      ok = answer.isSome ∧ words = labels q.decl q.decl.args (answer.getD []) ∧ fault = none := by
  cases answer with
  | none =>
    simp [labels]
    constructor
    · intro h; cases h; simp
    · rintro ⟨rfl,rfl,rfl⟩; exact .refusal
  | some ws =>
    have ready := resultValues_eq abi out
    constructor
    · intro h; cases h with
      | success actual => exact ⟨rfl,Except.ok.inj (actual.symm.trans ready),rfl⟩
    · rintro ⟨rfl,rfl,rfl⟩; exact .success ready

theorem reported_iff (abi : ABI q n width) (out : emitted n width answer slots) :
    Reported g q.decl (.returned answer.isSome slots) m r bs ↔ (r,bs) = report q.decl g.byteData.size answer m := by
  constructor
  · rintro ⟨h,a,b,c,e,rfl⟩
    obtain ⟨ok,words,fault⟩ := (status_iff abi out).mp h
    cases r; simp_all [report]
  · intro eq
    cases eq
    exact ⟨(status_iff abi out).mpr ⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

end ViveProofs.Scheduling.Lexical.Host
