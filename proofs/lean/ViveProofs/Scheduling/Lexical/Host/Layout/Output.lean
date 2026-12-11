-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Layout.Signature

namespace ViveProofs.Scheduling.Lexical.Host.Layout
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open ViveProofs.HostEntry (Reported Status resultValues)

private theorem read (ss : List Slot) (names : List String) (enc : Encoding) (ws : Packet)
    (abi : ss.map Slot.live = List.replicate n true ++ List.replicate names.length false)
    (dest : (ss.filter (!·.live)).map (fun a => (a.name,d.liveOnExit true a)) = destinations enc base j names)
    (ready : ∀ k < names.length, Encoding.restored (enc.position true base (base+(j+k))) ws slots[i+n+k]?) :
    readFields d slots i ss = .ok (outputs enc base ws j names) := by
  induction ss generalizing i n names j with
  | nil => cases names <;> first | rfl | cases dest
  | cons s ss ih =>
    cases n with
    | succ n =>
      obtain ⟨live,abi⟩ := List.cons.inj abi
      simp [live] at dest
      have next := ih (i := i+1) names abi dest (by
        intro k h
        simpa [Nat.add_assoc,Nat.add_comm 1] using ready k h)
      simpa [readFields,live,vacantParams] using next
    | zero =>
      cases names with
      | nil => cases abi
      | cons label names =>
        obtain ⟨vacant,abi⟩ := List.cons.inj abi
        simp only [List.filter_cons,vacant,Bool.not_false,↓reduceIte,List.map_cons,destinations,
          List.cons.injEq,Prod.mk.injEq] at dest
        obtain ⟨⟨lbl,vis⟩,tail⟩ := dest
        have next := ih (i := i+1) (n := 0) names abi tail (by
          intro k h
          simpa [Nat.add_assoc,Nat.add_comm 1] using ready (k+1) (by simp [h]))
        have loc := ready 0 (by simp)
        cases pos : enc.position true base (base+j)
        · simpa [readFields,outputs,vacantParams,vacant,vis,pos] using next
        · simp only [Nat.add_zero,pos,Encoding.restored] at loc
          obtain ⟨w,source,h⟩ := loc
          have value : readScalar slots i = .ok w := by
            simp [readScalar,ObjectCodec.raw?,liveAt,h,bind,pure,Except.bind,Except.pure]
          simp [readFields,vacantParams,bind,pure,Except.bind,Except.pure] at next
          simp [readFields,outputs,vacantParams,vacant,vis,pos,source,value,lbl,next,bind,pure,Except.bind,Except.pure]

theorem ready {s : Signature} (abi : ABI q i k) (out : s.encoding.exposed i k answer slots)
    (ok : agrees s q.decl) (pub : s.encoding.flag answer) :
    resultValues q.decl slots = .ok (outputs s.encoding s.inputs (answer.getD []) 0 s.names) := by
  have len : k = s.names.length := abi.width.symm.trans (width ok)
  subst k
  have base : s.inputs = i := Nat.add_right_cancel (ok.1.symm.trans abi.arity)
  apply read _ _ _ _ abi ok.2
  intro j h
  simpa [pub,base] using Encoding.cell out h

private theorem status_iff {s : Signature} (abi : ABI q i k) (out : s.encoding.exposed i k answer slots)
    (ok : agrees s q.decl) :
    Status q.decl (.returned (s.encoding.flag answer) slots) flag fields fault ↔
      flag = s.encoding.flag answer ∧
        fields = (if s.encoding.flag answer then outputs s.encoding s.inputs (answer.getD []) 0 s.names else []) ∧ fault = none := by
  cases pub : s.encoding.flag answer
  · constructor
    · intro h; cases h; simp
    · rintro ⟨rfl,rfl,rfl⟩; exact .refusal
  · have emit := ready abi out ok pub
    constructor
    · intro h; cases h with
      | success actual => exact ⟨rfl,Except.ok.inj (actual.symm.trans emit),rfl⟩
    · rintro ⟨rfl,rfl,rfl⟩; exact .success emit

theorem reported_iff {s : Signature} (abi : ABI q i k) (out : s.encoding.exposed i k answer slots)
    (ok : agrees s q.decl) :
    Reported g q.decl (.returned (s.encoding.flag answer) slots) m r bs ↔ (r,bs) = report s answer m g.byteData.size := by
  constructor
  · rintro ⟨h,a,b,c,e,rfl⟩
    obtain ⟨flag,words,fault⟩ := (status_iff abi out ok).mp h
    cases r; simp_all [report]
  · intro eq
    cases eq
    exact ⟨(status_iff abi out ok).mpr ⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

end ViveProofs.Scheduling.Lexical.Host.Layout
