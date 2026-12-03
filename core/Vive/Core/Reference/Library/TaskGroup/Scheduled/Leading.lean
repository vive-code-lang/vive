-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Lock

/-! Find the first successful acquisition inside a checked
    lock call. Failed polls preserve its operands. The
    returned descriptor determines the payload and the
    method's public result when it contains one value. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Interleaving.CallTree (Eval Observe Selection)
open Interleaving.Hosted (Driver)
open Dialogue (Exchange)
variable {d : Driver σ}

open Provider (Execution)
open SharedCell (full handle acquired)
open SharedCell.Edit (Endpoint)
variable {key_ : UInt64}

def Malformed (d : Driver σ) (id_ : UInt64) :=
  ∃ m h out k, oracle d (.external take_.symbol) (take_.raw id_ (.word 0) false) m h out k ∧
    out.ok ∧ readFull out.slots[2]! = none

private theorem appended (run_ : Execution p policy (port d) f stack m xs stop mem ys) : ∃ tail, ys = xs ++ tail := by
  induction run_ with
  | stop last => cases last <;> first | exact ⟨[],(List.append_nil _).symm⟩ | rename_i h; cases h
  | next head _ ih =>
    cases head with
    | ordinary _ => exact ih
    | foreign call_ =>
      cases call_ with | dispatch _ _ _ _ reply =>
      obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := reply
      obtain ⟨_,rfl⟩ := ih
      exact ⟨_,List.append_assoc ..⟩

private theorem unpack (h : out.slots[2]! = some (full v)) : take_.filled out := by
  intro i loc _
  cases loc
  exact ⟨v,h⟩

theorem leading (f : Endpoint p dst take_) (r : Selection p f.name)
    (pub : Provider.Supplies p (oracle d) Dialogue.Published)
    (actual : run d p policy f.proc #[some (handle key_),none,none] log tag slots) :
    (Malformed d key_ ∧ ∃ xs, log = .malformed key_ :: xs) ∨
    ∃ v, Loaded d key_ v ∧ tag = true ∧ Prefix (acquired key_ v) slots ∧ log = [.acquired key_ v] := by
  let c := f.binding.body
  let input := take_.raw key_ (.word 0) false
  have posted {m h out k} (sent : port d (.external take_.symbol) input m h out k) :
      Dialogue.Published c.callee.decl input out.ok out.slots :=
    publication pub _ _ _ c.found c.external_ _ _ _ _ _ sent
  have retry : ∀ m h out k, port d (.external take_.symbol) input m h out k →
      take_.retry → out.ok = false → out.slots = input := by
    intro _ _ _ _ sent _ no
    have layout := SharedCell.responds f.binding.profile (posted sent) (fun _ _ yes => by rw [no] at yes; cases yes)
    unfold SharedCell.Operation.responds at layout
    rw [no] at layout
    exact layout
  have raw := r.replay f.found (by simp [f.ordinary]) quiet actual {}
  obtain ⟨_,out,mid,t,⟨_,_,tail⟩,use_⟩ := c.receipt (id := key_) (item := .word 0) retry ⟨_,raw,rfl⟩
  obtain ⟨_,sent⟩ := attempted t
  obtain ⟨⟨_,_,response,_,reply,rfl⟩,letters⟩ := real sent
  have ok := t.terminal rfl
  change mid = (if _ then [takeMark key_ _] else []) at letters
  rw [if_pos ok] at letters
  change mid = [takeMark key_ response.slots[2]!] at letters
  cases decoded : readFull response.slots[2]! with
  | none =>
    obtain ⟨xs,ev⟩ := appended tail
    refine .inl ⟨⟨_,_,_,_,reply,ok,decoded⟩,xs,?_⟩
    simp [letters,takeMark,decoded] at ev
    exact ev
  | some v =>
    have got := readFull_sound decoded
    have valid := SharedCell.responds f.binding.profile (posted sent) (unpack got)
    obtain ⟨see,_,done_⟩ := use_ valid
    have item := SharedCell.received_eq (op := take_) (before := .word 0) rfl ok got
    rw [item,ok,←f.binding.body.arity true] at see
    obtain ⟨rfl,prefix_⟩ := visible_prefix (expected := acquired key_ v) see
    refine .inr ⟨v,⟨_,_,_,_,reply,ok,item⟩,rfl,prefix_,?_⟩
    rw [done_,letters,takeMark,decoded]; rfl

end Vive.Core.Reference.Library.TaskGroup.Scheduled
