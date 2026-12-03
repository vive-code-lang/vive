-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Workers.Ready
import ViveProofs.Renderer.Words.Formula

/-! Definite initialization for unsigned word expressions and tests. -/

namespace ViveProofs.Renderer.Words
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open Renderer.Workers
open ScalarC.Workers (WordRule Formula WordArg)
variable {q : CheckedProc} {w : Worker} {addr : Address} {store : Store} {slots : Slots}
variable {graph : Checked} {root : String} {notes : Typing.Notes} {dst pc yes no : Nat}
variable {x y : Arg} {f : Formula} {held : Typing.Frame} {g : Typing.Env}

theorem word_read (live : Aligned w addr store slots) (typed : WordArg w x)
    (ready : ∀ i, x = .reg i → i < slots.size → Present slots i) : ∃ v, readArg slots x = .ok v := by
  cases x with
  | lit n => exact ⟨n,rfl⟩
  | reg i =>
    obtain ⟨_,found,ty⟩ := Option.map_eq_some'.mp typed
    obtain ⟨n,ok,_⟩ := live.word found ty (ready _ rfl (live.bound found))
    exact ⟨n,ok⟩

def ids : Arg → List Nat
  | .lit _ => []
  | .reg i => [i]

abbrev Uses (held : Typing.Frame) (x y : Arg) := ∀ i ∈ ids y ++ ids x, Typing.Holds held i true

theorem pair_reads (lhs : WordArg w x) (rhs : WordArg w y) (both : Uses held x y)
    (ready : Supplied held slots) (live : Aligned w addr store slots) :
    ∃ a b, readArg slots x = .ok a ∧ readArg slots y = .ok b := by
  obtain ⟨a,l⟩ := word_read live lhs (fun i h => ready i (both i (by simp [ids,h])))
  obtain ⟨b,r⟩ := word_read live rhs (fun i h => ready i (both i (by simp [ids,h])))
  exact ⟨a,b,l,r⟩

theorem formula_reads (types : f.typed w) (reads : Typing.Reads g held (f.source dst))
    (ready : Supplied held slots) (live : Aligned w addr store slots) :
    ∃ n, value slots f = .ok n := by
  cases f with
  | word x =>
    exact word_read live (types x (.head _)) (by rintro i rfl; exact ready i (reads.1 i (.head _)))
  | zeros side x =>
    obtain ⟨a,got⟩ := word_read live (types x (.head _)) (by rintro i rfl; exact ready i (reads.1 i (.head _)))
    exact ⟨side.count a,by simp [value,got,bind,Except.bind,pure,Except.pure]⟩
  | binary op x y =>
    have both : Uses held x y := by cases x <;> cases y <;> exact reads.1
    obtain ⟨a,b,left,right⟩ := pair_reads (types x (.head _)) (types y (.tail _ (.head _))) both ready live
    exact ⟨op.eval a b,by simp [value,left,right,bind,Except.bind,pure,Except.pure]⟩
  | select op x y t n =>
    have allReads : ∀ i ∈ ids n ++ ids t ++ ids y ++ ids x, Typing.Holds held i true := by
      cases x <;> cases y <;> cases t <;> cases n <;> exact reads.1
    have xy : Uses held x y := fun i hit => allReads i (by simpa only [List.append_assoc] using List.mem_append_right (ids n ++ ids t) hit)
    have tn : Uses held t n := fun i hit => allReads i (List.mem_append_left _ (List.mem_append_left _ hit))
    obtain ⟨a,b,hx,hy⟩ := pair_reads (types x (by simp [Formula.args])) (types y (by simp [Formula.args])) xy ready live
    obtain ⟨u,v,ht,hn⟩ := pair_reads (types t (by simp [Formula.args])) (types n (by simp [Formula.args])) tn ready live
    exact ⟨if op.eval a b then u else v,by simp [value,hx,hy,ht,hn,bind,Except.bind,pure,Except.pure]⟩

theorem retire_formula : Typing.retire g held (f.source dst) = held := by cases f <;> rfl

private theorem supplies_formula (h : Supplied held slots) :
    Supplied (Typing.result g (Typing.retire g held (f.source dst)) (f.source dst) true)
      (slots.set! dst (some v)) := by
  cases f with
  | word x | zeros _ x => cases x <;> exact h.write
  | binary op x y => cases x <;> cases y <;> exact h.write
  | select op x y t n => cases x <;> cases y <;> cases t <;> cases n <;> exact h.write

private theorem cmp_supplied (h : Supplied held slots) (op : Cmp) (ok : Bool) :
    Supplied (Typing.result g (Typing.retire g held (.cmp op x y)) (.cmp op x y) ok) slots := by
  cases ok <;> cases x <;> cases y <;> exact h

private theorem cmp_refusal (op : Cmp) : Typing.refuses g pc s (.cmp op x y) := by
  obtain ⟨_,vacancy⟩ := s
  cases vacancy <;> rfl

theorem progress (typed : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (live : Aligned w addr store slots) (hit : q.code[pc]? = some i) (rule : WordRule q pc w pcs i blk) :
    Progress graph root notes policy q pc slots m := by
  cases rule with
  | @assign _ dst _ yes _ f types _ var _ _ =>
    have reads := ready.reads typed hit
    rw [retire_formula] at reads
    obtain ⟨n,ok⟩ := formula_reads types reads ready.supplied live
    refine ⟨.next ⟨q,yes,slots.set! dst (some (.word n))⟩ [] m,?_,
      ready.next typed hit .success (supplies_formula ready.supplied)⟩
    exact formula_advance hit ok
  | @branch x y _ _ yes no op lhs rhs _ _ _ _ =>
    have reads := ready.reads typed hit
    have both : Uses (point notes q pc).frame x y := by cases x <;> cases y <;> exact reads.1
    obtain ⟨a,b,l,r⟩ := pair_reads lhs rhs both ready.supplied live
    have stay := cmp_supplied (g := environment graph q notes) (x := x) (y := y) ready.supplied op
    refine ⟨_,branch_advance hit l r,?_⟩
    cases op.eval a b
    · exact ready.next typed hit (.refusal (cmp_refusal op)) (stay false)
    · exact ready.next typed hit .success (stay true)

end ViveProofs.Renderer.Words
