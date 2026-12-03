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

/-- Each register used by a formula must already be live, including
    both possible results of a selection. -/
theorem formula_inputs (reads : Typing.Reads g held (f.source dst)) (mem : (.reg i : Arg) ∈ f.args) :
    Typing.Holds held i true := by
  have need : ∀ j ∈ f.args.reverse.flatMap ids, Typing.Holds held j true := by
    cases f with
    | word x | zeros _ x => cases x <;> exact reads.1
    | binary op x y => cases x <;> cases y <;> exact reads.1
    | select op x y t n => cases x <;> cases y <;> cases t <;> cases n <;> exact reads.1
  apply need
  exact List.mem_flatMap.mpr ⟨.reg i,List.mem_reverse.mpr mem,.head _⟩

abbrev Readable (slots : Slots) (f : Formula) := ∀ arg ∈ f.args, ∃ v, readArg slots arg = .ok v

/-- Read all source operands before evaluating a word formula. -/
theorem formula_reads_of (available : Readable slots f) : ∃ n, value slots f = .ok n := by
  cases f with
  | word x => exact available x (.head _)
  | zeros side x =>
    obtain ⟨a,got⟩ := available x (.head _)
    exact ⟨side.count a,by simp [value,got,bind,Except.bind,pure,Except.pure]⟩
  | binary op x y =>
    obtain ⟨a,hx⟩ := available x (.head _)
    obtain ⟨b,hy⟩ := available y (.tail _ (.head _))
    exact ⟨op.eval a b,by simp [value,hx,hy,bind,Except.bind,pure,Except.pure]⟩
  | select op x y t n =>
    obtain ⟨a,hx⟩ := available x (by simp [Formula.args])
    obtain ⟨b,hy⟩ := available y (by simp [Formula.args])
    obtain ⟨u,ht⟩ := available t (by simp [Formula.args])
    obtain ⟨v,hn⟩ := available n (by simp [Formula.args])
    exact ⟨if op.eval a b then u else v,by simp [value,hx,hy,ht,hn,bind,Except.bind,pure,Except.pure]⟩

theorem formula_reads (types : f.typed w) (reads : Typing.Reads g held (f.source dst))
    (ready : Supplied held slots) (live : Aligned w addr store slots) :
    ∃ n, value slots f = .ok n :=
  formula_reads_of (fun arg mem => word_read live (types arg mem) (fun i eq => ready i (formula_inputs reads (eq ▸ mem))))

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

theorem write_ready (typed : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (hit : q.code[pc]? = some (.step (f.source dst) yes no)) :
    Ready graph root notes q yes (slots.set! dst (some v)) :=
  ready.next typed hit .success (supplies_formula ready.supplied)

theorem compare_ready (typed : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (hit : q.code[pc]? = some (.step (.cmp op x y) yes no)) (ok : Bool) :
    Ready graph root notes q (if ok then yes else no) slots := by
  have stay := cmp_supplied (g := environment graph q notes) (x := x) (y := y) ready.supplied op
  cases ok
  · exact ready.next typed hit (.refusal (cmp_refusal op)) (stay false)
  · exact ready.next typed hit .success (stay true)

theorem compare_uses (typed : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (hit : q.code[pc]? = some (.step (.cmp op x y) yes no)) :
    Uses (point notes q pc).frame x y := by
  have reads := ready.reads typed hit
  cases x <;> cases y <;> exact reads.1

theorem progress (typed : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (live : Aligned w addr store slots) (hit : q.code[pc]? = some i) (rule : WordRule q pc w pcs i blk) :
    Progress graph root notes policy q pc slots m := by
  cases rule with
  | @assign _ dst _ yes _ f types _ var _ _ =>
    have reads := ready.reads typed hit
    rw [retire_formula] at reads
    obtain ⟨n,ok⟩ := formula_reads types reads ready.supplied live
    exact ⟨_,formula_advance hit ok,write_ready typed ready hit⟩
  | @branch x y op yes no _ lhs rhs _ =>
    obtain ⟨a,b,l,r⟩ := pair_reads lhs rhs (compare_uses typed ready hit) ready.supplied live
    exact ⟨_,branch_advance hit l r,compare_ready typed ready hit (op.eval a b)⟩

end ViveProofs.Renderer.Words
