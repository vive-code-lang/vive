-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Code
import Vive.Compiler.Correspondence.Framed.Indexed.Access
import Vive.Compiler.Correspondence.Regions.Reference

/-! The selected machine executes the indicated projections until
    the first refusal or the one terminal write. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Views
open Core Reference ObjectCodec
open Interleaving (valid)
open Interleaving.Objects (scale)
open Core.Reference.Machine (Span)

inductive Run (q : CheckedProc) (policy : RunPolicy) : Nat → Slots → Memory → Bool → Nat → Slots → Memory → Prop
  | denied (at_ : q.code[pc]? = some (.step (.object (.project dst src i pr)) yes no))
      (failed : runOp policy slots m (.object (.project dst src i pr)) = .ok ⟨false,slots,m⟩) :
      Run q policy pc slots m false no slots m
  | next (at_ : q.code[pc]? = some (.step (.object (.project dst src i pr)) yes no))
      (step : runOp policy slots m (.object (.project dst src i pr)) = .ok ⟨true,more,m⟩)
      (tail_ : Run q policy yes more m ok dest out after) :
      Run q policy pc slots m ok dest out after
  | write (at_ : q.code[pc]? = some (.step (.object (.write src i rhs target)) yes no))
      (step : runOp policy slots m (.object (.write src i rhs target)) = .ok ⟨ok,slots,after⟩) :
      Run q policy pc slots m ok (if ok then yes else no) slots after

variable {q : CheckedProc} {policy : RunPolicy} {slots out : Slots} {m after : Memory}

private theorem advance (at_ : q.code[pc]? = some (.step (.object op) yes no))
    (ran : runOp policy slots m (.object op) = .ok ⟨ok,out,after⟩) :
    Machine.advance graph policy ⟨q,pc,slots⟩ stack m = .ok (.next ⟨q,if ok then yes else no,out⟩ stack after) := by
  simp [Machine.advance,at_,ran,bind,Except.bind,pure,Except.pure]

theorem Run.span (h : Run q policy pc slots m ok dest out after) :
    ∃ n, Span graph policy (n+1) (.next ⟨q,pc,slots⟩ stack m) (.next ⟨q,dest,out⟩ stack after) := by
  induction h with
  | denied at_ step | write at_ step => exact ⟨0,.next (advance at_ step) .nil⟩
  | next at_ step _ ih =>
    obtain ⟨n,tail_⟩ := ih
    exact ⟨n+1,.next (advance at_ step) tail_⟩

variable {parts : List (Part Arg)} {part : Part Arg} {read : Arg → Nat}

def Inputs (slots : Slots) (xs : List (Part Arg)) (read : Arg → Nat) :=
  ∀ x ∈ xs, ∃ i, readArg slots x.arg = .ok i ∧ (x.map read).place = i.toNat

private theorem saved (different : rhs ≠ dst) : liveAt (slots.set! dst y) rhs = liveAt slots rhs := by
  simp [liveAt,Array.set!_eq_setIfInBounds,Ne.symm different]

private theorem retained {i : Arg} (apart : i ≠ .reg dst) : readArg (slots.set! dst y) i = readArg slots i := by
  cases i with
  | lit => rfl
  | reg j =>
    have different : j ≠ dst := by intro same; exact apart (congrArg (fun k => (.reg k : Arg)) same)
    rw [readArg,readArg,saved different]

private theorem Inputs.retained (h : Inputs slots parts read) (ok : Fresh parts dst) :
    Inputs (slots.set! dst y) parts read := by
  intro x hit
  rw [Views.retained (ok _ hit)]
  exact h _ hit

private theorem Resolved.mapped {r : ObjectCodec.Route} (key : Resolved part rs ty child pr s r) :
    Resolved (part.map read) rs ty child pr s r :=
  ⟨key.fields,by simpa [Part.map] using key.indexed,key.resolution⟩

private theorem layout {r : ObjectCodec.Route} (ty : Resolved part rs t child pr s r) (h : aligned pr.parent) : aligned s := by
  have form := (ty.resolution.position.form h).1
  cases tag : r.array <;> simpa [ObjectCodec.Route.shape,tag,aligned] using form

def Executed (rs : List Record) (q : CheckedProc) (policy : RunPolicy) (pc : Nat) (slots : Slots) (m : Memory)
    (ty : Ty) (shape : ObjectShape) (view : ByteView) (i : Nat) (xs : List (Part Nat)) (leaf : Ty) (target : ObjectShape)
    (item : Value) :=
  ∃ ok dest out after, Run q policy pc slots m ok dest out after ∧ Outcome rs ty shape m view i xs leaf target item ok after

def Seen (q : CheckedProc) (policy : RunPolicy) (pc : Nat) (slots : Slots) :=
  ∃ start : Slots, start.size = q.decl.slots.length ∧ Analysis.Visit (RawStep q policy) start pc slots

theorem Seen.same (h : Seen q policy pc slots) (match_ : Same q pc actual idx) :
    readArg slots actual = readArg slots idx := by
  obtain ⟨_,size,path⟩ := h
  rcases match_ with rfl|alias_
  · rfl
  · exact Frame.Homes.same_read alias_ (Frame.Homes.knowledge size path)

private theorem Seen.live (h : Seen q policy pc slots) (e : Same q pc (.reg a) (.reg b)) :
    liveAt slots a = liveAt slots b := by
  obtain ⟨_,size,path⟩ := h
  have same := Frame.Homes.knowledge size path
  rcases e with eq|other
  · cases eq; rfl
  rcases Bool.or_eq_true_iff.mp other with eq|norm
  · cases eq_of_beq eq; rfl
  exact (Frame.Homes.original_value same (a:=.reg a)).symm.trans
    ((congrArg (Frame.Homes.meaning slots) (eq_of_beq norm)).trans (Frame.Homes.original_value same))

theorem Code.run (h : Code rs q rhs leaf target ty shape parts pc src idx) (visit : Seen q policy pc slots)
    (width : slots.size = q.decl.slots.length)
    (base : readByteView slots src = .ok v) (index : readArg slots idx = .ok i) (indices : Inputs slots parts read)
    (shape_ : aligned shape) (region : valid m (scale v shape.layout.size))
    (value : liveAt slots rhs = .ok item) (writable : Writable target item) :
    Executed rs q policy pc slots m ty shape v i.toNat (parts.map (Part.map read)) leaf target item := by
  induction h generalizing slots v i with
  | write site same copied _ =>
    have value := (visit.live copied).trans value
    have index := (visit.same same).trans index
    by_cases bound : i.toNat < v.length ∧ v.external
    · have step := (writing (policy:=policy) shape_ region base index value writable).mpr
        (show Writing _ _ _ _ _ _ ⟨true,slots,rewritten target m v i.toNat item⟩ by
          simp only [Writing,bound,↓reduceIte]
          exact ⟨_,pattern_write shape_ writable (room region bound.1),rfl⟩)
      exact ⟨_,_,_,_,.write site step,.wrote (Admitted.whole.mpr bound) .whole⟩
    · have step := (writing (policy:=policy) shape_ region base index value writable).mpr
        (show Writing _ _ _ _ _ _ ⟨false,slots,m⟩ by simp [Writing,bound])
      exact ⟨_,_,_,_,.write site step,.refused fun ready => bound ready.1⟩
  | @project pc actual expected part t child pr s route dst rest yes src no at_ same typed fresh inside next ih =>
    have index := (visit.same same).trans index
    by_cases live : ∃ old, ValueAt pr.parent m v i.toNat old
    · obtain ⟨old,hit⟩ := live
      have focus : Focus typed.resolution m v i.toNat old := ⟨shape_,region,hit⟩
      let view := projection pr v i.toNat
      let opened := slots.set! dst (some (.byteView view))
      have borrowed : readByteView opened dst = .ok view := by
        simp [opened,readByteView,liveAt,Array.set!_eq_setIfInBounds,width,inside,pure,Except.pure,bind,Except.bind]
      have all : Inputs opened (part::rest) read := indices.retained fresh.2
      obtain ⟨j,position,num⟩ := all part (.head _)
      have remains : liveAt opened rhs = .ok item := (saved fresh.1).trans value
      have step : runOp policy slots m (.object (.project dst src actual pr)) = .ok ⟨true,opened,m⟩ :=
        (projecting shape_ region base index).mpr (.inl ⟨old,hit,rfl⟩)
      obtain ⟨initial_,arity,past⟩ := visit
      have here : Seen q policy yes opened := ⟨_,arity,.next past (.op at_ step)⟩
      obtain ⟨ok,k,out,after,trace,outcome⟩ := ih here (by simpa [opened] using width)
        borrowed position (fun _ h => all _ (.tail _ h)) (layout typed shape_) focus.window remains
      rw [←num] at outcome
      exact ⟨ok,k,out,after,.next at_ step trace,Outcome.through typed.mapped focus outcome⟩
    · have step := (projecting (policy:=policy) (dst:=dst) shape_ region base index).mpr (.inr ⟨live,rfl⟩)
      exact ⟨_,_,_,_,.denied at_ step,.refused fun ready => live (ready.2.2 (by simp))⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Views
