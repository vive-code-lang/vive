-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Values

/-! Connect a recorded indexed read, snapshot or replacement to its
    original lexical expression, including the order of its subscripts. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr)

def PlacePath.later (path : PlacePath) (edits : Expr → Bool) (x : Expr) :=
  (path.coordinates ++ [x]).tail.any edits

private theorem path_order {edits : Expr → Bool} (hit : PlacePath.parse e = some path) :
    snapshotNeeded edits (term e).coordinates = path.coordinates.tail.any edits := by
  unfold snapshotNeeded
  rw [←path_coordinates hit]
  cases (term e).coordinates.toList <;> simp [List.any_map,Function.comp_def]

/-- A direct typed index and a subscript whose inner computation may
    edit an enclosing element both record the original expression
    and result. The second form requests a snapshot of its parent. -/
theorem cell_recorded (parent : Expr) (i : Expr) (path : PlacePath) (parsed : PlacePath.parse parent = some path)
    (host : ((hostPath? (.index parent site i)).run ctx).run s = .ok (none,next))
    (typed : ((selected? (.index parent site i)).run ctx).run next = .ok (some p,begin_))
    (use : path.coordinates.isEmpty || path.later (ctx.editsStorage s (.index parent site i)) i)
    (ran : ((value (.index parent site i) target).run ctx).run s = .ok (dst,out)) :
    CapturedLookup (.index parent site i) (!path.coordinates.isEmpty) dst out := by
  have hit : PlacePath.parse (.index parent site i) = some (.index path site i []) := by
    change (PlacePath.parse parent).map _ = _
    rw [parsed]
    rfl
  obtain ⟨len,step,last,fields⟩ := selected_fields hit typed
  have simple : singleIndex p step = path.coordinates.isEmpty := by
    simp only [singleIndex,len,fields,List.reverse_nil,List.map_nil,List.isEmpty_nil,Bool.and_true]
    cases path.coordinates <;> simp
  have order : snapshotNeeded (ctx.editsStorage s (.index parent site i)) ((term parent).coordinates.push (term i).toInput) = path.later (ctx.editsStorage s (.index parent site i)) i := by
    rw [← index_coordinates parsed]
    exact path_order hit
  rw [←simple,←order] at use
  unfold value at ran
  rw [index_term parsed] at ran
  have taken := selection_recorded _ _ host typed last use ran
  simpa only [term_written,Expr.site,simple] using taken

theorem inner_snapshot (parent : Expr) (i : Expr) (path : PlacePath) (parsed : PlacePath.parse parent = some path)
    (indexed : path.coordinates ≠ []) (effectful : ctx.editsStorage s (.index parent site i) i)
    (host : ((hostPath? (.index parent site i)).run ctx).run s = .ok (none,next))
    (typed : ((selected? (.index parent site i)).run ctx).run next = .ok (some p,begin_))
    (ran : ((value (.index parent site i) target).run ctx).run s = .ok (dst,out)) :
    CapturedLookup (.index parent site i) true dst out := by
  have use : path.later (ctx.editsStorage s (.index parent site i)) i := by
    unfold PlacePath.later
    cases xs : path.coordinates with
    | nil => contradiction
    | cons => simp [effectful]
  have chosen := cell_recorded parent i path parsed host typed (by simp [use]) ran
  cases h : path.coordinates with
  | nil => contradiction
  | cons => simpa [h] using chosen

private theorem term_selection (hit : PlacePath.parse e = some (.index p site i fs)) :
    ∃ base pos, term e = selection e base pos := by
  cases e with
  | field _ _ => exact ⟨_,_,field_term hit⟩
  | index base _ _ =>
    obtain ⟨_,parsed,_⟩ := Option.map_eq_some'.mp hit
    exact ⟨_,_,index_term parsed⟩
  | _ => simp [PlacePath.parse,PlacePath.parse.walk] at hit

/-- Inner subscripts that preserve the storage can follow a path of views or loans.
    Its names and subscripts belong to this exact expression. -/
theorem path_recorded (parsed : PlacePath.parse e = some (.index path site i fs))
    (host : ((hostPath? e).run ctx).run s = .ok (none,next))
    (typed : ((selected? e).run ctx).run next = .ok (some p,begin_))
    (nested : path.coordinates ≠ [] ∨ fs ≠ [])
    (quiet : path.later (ctx.editsStorage s e) i = false)
    (ran : ((value e target).run ctx).run s = .ok (dst,out)) : CapturedPath p.view e dst out := by
  obtain ⟨len,step,last,fields⟩ := selected_fields parsed typed
  have multiple : singleIndex p step = false := by
    simp only [singleIndex,len,fields]
    rcases nested with pars | tags
    · cases xs : path.coordinates <;> first | contradiction | simp
    · cases fs <;> first | contradiction | simp
  obtain ⟨base,pos,expr⟩ := term_selection parsed
  have staged := (path_order parsed).trans quiet
  unfold value at ran
  rw [expr] at ran staged
  exact selection_path base pos host typed last multiple staged ran

theorem view_recorded (parsed : PlacePath.parse e = some (.index path site i fs))
    (host : ((hostPath? e).run ctx).run s = .ok (none,next))
    (typed : ((selected? e).run ctx).run next = .ok (some p,begin_))
    (nested : path.coordinates ≠ [] ∨ fs ≠ [])
    (quiet : path.later (ctx.editsStorage s e) i = false)
    (view : p.steps[0]?.any (·.kind == "view"))
    (ran : ((value e target).run ctx).run s = .ok (dst,out)) : CapturedView e dst out := by
  simpa [Selected.view,view] using path_recorded parsed host typed nested quiet ran

/-- When an inner subscript can edit the receiver, the final field
    read is separately recorded on the resulting materialized row. -/
theorem field_recorded (parsed : PlacePath.parse (.field e tag) = some (.index path site i fs))
    (host : ((hostPath? (.field e tag)).run ctx).run s = .ok (none,next))
    (typed : ((selected? (.field e tag)).run ctx).run next = .ok (some p,begin_))
    (effectful : path.later (ctx.editsStorage s (.field e tag)) i)
    (ran : ((value (.field e tag) target).run ctx).run s = .ok (dst,out)) :
    CapturedField (.field e tag) dst out := by
  obtain ⟨_,step,last,fields⟩ := selected_fields parsed typed
  have some_ : fs ≠ [] := by
    rw [PlacePath.parse_field] at parsed
    obtain ⟨_,_,eq⟩ := Option.map_eq_some'.mp parsed
    rename_i p hit
    cases p <;> cases eq
    simp
  have multiple : singleIndex p step = false := by
    simp only [singleIndex,fields]
    cases fs <;> first | contradiction | simp
  have staged := (path_order parsed).trans effectful
  unfold value at ran
  rw [field_term parsed] at ran staged
  exact selection_field _ host typed last multiple staged ran

/-- The typed indexed assignment is recorded with the exact parser
    and source phrase that produced it. -/
theorem indexed_recorded {origin : WrittenStore}
    (parsed : PlacePath.parse (requested origin.target) opened = some (.index base at_ x fields))
    (selected : ((PlacePath.resolve (.index base at_ x fields)).run ctx).run before = .ok (some place,state))
    (wrote : ((replaceCell? site origin block? opened).run ctx).run before = .ok (ok,done)) :
    ok = true ∧ ∃ store ∈ done.program.stores.toList, store.toWrittenStore = origin := by
  unfold replaceCell? at wrote
  dsimp only at wrote
  split at wrote
  · rename_i b site_ c fs h
    simp only [parsed,Option.some.injEq,PlacePath.index.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    obtain ⟨⟨_,_⟩,hit,next⟩ := Core.Result.bind_ok wrote
    cases Except.ok.inj (selected.symm.trans hit)
    obtain ⟨⟨⟨⟩,t⟩,act,eq⟩ := Core.Result.bind_ok next
    cases eq
    obtain ⟨store,mem,original⟩ := replaceCell_recorded act
    exact ⟨rfl,store,mem,congrArg ResidentSource.toWrittenStore original⟩
  · rename_i excluded
    exact (excluded _ _ _ _ parsed).elim

end Vive.Compiler.Correspondence.Framed
