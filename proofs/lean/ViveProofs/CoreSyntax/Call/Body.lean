-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Call.Installation
import ViveProofs.CoreSyntax.Physical.Bytes.CallLine
import ViveProofs.CoreSyntax.Body.Assigned

/-! A restricted call in an accepted physical body retains its
    effect limit and its source location in the worker. Its
    selected inputs account for earlier declarations, byte-field
    extents, and staged scalar writebacks. -/
namespace ViveProofs.CoreSyntax.Call.Forwarding
open Vive.Source (statement)
open Vive.Core (Proc Line Result ByteFields)
open Vive.Frontend.Body (Reader)
open Physical.Bytes (InputsAt)

def atLine (r : Reader) :=
  if r.sourceLabels.isEmpty && r.proc.body.isEmpty then {r.proc with locals := r.locals.toList} else r.proc

def Expanded (fields : List ByteFields) (proc : Proc) (input : Vive.Source.Instruction) (target : String) (args terms : List String) :=
  if fields.isEmpty then input.before args = terms
  else InputsAt fields (Vive.Core.FieldProjection.recordReceiver proc) input target args terms

def Bound (fields : List ByteFields) (proc : Proc) (row : Line) (op target : String) (args : List String) (body : Array Line) :=
  ∃ terms, Expanded fields proc row.content target args terms ∧ Installed proc row op target terms body

theorem Installed.location (ok : Installed proc source op target terms body) (h : source.location = (raw : Line).location) :
    Installed proc raw op target terms body := by
  obtain ⟨l,m,gs,ps,syntax_,policy,where_,ends⟩ := ok
  exact ⟨l,m,gs,ps,syntax_,policy,where_.trans h,ends⟩

private theorem lifted (ws : (statement (row : Line).words).2 = op :: target :: args) (perm : op.startsWith "call.permit[")
    (read : Vive.Core.problemAt row.location (do
      let ln ← if (fields : List ByteFields).isEmpty then pure row else
        ByteFields.resolveLine fields (Vive.Core.FieldProjection.recordReceiver p) row
      Vive.Frontend.Body.appendLine resolve records p seen ln) = .ok (q,seen')) :
    Bound fields p row op target args q.body := by
  have take_ := Linked.problem_iff.mp read
  split at take_
  · rename_i yes
    exact ⟨row.content.before args,by simp [Expanded,yes],line ws perm take_⟩
  · rename_i no
    obtain ⟨adjusted,new_,ok⟩ := Result.bind_ok take_
    have mode : Direct op := .inr ((Text.startsWith_iff ..).mp perm)
    obtain ⟨us,words,req,loc⟩ := Physical.Bytes.call_line mode ws new_
    exact ⟨adjusted.content.before us,by simpa [Expanded,no],(line req perm ok).location loc⟩

theorem step (ws : (statement (row : Line).words).2 = op :: target :: args) (perm : op.startsWith "call.permit[")
    (ok : Vive.Frontend.Body.step resolve records fields r row = .ok out) :
    Bound fields (atLine r) row op target args out.proc.body := by
  unfold Vive.Frontend.Body.step at ok
  simp only [pure_bind,bind_pure] at ok
  split at ok
  case' isTrue yes =>
    split at ok
    case h_1 tail src =>
      rw [src,Body.statement_plain (w := "locals") (by decide)] at ws
      have mode : Direct op := .inr ((Text.startsWith_iff ..).mp perm)
      exact (mode.different "locals" (by decide) (by decide) (List.cons.inj ws).1.symm).elim
    simp only [atLine,yes,if_true]
  case' isFalse no => simp only [atLine,no,Bool.false_eq_true,if_false]
  all_goals
    obtain ⟨⟨_,_⟩,append_,rfl_⟩ := Result.bind_ok ok
    cases rfl_
    exact lifted ws perm append_

def Received (fields : List ByteFields) (proc : Proc) (source : Line) (op target : String) (args : List String) (out : Line) :=
  ∃ terms, Expanded fields proc source.content target args terms ∧ Attached proc source op target terms out

theorem Bound.received (h : Bound fields proc source op target args body) :
    ∃ out, Placement proc.body.size body out ∧ Received fields proc source op target args out := by
  obtain ⟨ws,term,out,loc,hit⟩ := h
  exact ⟨out,loc,ws,term,hit⟩

theorem read_at {i : Nat} (position : (body : Array Line)[i]? = some row)
    (ws : (statement row.words).2 = op :: target :: args) (perm : op.startsWith "call.permit[")
    (ok : Vive.Frontend.Body.read resolve records fields loc p body = .ok worker) :
    ∃ r pc dest, Body.scan resolve records fields (Vive.Frontend.Body.start p) (body.toList.take i) = .ok r ∧
      Body.header (atLine r) = Body.header p ∧
      Body.Assigned resolve records fields (Vive.Frontend.Body.start p) body.toList i pc dest ∧
      worker.body[pc]? = some dest ∧ Received fields (atLine r) row op target args dest := by
  obtain ⟨out,h,_,_,rfl⟩ := Body.read_parts.mp ok
  have index : body.toList[i]? = some row := by simpa using position
  have parts : body.toList = body.toList.take i ++ row :: body.toList.drop (i+1) := by
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp index
    rw [←e,←List.drop_eq_getElem_cons lt,List.take_append_drop]
  unfold Body.scan at h
  rw [parts,List.foldlM_append] at h
  obtain ⟨r,before_,rest⟩ := Result.bind_ok h
  rw [List.foldlM_cons] at rest
  obtain ⟨next,one_,tail⟩ := Result.bind_ok rest
  obtain ⟨dest,⟨pc,lo,hit⟩,result⟩ := (step ws perm one_).received
  have bound : r.proc.body.size ≤ pc := by unfold atLine at lo; split at lo <;> exact lo
  refine ⟨r,pc,dest,before_,?_,⟨row,r,next,index,before_,one_,bound,hit⟩,kept hit (Body.scanned tail).code,result⟩
  have e := (Body.scanned before_).header
  unfold atLine
  split <;> exact e

end ViveProofs.CoreSyntax.Call.Forwarding
