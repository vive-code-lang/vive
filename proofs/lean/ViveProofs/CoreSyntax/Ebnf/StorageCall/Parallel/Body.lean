-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Line

/-! Each authored parallel statement emits three distinct worker
    calls after its gate. Their positions and selector lists
    persist through the remainder of the body reader. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
open Vive.Core (Proc Line Slot)
open Vive.Frontend (parallelInputs)
open Vive.Core.Result (bind_ok)

theorem Physical.header (h : Physical p) (same : Body.header q = Body.header p) : Physical q := by
  have args := congrArg Proc.args same
  change q.args = p.args at args
  simpa only [Physical,args] using h

theorem read_at {i : Nat} (position : (body : Array Line)[i]? = some row)
    (ws : Form row w) (parsed : Layout w.words w) (unchanged : Unchanged fields w) (slots : Physical p)
    (ok : Vive.Frontend.Body.read resolve records fields loc p body = .ok worker) :
    ∃ r, Body.scan resolve records fields (Vive.Frontend.Body.start p) (body.toList.take i) = .ok r ∧
      ∀ pos : Position, let pc := r.proc.body.size + pos.index
        ∃ dest, Body.Assigned resolve records fields (Vive.Frontend.Body.start p) body.toList i pc dest ∧
          worker.body[pc]? = some dest ∧ Given dest (pos.input w) := by
  obtain ⟨out,h,_,_,rfl⟩ := Body.read_parts.mp ok
  have index : body.toList[i]? = some row := by simpa using position
  have parts : body.toList = body.toList.take i ++ row :: body.toList.drop (i+1) := by
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp index
    rw [←e,←List.drop_eq_getElem_cons lt,List.take_append_drop]
  unfold Body.scan at h
  rw [parts,List.foldlM_append] at h
  obtain ⟨r,before_,rest⟩ := bind_ok h
  rw [List.foldlM_cons] at rest
  obtain ⟨next,one_,tail⟩ := bind_ok rest
  have writes := step ws parsed unchanged one_ (slots.header (Body.scanned before_).header)
  refine ⟨r,before_,fun pos => ?_⟩
  obtain ⟨dest,hit,given⟩ := writes pos
  exact ⟨dest,⟨row,r,next,index,before_,one_,Nat.le_add_right ..,hit⟩,
    Call.Forwarding.kept hit (Body.scanned tail).code,given⟩

end ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
