-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Storage
import ViveProofs.Execution.Domains.Views
import Vive.Core.Reference.FrameOccupancy.Sparse

/-! Each inserted or extracted sparse resident, including a field replaced in place, has its declared refinement. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open FrameOccupancy.Composition (layout cells)
variable {g : Env}

private theorem Occupied.insert (h : Occupied rs t xs) (ok : Valid rs t x) : Occupied rs t (xs.set! i (some x)) :=
  cells h (fun _ eq => Option.some.inj eq ▸ ok)
private theorem Occupied.remove (h : Occupied rs t xs) (i : Nat) : Occupied rs t (xs.set! i none) :=
  cells h (by simp)

def sparse : Op → Bool
  | .sput .. | .stake .. | .smove .. | .smoveWithin .. | .srotate .. | .exchangeField .. => true
  | _ => false

private theorem replaced {i : Nat} (h : Contents rs (.product ts) (.record vs)) (field : ts[i]? = some t) (next : Valid rs t v) :
    Valid rs t vs[i]! ∧ Contents rs (.product ts) (.record (vs.set i v)) := by
  have old := h
  cases h with
  | plain => contradiction
  | product len _ =>
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp field
    refine ⟨old.field field (by rw [getElem!_pos vs i (by omega),getElem?_pos vs i (by omega)]),.product (by simp [len]) ?_⟩
    intro u w hit
    obtain ⟨j,bound,here⟩ := List.mem_iff_getElem.mp hit
    rw [List.getElem_zip] at here
    cases here
    by_cases same : i = j
    · subst j; simpa [eq] using next
    simp only [List.length_zip,List.length_set] at bound
    simpa [same] using old.field (getElem?_pos ts j (by omega)) (getElem?_pos vs j (by omega))

theorem State.sparse (h : State g s) (typed : Shape g op) (run : runOp policy s m op = .ok out)
    (kind : sparse op) : Values g.records g.slots out.slots := by
  cases op <;> try contradiction
  all_goals
    simp only [Shape] at typed
    obtain ⟨⟨n,xs⟩,read,next⟩ := Result.bind_ok run
  case sput =>
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    dsimp only at next
    split at next <;> try (cases next; exact h.values)
    obtain ⟨_,item,done⟩ := Result.bind_ok next
    cases done
    exact (h.values.clear _).put (((h.table typed read).insert (h.read item)).table typed)
  case stake =>
    obtain ⟨i,_,next⟩ := Result.bind_ok next
    dsimp only at next
    split at next <;> cases next <;> try exact h.values
    rename_i v hit
    have items := h.table typed read
    exact (h.values.put ((items.remove _).table typed)).put (items _ (indexed_item hit))
  case smove src first dst last =>
    obtain ⟨k,same⟩ := typed
    split at k <;> try contradiction
    rename_i t left
    have right := same.symm.trans left
    obtain ⟨⟨r,ys⟩,target,next⟩ := Result.bind_ok next
    obtain ⟨i,_,next⟩ := Result.bind_ok next
    obtain ⟨j,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done <;> try (cases done; exact h.values)
    rename_i v hit
    have items := h.table left read
    have item := items _ (indexed_item hit)
    have rest := items.remove i.toNat
    split at done <;> try (cases done; exact h.values)
    split at done <;> cases done
    · exact h.values.put ((rest.insert item).table left)
    exact (h.values.put (rest.table left)).put (((h.table right target).insert item).table right)
  case smoveWithin | srotate =>
    split at typed <;> try contradiction
    rename_i t eq
    have items := h.table eq read
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    split at done <;> try (cases done; exact h.values)
    rename_i moved transition
    cases done
    have perm : moved.toList.Perm xs.toList := by
      first | exact IndexedBuffer.moveWithin_perm transition | exact IndexedBuffer.rotateOccupied_perm transition
    exact h.values.put ((items.perm perm).table eq)
  case exchangeField a _ field item =>
    obtain ⟨_,which,sel⟩ := typed
    split at which <;> try contradiction
    rename_i name args ty
    rw [ty] at sel
    change ((g.fields (.named name args)).bind (·[field]?)) = _ at sel
    obtain ⟨ts,record_,pos⟩ := Option.bind_eq_some.mp sel
    have layout_ := Typed.product_layout record_
    have items := h.table ty read
    obtain ⟨i,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done <;> try (cases done; exact h.values)
    rename_i vs loc
    obtain ⟨v,hv,done⟩ := Result.bind_ok done
    cases done
    obtain ⟨old,updated⟩ := replaced ((items _ (indexed_item loc)).atType layout_) pos (h.read hv)
    exact (h.values.put ((items.insert (Valid.from layout_ rfl updated)).table ty)).put old

end ViveProofs.Execution.Domains
