-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.State
import Vive.Core.Reference.FrameOccupancy.Dense
import Vive.Core.Reference.FrameOccupancy.Growth

/-! The elements of owned containers retain their refinements when allocated, moved or grown. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open FrameOccupancy.Composition (layout reserve_step)
variable {g : Env}

def All (rs : List Record) (t : Ty) (xs : Array Value) := ∀ v ∈ xs, Valid rs t v
def Occupied (rs : List Record) (t : Ty) (xs : Array (Option Value)) := ∀ v, some v ∈ xs → Valid rs t v

theorem State.buffer (h : State g s) (kind : g.ty i = .buf t) (read : readBuffer s i = .ok (n,xs)) :
    All g.records t xs := by
  obtain ⟨_,live,done⟩ := Result.bind_ok read
  have contents := (h.read live).children
  rw [kind,layout] at contents
  cases contents with
  | plain => contradiction
  | buffer items => cases done; exact items

theorem State.table (h : State g s) (kind : g.ty i = .slots t) (read : readIndexed s i = .ok (n,xs)) :
    Occupied g.records t xs := by
  obtain ⟨_,live,done⟩ := Result.bind_ok read
  have contents := (h.read live).children
  rw [kind,layout] at contents
  cases contents with
  | plain => contradiction
  | indexed items => cases done; exact items

theorem All.buffer (h : All rs t xs) (kind : ty = .buf t) : Valid rs ty (.buffer cap xs) := by
  rw [kind]; exact .mk True.intro (.buffer h)

theorem Occupied.table (h : Occupied rs t xs) (kind : ty = .slots t) : Valid rs ty (.indexed cap xs) := by
  rw [kind]; exact .mk True.intro (.indexed h)

theorem All.perm (h : All rs t xs) (perm : (ys : Array Value).toList.Perm xs.toList) : All rs t ys :=
  fun v m => h v (by simpa using perm.mem_iff.mp (by simpa using m))

theorem Occupied.perm (h : Occupied rs t xs) (perm : (ys : Array (Option Value)).toList.Perm xs.toList) : Occupied rs t ys :=
  fun v m => h v (by simpa using perm.mem_iff.mp (by simpa using m))

theorem State.reserve (h : State g s) (shape : Shape g (.reserve buf n))
    (run : runOp policy s m (.reserve buf n) = .ok out) : Values g.records g.slots out.slots := by
  cases reserve_step run with
  | unchanged | refused => exact h.values
  | grown held grow _ _ =>
    apply h.values.put
    have data := (h.read held).children
    simp only [Shape] at shape
    split at shape <;> try contradiction
    all_goals rename_i ty; rw [ty,layout] at data; rw [ty]
    · exact Valid.plain rfl
    all_goals cases data <;> try contradiction
    case buffer items => cases grow; exact .mk True.intro (.buffer items)
    case indexed items =>
      cases grow
      refine .mk True.intro (.indexed ?_)
      simpa [IndexedBuffer.extend] using items

theorem State.cellNew (h : State g s) (shape : Shape g (.cellNew dst src))
    (run : runOp policy s m (.cellNew dst src) = .ok out) : Values g.records g.slots out.slots := by
  cases issue : Reference.request policy m 1 with
  | mk ok m' =>
    cases ok <;> simp only [runOp,issue,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,pure_bind] at run
    · cases run; exact h.values
    obtain ⟨v,read,done⟩ := Result.bind_ok run
    cases done
    apply (h.values.clear _).put
    rw [show g.ty dst = .cell (g.ty src) from shape]
    exact .mk True.intro (.cell (h.read read))

theorem State.cellTake (h : State g s) (shape : Shape g (.cellTake src dst))
    (run : runOp policy s m (.cellTake src dst) = .ok out) : Values g.records g.slots out.slots := by
  obtain ⟨_,read,done⟩ := Result.bind_ok run
  obtain ⟨_,found,contents⟩ := Result.bind_ok read
  have data := (h.read found).children
  rw [show g.ty src = .cell (g.ty dst) from shape,layout] at data
  cases data with
  | plain => contradiction
  | cell item =>
    cases contents
    cases done
    exact (h.values.clear _).put item

theorem State.cellStorage (h : State g s) (shape : Shape g (.cellStorage dst src narrow))
    (run : runOp policy s m (.cellStorage dst src narrow) = .ok out) :
    Values g.records g.slots out.slots := by
  obtain ⟨_,_,source,target⟩ := shape
  obtain ⟨_,read,_⟩ := Result.bind_ok run
  obtain ⟨_,live,contents⟩ := Result.bind_ok read
  clear contents
  have contents := (h.read live).children
  rw [source] at contents
  cases narrow <;> simp only [Bool.false_eq_true,↓reduceIte,layout] at contents target
  all_goals cases contents <;> try contradiction
  case false.cell item =>
    rw [FrameOccupancy.Composition.cellStorage_effect live] at run
    cases run
    apply (h.values.clear _).put
    rw [target]
    exact .mk True.intro (.buffer (by simpa using item))
  case true.buffer items =>
    rw [FrameOccupancy.Composition.cellStorage_effect live] at run
    simp only [Bool.true_eq_false,false_or] at run
    split at run
    · rename_i fits
      obtain ⟨rfl,size⟩ := fits
      obtain ⟨v,rfl⟩ := Array.size_eq_one_iff.mp size
      cases run
      apply (h.values.clear _).put
      rw [target]
      exact .mk True.intro (.cell (items v (by simp)))
    · cases run; exact h.values

theorem State.initializes (h : State g s) (shape : Shape g op)
    (run : runOp policy s m op = .ok out) (kind : op matches .init .. | .sinit ..) : Values g.records g.slots out.slots := by
  cases op <;> try contradiction
  all_goals
    obtain ⟨_,_,done⟩ := Result.bind_ok run
    dsimp only at done
    split at done <;> cases done <;> try exact h.values
    apply h.values.put
    simp only [Shape] at shape
    split at shape <;> try contradiction
    rename_i eq
    rw [eq]
    first | exact .mk True.intro (.buffer (by simp)) | exact .mk True.intro (.indexed (by simp))

end ViveProofs.Execution.Domains
