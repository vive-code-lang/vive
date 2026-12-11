-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive.Eval
import Vive.Core.Result.Lists

/-! A local descriptor table copies its input descriptors in order. The backing
    slot only identifies the lifetime of the table in the checked frame. -/
namespace Vive.Core.Reference.HostTable

variable {rows : List Nat} {vs : List Value}

def descriptor (vs : List Value) : Value := .slice vs.toArray 0 vs.length

theorem build (read : rows.mapM (liveAt s) = .ok vs) :
    runOp policy s m (.host (.table d home rows)) = .ok ⟨true,s.set! d (some (descriptor vs)),m⟩ := by
  simp [runOp,hostOp,hostResult,read,descriptor,HostView.Operation.destination,bind,Except.bind,pure,Except.pure]

theorem issued (ran : runOp policy s m (.host (.table d home rows)) = .ok out) :
    ∃ vs, rows.mapM (liveAt s) = .ok vs ∧ out = ⟨true,s.set! d (some (descriptor vs)),m⟩ := by
  obtain ⟨_,made,_⟩ := Result.bind_ok ran
  obtain ⟨vs,read,_⟩ := Result.bind_ok made
  exact ⟨vs,read,Except.ok.inj (ran.symm.trans (build read))⟩

theorem ready (live : ∀ i ∈ rows, ∃ v, liveAt s i = .ok v) :
    ∃ vs, rows.mapM (liveAt s) = .ok vs := by
  induction rows with
  | nil => exact ⟨[],rfl⟩
  | cons i rows ih =>
    obtain ⟨v,read⟩ := live i List.mem_cons_self
    obtain ⟨vs,done⟩ := ih (fun j hj => live j (List.mem_cons_of_mem _ hj))
    exact ⟨v::vs,by simp [List.mapM_cons,read,done,bind,Except.bind,pure,Except.pure]⟩

private theorem atRow (read : rows.mapM (liveAt s) = .ok vs) (j : Nat) :
    (rows[j]?).map (liveAt s) = (vs[j]?).map Except.ok := by
  induction rows generalizing vs j with
  | nil => cases Except.ok.inj read; rfl
  | cons i rows ih =>
    rw [List.mapM_cons] at read
    obtain ⟨v,h,done⟩ := Result.bind_ok read
    obtain ⟨tail,t,done⟩ := Result.bind_ok done
    cases Except.ok.inj done
    cases j with
    | zero => simp [h]
    | succ j => exact ih t j

/-- A helper receiving this table through the ordinary slice ABI sees the
    original descriptor at every valid index. Missing rows refuse the read. -/
theorem lookup (read : rows.mapM (liveAt s) = .ok vs)
    (held : liveAt frame src = .ok (descriptor vs)) (index : readArg frame ix = .ok pos) :
    hostResult frame m (.get d src ix) =
      match rows[pos.toNat]? with
      | some i => (liveAt s i).map (fun v => (true,some v))
      | none => .ok (false,none) := by
  have item := atRow read pos.toNat
  cases slot : rows[pos.toNat]? <;> cases cell : vs[pos.toNat]? <;> simp [slot,cell] at item
  · have missing := List.getElem?_eq_none_iff.mp cell
    simp [hostResult,held,descriptor,index,missing,bind,Except.bind,pure,Except.pure]
  · obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp cell
    simp [hostResult,held,descriptor,index,Nat.not_le.mpr bound,bound,eq,item,bind,Except.bind,pure,Except.pure,Except.map]

end Vive.Core.Reference.HostTable
