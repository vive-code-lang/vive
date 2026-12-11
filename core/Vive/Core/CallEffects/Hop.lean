-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Diagnostic
import Vive.Core.Instantiation.ReachProof
import Vive.Core.Instantiation.Diagnostic

/-! Locate a diagnostic edge in the calling worker. Only edges on
    the selected diagnostic path need an instruction search. -/
namespace Vive.Core.CallRestrictions.Hop

private abbrev matchChild (h : Hop) (request : ProcInstance) (i : Nat) :=
  if request == h.child then some i else none

private abbrev pick (h : Hop) := Instr.atCall? (h.worker.decl.params.zip h.caller.types) h.matchChild

def pc (h : Hop) : Option Nat := h.worker.firstCall? h.caller.types h.matchChild

private theorem pc_eq (h : Hop) : h.pc = (h.worker.filterMapReachable h.pick).toOption.bind List.head? := by
  rw [pc,CheckedProc.firstCall?,CheckedProc.firstReachable?_eq]
  cases h.worker.filterMapReachable h.pick <;> rfl

def Call (h : Hop) (i : Nat) :=
  ∃ n ts xs ys a b, ProcFlow.Visited h.worker.code i ∧
    h.worker.code[i]? = some (.step (.call n ts xs ys) a b) ∧
    ProcInstance.ofCall n ts (h.worker.decl.params.zip h.caller.types) = h.child

def Callback (h : Hop) :=
  ∃ n ts, h.worker.decl.callback = some (n,ts) ∧
    ProcInstance.ofCall n ts (h.worker.decl.params.zip h.caller.types) = h.child

def Located (h : Hop) :=
  (∃ i, h.pc = some i ∧ h.worker.LocalBody ∧ h.Call i) ∨ (h.pc = none ∧ ¬h.worker.LocalBody ∧ h.Callback)

private theorem points {h : Hop} (flow : ProcFlow.ofCode h.worker.code = .ok f) :
    i ∈ ProcFlow.selectLive h.worker.code f.live h.pick ↔ h.Call i := by
  rw [ProcFlow.selectLive_iff flow]
  constructor
  · rintro ⟨k,_,live,read,sel⟩
    unfold pick Instr.atCall? matchChild at sel
    split at sel
    · split at sel
      · rename_i hit
        cases sel
        exact ⟨_,_,_,_,_,_,live,read,eq_of_beq hit⟩
      cases sel
    cases sel
  · rintro ⟨n,ts,x,y,a,b,live,op,dest⟩
    exact ⟨i,_,live,op,by simp [pick,Instr.atCall?,matchChild,dest]⟩

theorem located (h : Hop) (ok : h.worker.violation? policy native = .ok none)
    (called : h.worker.Invokes n ts) (dst : h.child = ProcInstance.ofCall n ts (h.worker.decl.params.zip h.caller.types)) :
    h.Located := by
  rcases called with ⟨local_,j,x,y,a,b,live,op⟩ | ⟨foreign,cb⟩
  · have some_ : h.Call j := ⟨n,ts,x,y,a,b,live,op,dst.symm⟩
    unfold CheckedProc.violation? at ok
    split at ok
    · cases ok
    simp only [pure_bind] at ok
    obtain ⟨f,flow,_⟩ := Result.bind_ok ok
    rw [CheckedProc.bodyFlow_local local_] at flow
    have mem := (points flow).mpr some_
    cases rows : ProcFlow.selectLive h.worker.code f.live h.pick with
    | nil => simp [rows] at mem
    | cons i rest =>
      refine .inl ⟨i,?_,local_,(points flow).mp (by simp [rows])⟩
      simp [pc_eq,CheckedProc.filterMapReachable,CheckedProc.bodyFlow_local local_,flow,bind,Except.bind,rows,pure,Except.pure,Except.toOption]
  refine .inr ⟨?_,foreign,n,ts,cb,dst.symm⟩
  rw [pc_eq,CheckedProc.filterMapReachable,CheckedProc.bodyFlow_callback foreign]
  simp [bind,Except.bind,Except.toOption,pure,Except.pure,ProcFlow.selectLive,Id.run]

end Vive.Core.CallRestrictions.Hop
