-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Model

/-! Relate the selected exchange primitive to an update of the
    logical storage and publication of the displaced value. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits
open Core Reference
open Residents (material)
variable {s : Slots} {it old storage : Reference.Value} {i : UInt64}

def swapped (s : Slots) (dst src : Nat) (v removed : Reference.Value) :=
  (s.set! dst (some v)).set! src (some removed)

def ResultOf (storage : Reference.Value) (route : List Nat) (dst src : Nat) (s : Slots) (m : Memory) (out : Effect) :=
  (∃ it v old, liveAt s src = .ok it ∧ replace storage it route = some (v,old) ∧ out = ⟨true,swapped s dst src v old,m⟩) ∨
    (select storage route = none ∧ out = ⟨false,s,m⟩)

private theorem buffer (live : liveAt s dst = .ok storage) (get : readBuffer s dst = .ok (cap,xs)) :
    material storage = .buffer cap xs := by
  simp only [readBuffer,live,bind,Except.bind] at get
  split at get <;> cases get <;> rfl

theorem exchange (run : runOp policy s m (.exchange dst ix src) = .ok out) :
    ∃ v i, liveAt s dst = .ok v ∧ readArg s ix = .ok i ∧ ResultOf (material v) [i.toNat] dst src s m out := by
  obtain ⟨v,carrier,run⟩ := Result.bind_ok run
  dsimp only at run
  split at run
  · rename_i fields
    obtain ⟨n,index,run⟩ := Result.bind_ok run
    refine ⟨_,n,carrier,index,?_⟩
    split at run
    · rename_i cell pick
      obtain ⟨it,item,run⟩ := Result.bind_ok run
      cases run
      exact .inl ⟨it,_,cell,item,by simp [material,replace,cell?,set,pick],rfl⟩
    · rename_i empty
      cases run
      have missing : fields[n.toNat]? = none := by cases h : fields[n.toNat]? <;> first | rfl | exact (empty _ h).elim
      exact .inr ⟨by simp [material,select,cell?,missing],rfl⟩
  · simp only [pure_bind] at run
    obtain ⟨⟨cap,xs⟩,get,run⟩ := Result.bind_ok run
    obtain ⟨n,index,run⟩ := Result.bind_ok run
    obtain ⟨it,item,run⟩ := Result.bind_ok run
    refine ⟨_,n,carrier,index,?_⟩
    rw [buffer carrier get]
    by_cases h : n.toNat < xs.size
    · simp [IndexedBuffer.exchange,h,pure,Except.pure] at run
      refine .inl ⟨it,.buffer cap (xs.set n.toNat it),xs[n.toNat],item,?_,run.symm⟩
      simp [replace,cell?,set,Array.setIfInBounds,h]
    · simp [IndexedBuffer.exchange,h,pure,Except.pure] at run
      exact .inr ⟨by simp [select,cell?,h],run.symm⟩

theorem ResultOf.accepted (ans : ResultOf v route dst src s m out) : out.ok = (select v route).isSome := by
  rcases ans with ⟨_,_,_,_,done,rfl⟩ | ⟨none_,rfl⟩
  · rw [(replaced done).1]; rfl
  · rw [none_]; rfl

theorem ResultOf.refusal (ans : ResultOf v route dst src s m out) (missing : select v route = none) : out = ⟨false,s,m⟩ := by
  rcases ans with ⟨_,_,_,_,done,_⟩ | ⟨_,rfl⟩
  · rw [(replaced done).1] at missing; cases missing
  · rfl

theorem ResultOf.changed (ans : ResultOf v route dst src s m out) (valid : select v route = some old)
    (root : dst < s.size) (rhs : src < s.size) (distinct : dst ≠ src) :
    ∃ next item, liveAt s src = .ok item ∧ replace v item route = some (next,old) ∧
      liveAt out.slots dst = .ok next ∧ liveAt out.slots src = .ok old ∧ out.ok = true ∧ out.mem = m := by
  rcases ans with ⟨it,x,removed,was,get,rfl⟩ | ⟨missing,_⟩
  · cases Option.some.inj ((replaced get).1.symm.trans valid)
    refine ⟨x,it,was,get,?_,?_,rfl,rfl⟩ <;> simp [liveAt,swapped,Array.set!_eq_setIfInBounds,root,rhs,distinct,Ne.symm distinct]
  · rw [missing] at valid; cases valid

end Vive.Compiler.Correspondence.Framed.Indexed.Edits
