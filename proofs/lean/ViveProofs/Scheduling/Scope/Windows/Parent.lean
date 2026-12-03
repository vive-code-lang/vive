-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Concurrency.Admission
import ViveProofs.Scheduling.Scope.Windows.Order

namespace ViveProofs.Scheduling.Scope.Windows
open Vive.Surface Vive.Surface.Concurrency

/-- Equal spelling is insufficient for a window boundary. Both
    uses must resolve to the same declaration site in this function. -/
def Identical (fn : CheckedFunction) (left right : Token) :=
  ∃ k, origin fn left = some k ∧ origin fn right = some k

def ParentRoot (fn : CheckedFunction) (root : Token) :=
  ∃ param name, (param,name,Ty.view .mutableBytes) ∈ (functionDecl fn).params.zip fn.params ∧
    param.mode = .edit ∧ origin fn root = some param.name.toSite.key

@[simp] theorem mode_iff (a b : ParamMode) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h

theorem incoming_iff : incomingEdit fn t ↔ ParentRoot fn t := by
  unfold incomingEdit ParentRoot
  rw [Array.any_eq_true']
  simp [and_assoc]
  constructor
  · rintro ⟨p,n,_,mem,mode,rfl,ref⟩; exact ⟨p,⟨n,mem⟩,mode,ref⟩
  · rintro ⟨p,⟨n,mem⟩,mode,ref⟩; exact ⟨p,n,_,mem,mode,rfl,ref⟩

def Connects (fn : CheckedFunction) (first : Token) : Cut → Prop
  | (root,stop,start) => origin fn root = origin fn first ∧ Identical fn stop start

theorem adjacent_exact (ok : adjacent fn first root stop start = .ok ()) : Connects fn first (root,stop,start) := by
  unfold adjacent at ok
  split at ok <;> split at ok <;> try cases ok
  rename_i endpoint same
  simp at same endpoint
  exact ⟨same,by obtain ⟨k,eq⟩ := Option.isSome_iff_exists.mp endpoint.1; exact ⟨k,eq,endpoint.2 ▸ eq⟩⟩

structure Covered (types : TypeEnv) (fn : CheckedFunction) (setup : Array Stmt) (p : Partition) : Prop where
  root : ParentRoot fn p.root
  joins : ∀ cut ∈ p.cuts, Connects fn p.root cut
  extent : checkExtent types fn setup p = .ok ()
  parent : checkParent types fn p.root.toSite = .ok ()

theorem covered (ok : partition types fn setup p = .ok ()) : Covered types fn setup p := by
  unfold partition at ok
  split at ok
  · rename_i root
    simp only [pure_bind] at ok
    obtain ⟨_,cuts,rest⟩ := Vive.Core.Result.bind_ok ok
    obtain ⟨_,extent,parent⟩ := Vive.Core.Result.bind_ok rest
    refine ⟨incoming_iff.mp root,?_,extent,parent⟩
    change each p.cuts (fun c => adjacent fn p.root c.1 c.2.1 c.2.2) = .ok () at cuts
    rintro ⟨root,stop,start⟩ mem
    exact adjacent_exact (each_iff.mp cuts _ mem)
  · cases ok

abbrev Formal := ParamDecl × String × Ty

def Edits (f : Formal) := f.1.mode = .edit ∧ f.2.2 = Ty.view .mutableBytes
def Value (types : TypeEnv) (f : Formal) := f.1.mode = .value ∧ copyable types f.2.2

/-- Enumerate editable byte arguments among the checked formals.
    Each remaining argument admits ordinary value capture. -/
inductive Formals (types : TypeEnv) : List Formal → Nat → Prop where
  | nil : Formals types [] 0
  | edit (yes : Edits a) (rest : Formals types xs n) : Formals types (a :: xs) (n+1)
  | value (yes : Value types a) (rest : Formals types xs n) : Formals types (a :: xs) n

private theorem accumulate {xs : List Formal} {f : Formal → Nat → Except String (ForInStep Nat)}
    (ok : forIn xs initial f = .ok count) (take : ∀ p n next, f p n = .ok next →
      (Edits p ∧ next = .yield (n+1)) ∨ (Value types p ∧ next = .yield n)) :
    ∃ n, Formals types xs n ∧ count = initial+n := by
  induction xs generalizing initial with
  | nil => cases ok; exact ⟨0,.nil,rfl⟩
  | cons f xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨_,hit,tail⟩ := Vive.Core.Result.bind_ok ok
    rcases take _ _ _ hit with ⟨edit,rfl⟩ | ⟨plain,rfl⟩
    · obtain ⟨n,rest,same⟩ := ih tail
      exact ⟨n+1,.edit edit rest,by omega⟩
    · obtain ⟨n,rest,same⟩ := ih tail
      exact ⟨n,.value plain rest,same⟩

def paired (fn : CheckedFunction) := ((functionDecl fn).params.zip fn.params).toList

theorem parent_checked (ok : checkParent types fn site = .ok ()) : Formals types (paired fn) 1 := by
  unfold checkParent at ok
  obtain ⟨count,walk,final⟩ := Vive.Core.Result.bind_ok ok
  have one : count = 1 := by
    dsimp only at final
    split at final
    · simpa using ‹(count == 1) = true›
    · cases final
  rw [← Array.forIn_toList] at walk
  have valid : ∃ n, Formals types (paired fn) n ∧ count = 0+n := by
    apply accumulate walk
    rintro ⟨param,name,ty⟩ i next moved
    dsimp only at moved
    split at moved
    · rename_i edit
      cases moved
      exact .inl ⟨by simpa [Edits] using edit,rfl⟩
    · split at moved
      · rename_i value
        cases moved
        exact .inr ⟨by simpa [Value] using value,rfl⟩
      · cases moved
  obtain ⟨n,proof,same⟩ := valid
  have : n = 1 := by omega
  exact this ▸ proof

private theorem Formals.none (h : Formals types xs 0) : ∀ a ∈ xs, Value types a := by
  generalize hidx : 0 = n at h
  induction h with
  | nil => simp
  | edit => omega
  | value v _ ih => exact List.forall_mem_cons.mpr ⟨v,ih hidx⟩

/-- Identify the unique edit formal by its position. -/
theorem Formals.single (h : Formals types xs 1) :
    ∃ before root after, xs = before ++ root :: after ∧ Edits root ∧
      ∀ a ∈ before ++ after, Value types a := by
  generalize hidx : 1 = n at h
  induction h with
  | nil => omega
  | @edit p xs n edit tail ih =>
    have : n = 0 := by omega
    subst n
    exact ⟨[],p,xs,rfl,edit,tail.none⟩
  | @value p xs n val tail ih =>
    obtain ⟨pre,root,post,rfl,edit,values⟩ := ih hidx
    exact ⟨p :: pre,root,post,rfl,edit,List.forall_mem_cons.mpr ⟨val,values⟩⟩

end ViveProofs.Scheduling.Scope.Windows
