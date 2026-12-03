-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Prototypes.Partition

/-! The accumulated prototype list follows manifest order and then
    declaration order. Every queued declaration has a typed header. -/
namespace ViveProofs.Effects.Package.Prototypes
open Vive.Surface Vive.Surface.Package
open Vive.Core.Result (bind_ok)

def collect (s : Scope) (file : InputFile) :=
  match file.parsed, s.module? file.module with
  | some src, .ok m => src.declarations.toList.filterMap (signature? m file.disk)
  | _, _ => []

def Complete (s : Scope) (file : InputFile) :=
  ∀ u m, file.parsed = some u → s.module? file.module = .ok m → Valid m file.disk u.declarations.toList

theorem appended (pass : LocalUnits.append i env deps before file = .ok out) :
    out.prototypes.toList = before.prototypes.toList ++ collect i.scope file ∧ Complete i.scope file := by
  unfold LocalUnits.append at pass
  cases read : file.parsed <;> rw [read] at pass
  · cases pass; simp [collect,Complete,read]
  obtain ⟨m,own,pass⟩ := bind_ok pass
  obtain ⟨_,_,pass⟩ := bind_ok pass
  obtain ⟨ds,classified,pass⟩ := bind_ok pass
  obtain ⟨_,_,pass⟩ := bind_ok pass
  cases pass
  obtain ⟨_,order,valid⟩ := partition classified
  refine ⟨?_,?_⟩
  · simpa [collect,read,own] using order
  intro u owner hs hm
  cases Option.some.inj (read.symm.trans hs)
  cases Except.ok.inj (own.symm.trans hm)
  exact valid

private theorem sequence (run : (xs : List InputFile).foldlM (LocalUnits.append i env deps) start = .ok out) :
    out.prototypes.toList = start.prototypes.toList ++ xs.flatMap (collect i.scope) ∧ ∀ file ∈ xs, Complete i.scope file := by
  induction xs generalizing start with
  | nil => cases run; simp
  | cons f fs ih =>
    obtain ⟨_,act,rest⟩ := bind_ok run
    obtain ⟨add,typed⟩ := appended act
    obtain ⟨later,valid⟩ := ih rest
    exact ⟨by rw [later,add,List.append_assoc,List.flatMap_cons],List.forall_mem_cons.mpr ⟨typed,valid⟩⟩

theorem queued (ok : LocalUnits.load i env deps required = .ok out) :
    out.prototypes.toList = i.units.toList.flatMap (collect i.scope) ∧ ∀ file ∈ i.units, Complete i.scope file := by
  unfold LocalUnits.load at ok
  rw [←Array.foldlM_toList] at ok
  obtain ⟨order,valid⟩ := sequence ok
  exact ⟨order,fun _ mem => valid _ (Array.mem_toList.mpr mem)⟩

structure Original (i : Inputs) (m : Interface) (file : InputFile) (d : Decl) (f : FunctionDecl) : Prop where
  acquired : file ∈ i.units
  owner : i.scope.module? file.module = .ok m
  declaration : ∃ u, file.parsed = some u ∧ d ∈ u.declarations
  prototype : Candidate m d f

def provided (m : Interface) (file : InputFile) (d : Decl) (f : FunctionDecl) (r : TypeRef) : Prototype :=
  ⟨m,file.disk,Collection.header d f r⟩

theorem enqueued (ok : LocalUnits.load i env deps required = .ok out) (src : Original i m file d f) :
    ∃ r, f.result = some r ∧ Collection.Typed f ∧ provided m file d f r ∈ out.prototypes := by
  obtain ⟨seq,done_⟩ := queued ok
  obtain ⟨u,read,hit⟩ := src.declaration
  obtain ⟨_,decl⟩ := done_ _ src.acquired u m read src.owner _ (Array.mem_toList.mpr hit) f src.prototype
  obtain ⟨r,ty,known,rfl⟩ := Collection.declared decl
  have row : signature? m file.disk d = some (provided m file d f r) := by
    simp [signature?,candidate_iff.mpr src.prototype,decl,provided,Except.toOption]
  refine ⟨r,ty,known,?_⟩
  rw [←Array.mem_toList,seq]
  refine List.mem_flatMap.mpr ⟨file,Array.mem_toList.mpr src.acquired,?_⟩
  rw [collect,read,src.owner]
  exact List.mem_filterMap.mpr ⟨d,Array.mem_toList.mpr hit,row⟩

end ViveProofs.Effects.Package.Prototypes
