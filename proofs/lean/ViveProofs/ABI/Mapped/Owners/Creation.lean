-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Accounting

/-! The paired creation operations branch together under the reached
policy decision. For an initializer list, all incoming words are
live before C evaluates the compound literal. -/
namespace ViveProofs.ABI.Mapped.Owners

open Vive.Core Native.MappedC.Bodies Native.MappedC.Owners
open Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Flavor Buffer Data Ledger Allocator)
open ABI.Mapped.Bodies (Holds Rep)

open Vive.C.Mapped.Owners (Hook Setup Operation put)
variable {policy : RunPolicy} {alloc : Allocator} {cells : Cells} {slots : Slots} {l : Ledger} {mem : Memory}
variable {related : Vive.C.Mapped.Owners.Buffer → Reference.Value → Prop} {d : Nat} {y n : String}

inductive Created (l : Ledger) (m : Memory) (cs : Cells) (s : Slots) (kind : Hook) (size : UInt64)
    (d : Nat) (y n : String) (related : Vive.C.Mapped.Owners.Buffer → Reference.Value → Prop) (source : Result Effect)
    (native : Option (Point × Ledger)) : Prop where
  | refused (cost : Granted kind size l book m mid false)
      (logical : source = .ok ⟨false,s,mid⟩) (actual : native = some (⟨n,cs⟩,book))
  | issued (cost : Granted kind size l book m mid true)
      (logical : source = .ok ⟨true,s.set! d (some v),grant true mid⟩)
      (actual : native = some (⟨y,put cs d buf⟩,book)) (values : related buf v)

theorem zeroes {mode : Setup} (paired : Paired l mem) (valid : mode.valid size.toNat)
    (a : Body.word cells x = some size) (b : readArg slots x = .ok size)
    (sync : Agrees policy alloc l mode.flavor size)
    (rep : ∀ id, related (mode.apply (Vive.C.Mapped.Owners.fresh mode.flavor id size.toNat))
      (.owner id (Array.replicate size.toNat 0))) :
    Created l mem cells slots mode.flavor size d y n related (runOp policy slots mem (.alloc d x))
      ((Operation.allocate mode d x y n).execute .specified alloc l cells) := by
  obtain ⟨ok,mid,book,logical,actual,grant_⟩ := request paired sync
  cases ok
  · refine .refused grant_ ?_ ?_
    · simp [runOp,b,newOwner,logical,bind,Except.bind,pure,Except.pure]
    · simp [Operation.execute,Vive.C.Mapped.Owners.Helpers.specified,a,actual]
  · refine .issued grant_ ?_ ?_ (rep mid.owners)
    · simp [runOp,b,newOwner,logical,grant,bind,Except.bind,pure,Except.pure]
    · simp [Operation.execute,Vive.C.Mapped.Owners.Helpers.specified,a,actual,guard,valid]

private theorem joined (held : Holds schema space mem row cells slots) (xs : List Arg)
    (live : ∀ x ∈ xs, hasWord row x) :
    ∃ vs, (xs.mapM (Body.word cells)) = some vs ∧ xs.mapM (readArg slots) = .ok vs ∧ vs.length = xs.length := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons a as ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp live
    obtain ⟨v,seen,read⟩ := held.wordAt first
    obtain ⟨tail,copy,from_,len⟩ := ih rest
    exact ⟨v :: tail,by simp [List.mapM_cons,seen,copy],
      by simp [List.mapM_cons,read,from_,bind,Except.bind,pure,Except.pure],by simp [len]⟩

theorem gather (held : Holds schema space mem row cells slots) (xs : List Arg)
    (live : ∀ x ∈ xs, hasWord row x) :
    ∃ data, xs.toArray.mapM (Body.word cells) = some data ∧ xs.toArray.mapM (readArg slots) = .ok data ∧
      data.size = xs.length := by
  obtain ⟨vs,phys,logical,size⟩ := joined held xs live
  rw [List.mapM_toArray,List.mapM_toArray,phys,logical]
  exact ⟨vs.toArray,rfl,rfl,by simp [size]⟩

theorem supply (paired : Paired l mem) (held : Holds schema space mem row cells slots) (xs : List Arg)
    (live : ∀ x ∈ xs, hasWord row x) (fit : xs.length.toUInt64.toNat = xs.length)
    (sync : Agrees policy alloc l .copy xs.length.toUInt64)
    (rep : ∀ (data : Array UInt64), data.size = xs.length → ∀ id,
      related (Vive.C.Mapped.Owners.supplied data id) (.owner id data)) :
    Created l mem cells slots .copy xs.length.toUInt64 d y n related (runOp policy slots mem (.fromWords d xs))
      ((Operation.fromWords d xs y n).execute .specified alloc l cells) := by
  obtain ⟨data,a,b,len⟩ := gather held xs live
  obtain ⟨ok,mid,book,logical,actual,grant_⟩ := creation (Vive.C.Mapped.Owners.supplied data) paired sync
  rw [fit] at logical
  have size : data.size = xs.length.toUInt64.toNat := len.trans fit.symm
  cases ok
  · refine .refused grant_ ?_ ?_
    · simp [runOp,newOwner,logical,bind,Except.bind,pure,Except.pure]
    · simp [Operation.execute,Vive.C.Mapped.Owners.Helpers.specified,a,Vive.C.Mapped.Owners.from_exact size,actual]
  · refine .issued grant_ ?_ ?_ (rep data len mid.owners)
    · simp [runOp,b,newOwner,logical,grant,bind,Except.bind,pure,Except.pure]
    · simp [Operation.execute,Vive.C.Mapped.Owners.Helpers.specified,a,Vive.C.Mapped.Owners.from_exact size,actual]

end ViveProofs.ABI.Mapped.Owners
