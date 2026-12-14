-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Model
import Vive.Core.Reference.Library.WordSet.Directory.Operations

/-! Initialization first requests sparse storage, then the
    directory. A denial of the second request releases the
    empty sparse backing and retains both attempt records. -/
namespace Vive.Core.Reference.Library.WordSet.Alloc

open Adapter
open WordDeque (Image)
structure Input where
  cap : Nat
  fits : cap≤limit
  mem : Memory
  policy : RunPolicy

def charge (m : Memory) (n : Nat) := {m with held := m.held-n}
def directory (x : Input) := Reference.request x.policy x.mem (words x.cap)
def stamped (m : Memory) := {m with owners := m.owners+1}
def dir (x : Input) := Directory.blank x.cap (directory x).2.owners
def after (x : Input) := if (directory x).1 then stamped (directory x).2 else (directory x).2
def sparse (x : Input) := Reference.request x.policy x.mem x.cap
def next (x : Input) := {x with mem := (sparse x).2}
def table (x : Input) (K : Type := UInt64) [Key K] : Table K := Table.blank x.cap (directory (next x)).2.owners
def ok (x : Input) := (sparse x).1 && (directory (next x)).1
def final (x : Input) :=
  if (sparse x).1 then if (directory (next x)).1 then after (next x) else charge (after (next x)) x.cap else (sparse x).2
def args (x : Input) := #[none,none,word x.cap.toUInt64,none]
def output (x : Input) :=
  if ok x then #[some (Image.empty x.cap).storage,some (dir (next x)).owner,word x.cap.toUInt64,word (mask x.cap)] else args x
def spec (x : Input) : Call := ⟨args x,x.mem,x.policy,0,ok x,output x,final x⟩
theorem empty (c id : Nat) : (Table.blank c id).row=Image.empty c := rfl
theorem valid (x : Input) : (table x).Valid := Table.initial x.fits _
theorem backed (x : Input) : (table x).dir=dir (next x) := rfl

theorem charged (policy : RunPolicy) (m : Memory) (n : Nat) :
    (Reference.request policy m n).2.held=m.held+(if (Reference.request policy m n).1 then n else 0) := by
  unfold Reference.request
  split
  · rename_i h; cases beq_iff_eq.mp h; rfl
  · dsimp only; split <;> rfl
theorem held (x : Input) : (final x).held=x.mem.held+(if ok x then 4*x.cap else 0) := by
  have a := charged x.policy x.mem x.cap
  change (sparse x).2.held=x.mem.held+(if (sparse x).1 then x.cap else 0) at a
  have b := charged x.policy (sparse x).2 (words x.cap)
  change (directory (next x)).2.held=(sparse x).2.held+(if (directory (next x)).1 then words x.cap else 0) at b
  rw [a] at b
  cases u : (sparse x).1 <;> cases v : (directory (next x)).1 <;>
    simp [final,after,ok,u,v,charge,stamped,b,a,words,dirs] <;> omega

theorem alloc (x : Input) (pos : readArg f a=.ok (words x.cap).toUInt64) :
    runOp x.policy f x.mem (.alloc i a) =
      .ok ⟨(directory x).1,if (directory x).1 then f.set! i (some (dir x).owner) else f,after x⟩ := by
  simp only [runOp,pos,bind,Except.bind,UInt64.toNat_ofNat_of_lt' (WordSet.fits x.fits),newOwner,dir,Directory.owner,
    Directory.fresh,after,directory]
  cases Reference.request x.policy x.mem (words x.cap) with | mk ok m => cases ok <;> rfl

theorem init (x : Input) (pos : readArg f a=.ok x.cap.toUInt64) :
    runOp x.policy f x.mem (.sinit i a) =
      .ok ⟨(sparse x).1,if (sparse x).1 then f.set! i (some (Image.empty x.cap).storage) else f,(sparse x).2⟩ := by
  simp only [runOp,pos,bind,Except.bind,UInt64.toNat_ofNat_of_lt' (cap_fit x.fits),Image.storage,Image.empty_cells,sparse]
  cases Reference.request x.policy x.mem x.cap with | mk ok m => cases ok <;> rfl
theorem release (h : liveAt f i = .ok (Image.empty cap).storage) :
    runOp policy f m (.releaseEmpty i)=.ok ⟨true,f.set! i none,charge m cap⟩ := by
  simp only [runOp,h,Image.storage,Image.size,bind,Except.bind]; rfl

end Vive.Core.Reference.Library.WordSet.Alloc
