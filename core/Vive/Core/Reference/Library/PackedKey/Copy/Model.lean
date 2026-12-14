-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Copy.Region

namespace Vive.Core.Reference.Library.PackedKey.Copy.Input
open Bytes.Lanes
variable (x : Input)

def leading := Span.read x.src x.from_ x.head
def middle (i : Nat) := Span.read x.src (x.read+8*i) 8
def trailing := Span.read x.src (x.srcEnd-x.tail) x.tail
def front := if x.head=0 then x.dest else x.dest.blend (x.at_/8) (x.at_%8) x.head x.leading
def copy : Nat → Key
  | 0=>x.front
  | i+1=>(copy i).setWord (x.slot i) (x.middle i)
def body := x.copy x.groups
def finish := if x.tail=0 then x.body else x.body.blend (x.slot x.groups) 0 x.tail x.trailing
def result := if x.valid then x.finish else x.dest
def args (k : Key) := #[some (ContentKey.stored k),some (ContentKey.view x.src),word x.index,word x.start,word x.count]
def spec : Adapter.Call := ⟨x.args x.dest,x.mem,x.policy,x.groups,decide x.valid,x.args x.result,x.mem⟩

def stable (u : Key) := u.data.cells.size=x.dest.data.cells.size ∧ u.size=x.dest.size ∧ u.data.id=x.dest.data.id
theorem keep (i : Nat) : x.stable (x.copy i) := by
  induction i with
  | zero=>unfold copy front;split <;>simp [stable]
  | succ i ih=>simpa [copy,stable,Key.setWord] using ih

theorem retained : x.stable x.result := by
  unfold result finish
  split
  · split
    · exact x.keep _
    · simpa [stable,body] using x.keep x.groups
  · simp [stable]

def contents (width j : Nat) :=
  if x.at_≤j ∧ j<x.at_+width then x.src.octet (x.from_+(j-x.at_)) else x.dest.octet j

private theorem extension (lo : x.at_+old≤j) (lt : j<x.at_+old+delta_) :
    x.contents (old+delta_) j=x.src.octet (x.from_+old+(j-(x.at_+old))) := by
  unfold contents;rw [if_pos (by omega),show x.from_+(j-x.at_)=x.from_+old+(j-(x.at_+old)) by omega]
private theorem preserved (no : ¬(x.at_+old≤j ∧ j<x.at_+old+delta_)) :
    x.contents (old+delta_) j=x.contents old j := by
  unfold contents
  by_cases hit : x.at_≤j ∧ j<x.at_+old
  · rw [if_pos (by omega),if_pos hit]
  · rw [if_neg (by omega),if_neg hit]

theorem started (h : x.valid) : x.front.octet j=x.contents x.head j := by
  unfold front contents
  by_cases z : x.head=0
  · rw [if_pos z,if_neg (by omega)]
  have nz : 0<x.head := by omega
  have a:=x.sizes
  rw [if_neg z,Key.updated _ (x.headFits h nz) nz a.2.1,show 8*(x.at_/8)+x.at_%8=x.at_ by omega]
  split
  · exact Span.atByte _ (by omega) (by omega)
  · rfl

theorem copied (h : x.valid) (le : i≤x.groups) : (x.copy i).octet j=x.contents (x.head+8*i) j := by
  induction i with
  | zero=>exact x.started h
  | succ i ih=>
    have live:= (x.whole (show i<x.groups from le)).1
    have fit : x.slot i<(x.copy i).data.cells.size := by rw [(x.keep i).1];exact x.destFits h live
    have begin_ : 8*x.slot i=x.at_+(x.head+8*i) := by rw [x.address (by omega),write,Nat.add_assoc]
    rw [copy,Key.placed _ fit,show x.head+8*(i+1)=x.head+8*i+8 by omega]
    by_cases here : j/8=x.slot i
    · rw [if_pos here,x.extension (by omega) (by omega),middle,Span.atByte _ (by omega) (by omega)]
      unfold read;congr 1;omega
    · rw [if_neg here,x.preserved (by omega)];exact ih (by omega)

theorem completed (h : x.valid) : x.result.octet j=x.contents x.extra j := by
  rw [result,if_pos h,finish,extra]
  by_cases z : x.tail=0
  · rw [if_pos z,z,Nat.add_zero];exact x.copied h (Nat.le_refl _)
  have nz : 0<x.tail := by omega
  obtain ⟨small,more,eq⟩ := x.last nz
  have fit : x.slot x.groups<x.body.data.cells.size := by rw [body,(x.keep _).1];exact x.tailFits h nz
  have base : 8*x.slot x.groups=x.at_+(x.head+8*x.groups) := by rw [x.address more,write,Nat.add_assoc]
  rw [if_neg z,Key.updated _ fit nz (by omega),Nat.add_zero,base]
  by_cases here : x.at_+(x.head+8*x.groups)≤j ∧ j<x.at_+(x.head+8*x.groups)+x.tail
  · rw [if_pos here,x.extension here.1 here.2,trailing,Span.atByte _ (by omega) (by omega)]
    unfold srcEnd;congr 1;omega
  · rw [if_neg here,x.preserved here];exact x.copied h (Nat.le_refl _)

theorem byte (h : x.valid) (lt : j<x.dest.size.toNat) : x.result.octet j=x.contents x.n j := by
  rw [x.completed h]
  have cov:=x.coverage
  by_cases pad : x.extend
  · have end_:=pad.2.2.2
    unfold dstEnd at end_
    unfold contents;by_cases lo : x.at_≤j
    · rw [if_pos (by omega),if_pos (by omega)]
    · rw [if_neg (by omega),if_neg (by omega)]
  · rw [cov.2.2 pad]
end Vive.Core.Reference.Library.PackedKey.Copy.Input
