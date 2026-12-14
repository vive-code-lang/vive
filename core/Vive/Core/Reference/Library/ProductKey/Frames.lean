-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ProductKey.Model
import Vive.Core.Reference.Library.Call

namespace Vive.Core.Reference.Library.ProductKey
open Machine Adapter

def loan (f : Field X) (x : X) := some (ContentKey.view (f.project x))
def blank (n : Nat) : Slots := Array.replicate n none

section
variable [ContentKey X] {fmt : Layout X} {a : Field X} {x : X} {s t : Slots} {i j k : Nat}

theorem read (hit : fmt.fields[i]? = some a) (root : s[j]? = some (some (ContentKey.view x))) :
    readPlace s j ⟨true,[i]⟩ = .ok (a.stored x) := by
  simp [readPlace,readRoot,liveAt,root,ContentKey.view,fmt.stored,readFields,
    List.getElem?_map,hit,bind,Except.bind,pure,Except.pure]

theorem visible (s t : Slots) : Prefix s (s++t) := by
  simp [Prefix,← Array.length_toList]

theorem writeExtra (s t : Slots) (k : Nat) (v) :
    (s++t).set! (s.size+k) v = s++t.set! k v := by
  simp [Array.set!_eq_setIfInBounds,Nat.add_sub_cancel_left]

theorem writeFirst (s t : Slots) (j : Nat) (lt : j<s.size) (v) :
    (s++t).set! j v = s.set! j v ++ t := by
  simp [Array.set!_eq_setIfInBounds,lt]

theorem borrow (hit : fmt.fields[i]? = some a) (root : s[j]? = some (some (ContentKey.view x))) :
    runOp pol (s++t) m (.borrow (s.size+k) j ⟨true,[i]⟩) = .ok ⟨true,s++t.set! k (loan a x),m⟩ := by
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp root
  have got := read hit (((visible s t).get j lt).trans root)
  simp only [runOp,got,writeExtra,loan,Field.stored,ContentKey.view,bind,Except.bind,pure,Except.pure]

theorem readExtra (s t : Slots) (k : Nat) (v) (hit : t[k]?=some v) :
    (s++t)[s.size+k]! = v := by
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_append_right,Nat.add_sub_cancel_left,hit]

theorem writeSame (s : Slots) (k : Nat) (v) (hit : s[k]?=some v) : s.set! k v = s := by
  obtain ⟨lt,val⟩ := Array.getElem?_eq_some_iff.mp hit
  simp [←val,Array.set!_eq_setIfInBounds,Array.setIfInBounds,lt]

theorem reset (i n : Nat) (v) : ((blank n).set! i v).set! i none = blank n := by
  simp [blank,Array.set!_eq_setIfInBounds,Array.setIfInBounds_setIfInBounds]

end

def charge (steps : Nat) (f t : Cost) : Cost :=
  ⟨steps+f.fixed+t.fixed, max f.rate t.rate⟩

theorem charged (f t : Cost) (n u v : Nat) :
    n + f.bound u + t.bound v ≤ (charge n f t).bound (u+v) := by
  have a := Nat.mul_le_mul_right u (Nat.le_max_left f.rate t.rate)
  have b := Nat.mul_le_mul_right v (Nat.le_max_right f.rate t.rate)
  simp only [Cost.bound,charge,Nat.mul_add]
  omega

theorem current {fs tail : List (Field X)} (cursor : fs.drop i = a::tail) : fs[i]?=some a := by
  simpa using congrArg List.head? cursor

theorem following {fs tail : List (Field X)} (cursor : fs.drop i = a::tail) : fs.drop (i+1)=tail := by
  rw [←List.tail_drop,cursor];rfl

theorem assigned (t : Slots) (h : i<t.size) (v) : (t.set! i v)[i]? = some v := by
  simp [Array.set!_eq_setIfInBounds,h]

theorem number (s t : Slots) (hit : s[j]?=some (word v)) :
    readArg (s++t) (.reg j)=.ok v := by
  obtain ⟨h,_⟩ := Array.getElem?_eq_some_iff.mp hit
  simp [readArg,liveAt,(visible s t).get _ h,hit,word,bind,Except.bind,pure,Except.pure]

end Vive.Core.Reference.Library.ProductKey
