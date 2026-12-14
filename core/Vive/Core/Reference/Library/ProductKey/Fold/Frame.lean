-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ProductKey.Frames

namespace Vive.Core.Reference.Library.ProductKey.Fold
open Machine ContentKey
variable [ContentKey X] {fmt : Layout X} (a : Field X) (x : X) (i n : Nat)

def temp (a : Field X) (x : X) (i n : Nat) := (blank n).set! i (loan a x)

omit [ContentKey X] in
private theorem active (lt : i<n) : (temp a x i n)[i]?=some (loan a x) :=
  assigned (blank n) (by simpa [blank]) _

theorem load (hit : fmt.fields[i]?=some a) :
    runOp pol (args x s++blank n) m (.borrow (2+i) 0 ⟨true,[i]⟩)=
      .ok ⟨true,args x s++temp a x i n,m⟩ :=
  borrow (s:=args x s) hit rfl

theorem feed (lt : i<n) :
    ([2+i,1].map fun j => (args x s++temp a x i n)[j]!).toArray = args (a.project x) s := by
  let t := temp a x i n
  have ref : (args x s++t)[2+i]! = loan a x := readExtra (args x s) t i _ (active a x i n lt)
  have val : (args x s++t)[1]! = word s := (visible _ _).read 1 (by simp [args])
  change #[(args x s++t)[2+i]!, (args x s++t)[1]!] = _
  rw [ref,val]; rfl

private theorem put2 (base : Slots) (r s) (u v : Option Value) :
    restoreArgs base [r,s] #[u,v] = (base.set! r u).set! s v := rfl

theorem restore (lt : i<n) :
    restoreArgs (args x s++temp a x i n) [2+i,1] (args (a.project x) v)=
      args x v++temp a x i n := by
  let t := temp a x i n
  have keep : (args x s++t).set! (2+i) (loan a x) = args x s++t := by
    rw [show 2=(args x s).size from rfl,writeExtra,writeSame _ _ _ (active a x i n lt)]
  change restoreArgs (args x s++t) _ #[loan a x,word v] = _
  rw [put2,keep,writeFirst _ _ 1 (by simp [args])]
  rfl

theorem release :
    runOp pol (args x s++temp a x i n) m (.endLoans [2+i])=.ok ⟨true,args x s++blank n,m⟩ := by
  have h : (args x s++temp a x i n).set! (2+i) none = args x s++blank n := by
    rw [show 2=(args x s).size from rfl,writeExtra,temp,reset]
  simp only [runOp,List.foldl_cons,List.foldl_nil,h,pure,Except.pure]

end Vive.Core.Reference.Library.ProductKey.Fold
