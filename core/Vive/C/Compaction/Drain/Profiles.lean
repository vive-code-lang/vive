-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Drain.Wrappers
import Vive.C.Compaction.Finish.Reader

/-! Typed C parameter places and control flow of the seven drain methods.
The nested iterator and its helper workers are linked in the same unit. -/
namespace Vive.C.Compaction.Drain
open Scalar (Place)
open Objects (Variable)
open Rearrange (a0 a1 a2 a3 s3 s4 s5 load)
open Into (dst)

abbrev s2 := Into.tmp
def s6 := Place.name "s6"
def s7 := Place.name "s7"
def s8 := Place.name "s8"
def resident := project a0 2
def output := project (.deref a3) 2
def inner := project s2 1
def carried := project s3 1
def inside := project s5 1
def splitArgs := [Argument.addr a0,.value a1,.value a2,.value s6]
def nextArgs := [Argument.addr s2 1,.addr dst]
def viewArgs := [Argument.value s2 1,.addr dst]
def countArgs := [Argument.addr s3 1,.addr s2]
def recoverArgs := [Argument.addr s3 1,.addr dst]
def popArgs := [Argument.addr a0 2,.addr s2]
def finishArgs := [Argument.addr a0 2,.addr dst]
def openBlock : Block := ⟨⟨.start (load s7),s4,a0⟩,"L5",some "L8"⟩

def pointer (t p : String) : Variable := ⟨t,p,true,false⟩
def shared (t : String) : Variable := ⟨t,"a0",false,true⟩
def local_ (t p : String) : Variable := ⟨t,p,false,false⟩
def recoveryParams (t : Types) := [pointer t.outer "a0",pointer "vv_buffer" "a1"]

def begin_ (t : Types) (rotate : String) : Profile where
  params := [Rearrange.buffer,Rearrange.word "a1",Rearrange.word "a2",pointer t.outer "a3"]
  locals := [local_ "vv_compact" "s4",local_ t.inner.wrapper "s5",Rearrange.word "s6",Rearrange.word "s7",Rearrange.word "s8"]
  blocks :=
    [("L0",.test (.len s6 a0) "L1" "L1"),("L1",.apply_ rotate splitArgs "L2" "L8"),
     ("L2",.test (.binary s8 .sub (load a2) (load a1)) "L3" "L3"),("L3",.test (.binary s7 .sub (load s6) (load s8)) "L4" "L4"),
     ("L4",.transfer openBlock),("L5",.test (.copy inside s4) "L6" "L6"),
     ("L6",.test (.copy output inside) "L7" "L7"),("L7",.ret true),("L8",.ret false)]

def take (t : Types) (child : String) : Profile where
  params := [pointer t.outer "a0",pointer t.inner.element "a1"]
  locals := [local_ t.inner.wrapper "s2"]
  blocks :=
    [("L0",.test (.copy inner resident) "L1" "L1"),("L1",.apply_ child nextArgs "L2" "L4"),
     ("L2",.test (.copy resident inner) "L3" "L3"),("L3",.ret true),("L4",.test (.copy resident inner) "L5" "L5"),("L5",.ret false)]

def count (t : Types) : Profile where
  params := [shared t.outerRef,pointer "uint64_t" "a1"]
  locals := [local_ t.innerRef "s2",local_ t.cursorRef "s3"]
  blocks :=
    [("L0",.jump "L1"),("L1",.test (.borrow s3 resident) "L2" "L2"),
     ("L2",.test (.measure dst (.deref s3)) "L3" "L3"),("L3",.jump "L5"),
     ("L4",.ret true),("L5",.jump "L6"),("L6",.jump "L4")]

def view (t : Types) (child : String) : Profile where
  params := [shared t.outerRef,pointer "vv_slice" "a1"]
  locals := [local_ t.innerRef "s2"]
  blocks :=
    [("L0",.test (.borrow s2 (project a0 1)) "L1" "L1"),("L1",.apply_ child viewArgs "L4" "L6"),
     ("L2",.ret true),("L3",.ret false),("L4",.jump "L5"),("L5",.jump "L2"),("L6",.jump "L7"),("L7",.jump "L3")]

def finish (t : Types) (child end_ : String) : Profile where
  params := recoveryParams t
  locals := [Rearrange.word "s2",local_ t.inner.wrapper "s3"]
  blocks :=
    [("L0",.test (.copy carried resident) "L1" "L1"),("L1",.apply_ child countArgs "L2" "L5"),
     ("L2",.test (.zero s2) "L3" "L5"),("L3",.apply_ end_ recoverArgs "L4" "L4"),
     ("L4",.ret true),("L5",.test (.copy resident carried) "L6" "L6"),("L6",.ret false)]

def destructor : Option String → Instruction
  | some d => .test (.destroy d s2) "L2" "L2"
  | none => .jump "L2"

def close (t : Types) (pop end_ : String) (drop : Option String) : Profile where
  params := recoveryParams t
  locals := [local_ t.inner.element "s2"]
  blocks :=
    [("L0",.apply_ pop popArgs "L1" "L3"),("L1",destructor drop),("L2",.jump "L0"),
     ("L3",.apply_ end_ finishArgs "L4" "L5"),("L4",.ret true),("L5",.ret false)]

end Vive.C.Compaction.Drain
