-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Drain.Wrappers

/-! Typed C parameter places and control flow of the drain methods.
The drain shares the endpoint and observation profiles of a consuming iterator. -/
namespace Vive.C.Compaction.Drain
open Scalar (Place)
open Objects (Variable)
open Rearrange (a0 a1 a2 a3 s3 s4 s5 load)
open Into (dst)

abbrev s2 := Into.tmp
def s6 := Place.name "s6"
def s7 := Place.name "s7"
abbrev resident := Into.resident
def output := project (.deref a3) 1
def splitArgs := [Argument.addr a0,.value a1,.value a2,.value s5]
def popArgs := [Argument.addr a0 1,.addr s2]
def finishArgs := [Argument.addr a0 1,.addr dst]
def openBlock : Block := ⟨⟨.start (load s6),s4,a0⟩,"L5",some "L7"⟩
def closeBlock : Block := ⟨⟨.stop false,s2,dst⟩,"L4",some "L5"⟩

def pointer (t p : String) : Variable := ⟨t,p,true,false⟩
def local_ (t p : String) : Variable := ⟨t,p,false,false⟩
def recoveryParams (t : Types) := [pointer t.cursor.wrapper "a0",pointer "vv_buffer" "a1"]

def begin_ (t : Types) (rotate : String) : Profile where
  params := [Rearrange.buffer,Rearrange.word "a1",Rearrange.word "a2",pointer t.cursor.wrapper "a3"]
  locals := [local_ "vv_compact" "s4",Rearrange.word "s5",Rearrange.word "s6",Rearrange.word "s7"]
  blocks :=
    [("L0",.test (.len s5 a0) "L1" "L1"),("L1",.apply_ rotate splitArgs "L2" "L7"),
     ("L2",.test (.binary s7 .sub (load a2) (load a1)) "L3" "L3"),("L3",.test (.binary s6 .sub (load s5) (load s7)) "L4" "L4"),
     ("L4",.transfer openBlock),("L5",.test (.copy output s4) "L6" "L6"),("L6",.ret true),("L7",.ret false)]

def finish (t : Types) : Profile where
  params := recoveryParams t
  locals := [local_ "vv_compact" "s2",Rearrange.word "s3"]
  blocks :=
    [("L0",.test (.copy s2 resident) "L1" "L1"),("L1",.test (.measure s3 s2) "L2" "L2"),
     ("L2",.test (.zero s3) "L3" "L5"),("L3",.transfer closeBlock),
     ("L4",.ret true),("L5",.test (.copy resident s2) "L6" "L6"),("L6",.ret false)]

def destructor : Option String → Instruction
  | some d => .test (.destroy d s2) "L2" "L2"
  | none => .jump "L2"

def close (t : Types) (pop end_ : String) (drop : Option String) : Profile where
  params := recoveryParams t
  locals := [local_ t.cursor.element "s2"]
  blocks :=
    [("L0",.apply_ pop popArgs "L1" "L3"),("L1",destructor drop),("L2",.jump "L0"),
     ("L3",.apply_ end_ finishArgs "L4" "L5"),("L4",.ret true),("L5",.ret false)]

def s1 := Place.name "s1"
def closeArgs := [Argument.addr a0 1,.addr s1]
def discardAll (t : Types) (close drop : String) : Profile where
  params := [pointer t.cursor.wrapper "a0"]
  locals := [local_ "vv_buffer" "s1"]
  blocks := [("L0",.apply_ close closeArgs "L1" "L0"),("L1",.test (.destroy drop s1) "L2" "L2"),("L2",.ret true)]

end Vive.C.Compaction.Drain
