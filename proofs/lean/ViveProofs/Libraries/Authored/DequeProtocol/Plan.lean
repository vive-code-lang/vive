-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Ring.Plan

/-! Symbolic call frames for the private positions and pending replies.
    These use the ring's actual sparse backing for every resident loan. -/
namespace ViveProofs.Libraries.Authored.DequeProtocol.Plan
open Vive.Core.Reference.Library Collection

def root := Ring.Plan.ring.ref
def base := arg "base"
def size := arg "size"
def back := arg "back"
def hit := arg "found"
def start := arg "start"
def offset := arg "offset"
def mid := arg "mid"
def rem := arg "remaining"
def order := arg "order"
def role (a b c d e f : Scalar) := tuple [bits a,bits b,bits c,bits d,bits e,bits f]
def scan := role base size back hit start offset
def pending (i n : Scalar) := role base i n back start offset

def initial := Ring.Plan.split [root,none] fun a =>
  [root,role Ring.Plan.head a (Ring.Plan.len-a) 0 Ring.Plan.head 0]

def half := Adapter.Formula.binary .shr size 1
def middle := base+half
def input : Fields := [root,scan,none,none]
def lend (i n : Scalar) := success [root,none,pending i n,Sequence.loan Ring.Plan.src i]
def probe : Contract :=
  let no := refuse input
  let offer i n := Adapter.Diagram.branch (Question.has Ring.Plan.src i) (lend i n) no
  ⟨input,.branch (.cmp .eq back 0)
    (.branch (.cmp .eq size 0) no (.branch (.cmp .eq half 0) (offer middle 0) (offer middle (size-half))))
    (offer 0 size)⟩
def result : Contract :=
  let no := refuse input
  ⟨input,.branch (.cmp .eq size 0)
    (.branch (.cmp .eq back 0) (success [root,none,bits (base-start+offset),bits hit]) no) no⟩

def given : Fields := [root,pending mid rem,bits order,none]
def send (token : Term) := success [root,none,bits order,token]
def inRun (i found : Scalar) := role i rem back found start offset
def first := role base rem 0 0 start offset
def second := role 0 back 0 0 0 rem
def equal := role 0 0 0 1 0 rem
def reply (partition : Bool) : Contract :=
  let left := send (inRun base 0)
  let right := send (inRun mid 0)
  let next := send (inRun (base+1) 0)
  let last flag := Adapter.Diagram.branch (Question.cmp .eq order 0)
    (send (inRun (base+1) flag)) (send (inRun base flag))
  ⟨given,if partition then
    .branch (.cmp .eq order 0)
      (.branch (.cmp .eq back 0) (.branch (.cmp .eq rem 0) left left) (send first))
      (.branch (.cmp .eq back 0) (.branch (.cmp .eq rem 0) next right) (send second))
  else
    .branch (.cmp .le order 2)
      (.branch (.cmp .eq back 0)
        (.branch (.cmp .eq rem 0) (.branch (.cmp .eq order 1) (last 1) (last 0))
          (.branch (.cmp .lt order 2) right left))
        (.branch (.cmp .eq order 1) (send equal) (.branch (.cmp .eq order 0) (send second) (send first))))
      (refuse given)⟩

end ViveProofs.Libraries.Authored.DequeProtocol.Plan
