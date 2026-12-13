-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Views.Plan
import Vive.Core.Reference.Library.Collection.Stages

/-! A character iterator holds the initial byte base and a
    remaining interval. Its forward decoder reads the width
    indicated by the header. Its backward decoder accumulates
    the low six bits until it reaches that header. -/
namespace Vive.Core.Reference.Library.UTF8.Characters

open Collection
open Collection.Stages
namespace Plan
abbrev Word := Collection.Scalar
abbrev Result_ := Work (Word × Word)
def base := arg "base"
def front := arg "front"
def limit := arg "limit"
def owner := Views.Plan.holder .string
def token (i j : Word) := tuple [bits base,bits i,bits j]
def scalar (x : Word) := tuple [bits x]
def fields (idx : Bool) (t : Term) (i v : Option Term) :=
  [some owner,some t] ++ (if idx then [i] else []) ++ [v]
def args (idx : Bool) := fields idx (token front limit) none none
def out (idx back : Bool) (pos code : Word) :=
  let value := scalar code
  let item := if back then pos else front
  let cursor := if back then token front pos else token pos limit
  Collection.success (fields idx cursor (bits (item-base)) value)
def read (pos : Word) := Stages.check (Views.Plan.has .string pos) (Views.Plan.fetch .string pos)
def band (n : Word) (mask : UInt64) := Adapter.Formula.bin .band n (.lit mask)
def shift (n : Word) (count : Nat) := Adapter.Formula.bin .shl n (.lit count.toUInt64)
def combine (x y : Word) := Adapter.Formula.bin .bor x y
def append (x y : Word) := combine (shift x 6) (band y 63)
def valid_ (x : Word) (y z : Tree α) :=
  Adapter.Diagram.branch (.cmp .le x 1114111) (.branch (.cmp .le 55296 x) (.branch (.cmp .lt 57343 x) y z) y) z
def accept (pos x : Word) : Result_ := valid_ x (ready (pos,x)) avoid

-- Each of the three unrolled steps tests its own threshold. The two
-- impossible combinations have no output frame.
def tails (v : Word) : Work Nat :=
  .branch (.cmp .lt v 128) (ready 0) <|
  .branch (.cmp .le 128 v)
    (.branch (.cmp .le 224 v) (.branch (.cmp .le 240 v) (ready 3) (ready 2))
      (.branch (.cmp .le 240 v) avoid (ready 1))) avoid
def mask : Nat → UInt64 | 0 => 31 | 1 => 1023 | _ => 32767
def forward : Nat → Nat → Word → Word → Result_
  | 0,_,p,x => accept p x
  | n+1,j,p,x => Stages.step (read p) fun y =>
      forward n (j+1) (p+1) (append (band x (mask j)) y)
def first := Stages.step (read front) fun v => Stages.step (tails v) fun n => forward n 0 (front+1) v

def add (acc v : Word) (off : Nat) := combine acc (shift v off)
def backThird (pos acc : Word) :=
  Stages.step (read pos) fun v =>
  Adapter.Diagram.branch (.cmp .le 192 v) (accept pos (add acc (band v 15) 12))
    (Stages.step (read (pos-1)) fun h => accept (pos-1) (add (add acc (band v 63) 12) (band h 7) 18))
def backSecond (pos acc : Word) :=
  Stages.step (read pos) fun v =>
  let code := add acc (band v 63) 6
  Adapter.Diagram.branch (.cmp .lt v 192) (backThird (pos-1) code) (accept pos code)
def lastPos := limit-1
def last := Stages.step (read lastPos) fun v =>
  Adapter.Diagram.branch (.cmp .lt v 128) (accept lastPos v) (backSecond (lastPos-1) (band v 63))
def decode (back : Bool) := if back then last else first
def advance (idx back : Bool) : Contract :=
  let input := Plan.args idx
  ⟨input,.branch (.cmp .lt front limit)
    (finish (decode back) (fun d => out idx back d.1 d.2))
    (refuse input)⟩
end Plan

end Vive.Core.Reference.Library.UTF8.Characters
