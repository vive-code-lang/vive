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
def continuations (v : Word) := Question.cmp .eq (band v 192) 128
def header (v : Word) : Work (Word × Nat) :=
  .branch (.cmp .lt v 128) (ready (v,0)) <|
  .branch (.cmp .lt v 224) (ready (band v 31,1)) <|
  .branch (.cmp .lt v 240) (ready (band v 15,2)) (ready (band v 7,3))
def valid_ (x : Word) (y z : Tree α) :=
  Adapter.Diagram.branch (.cmp .le x 1114111) (.branch (.cmp .le 55296 x) (.branch (.cmp .lt 57343 x) y z) y) z
def accept (pos x : Word) : Result_ := valid_ x (ready (pos,x)) avoid
def forward : Nat → Word → Word → Result_
  | 0,p,x => accept p x
  | n+1,p,x => Stages.step (read p) fun y => forward n (p+1) (append x y)
def first := Stages.step (read front) fun v => Stages.step (header v) fun q => forward q.2 (front+1) q.1
def lastPos := limit-1
def add (acc v : Word) (off : Nat) := combine acc (shift v off)
def lastHeader (pos acc byte : Word) (off : Nat) :=
  Stages.step (header byte) fun h => accept pos (add acc h.1 off)
def backward (pos acc byte : Word) (off : Nat) : Nat → Result_
  | 0 => .branch (continuations byte) avoid (lastHeader pos acc byte off)
  | n+1 => .branch (continuations byte)
    (Stages.step (read (pos-1)) fun b => backward (pos-1) (add acc (band byte 63) off) b (off+6) n)
    (lastHeader pos acc byte off)
def last := Stages.step (read lastPos) fun v =>
  Adapter.Diagram.branch (.cmp .lt v 128) (accept lastPos v) (backward lastPos 0 v 0 3)
def decode (back : Bool) := if back then last else first
def advance (idx back : Bool) : Contract :=
  let input := Plan.args idx
  ⟨input,.branch (.cmp .lt front limit)
    (finish (decode back) (fun d => out idx back d.1 d.2))
    (refuse input)⟩
end Plan

end Vive.Core.Reference.Library.UTF8.Characters
