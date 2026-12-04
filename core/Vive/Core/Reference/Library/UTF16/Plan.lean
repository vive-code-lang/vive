-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF16.Unit

/-! Plan a scalar conversion or a held low-surrogate emission,
    followed by the checked construction of one 16-bit unit. -/
namespace Vive.Core.Reference.Library.UTF16

open Collection
open Collection.Stages
open UTF8.Characters.Plan (Word front limit owner band)
namespace Plan
def hold := arg "pending"
def token (start spare : Word) := tuple [bits start,bits limit,bits spare]
def fields (pos spare : Word) (data : Option Term) := [some owner,some (token pos spare),data]
def args := fields front hold none
def relative (v : Word) := v-65536
def high (v : Word) := Adapter.Formula.bin .shr (relative v) 10 + 55296
def low (v : Word) := band (relative v) 1023 + 56320
structure Packet where
  pos : Word
  spare : Word
  value : Word
def emit (pos spare value : Word) := UTF16.accepts value (ready (Packet.mk pos spare value)) avoid
def convert (p : Word × Word) : Work Packet :=
  let (i,x) := p
  .branch (.cmp .le 65536 x) (emit i (low x) (high x)) (emit i hold x)
def first := Stages.step UTF8.Characters.Plan.first convert
def after := emit front 0 hold
def result (p : Packet) := success (fields p.pos p.spare (UTF16.term p.value))
def read : Contract :=
  let miss := refuse args
  ⟨args,.branch (.cmp .eq hold 0) (.branch (.cmp .lt front limit) (finish first result) miss) (finish after result)⟩
end Plan

end Vive.Core.Reference.Library.UTF16
