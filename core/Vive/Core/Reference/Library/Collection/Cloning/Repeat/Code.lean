-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Repeat.Model
import Vive.Core.Reference.Library.BufferRepeat.State

namespace Vive.Core.Reference.Library.Collection.Cloning.Repeat

def code : List Instr := [
  .step (.len 3 0) 1 1,.step (.bin .mulHi 5 (.reg 3) (.reg 1)) 2 2,
  .step (.cmp .eq (.reg 5) (.lit 0)) 3 7,.step (.bin .mul 4 (.reg 3) (.reg 1)) 4 4,
  .step (.init 2 (.reg 4)) 5 7,.jump 8,.step (.drop 2) 7 7,.ret false,
  .step (.cmp .eq (.reg 4) (.lit 0)) 9 10,.ret true,.step (.cmp .eq (.reg 3) (.lit 1)) 11 16,
  .step (.len 6 2) 12 12,.step (.cmp .lt (.reg 6) (.reg 4)) 13 15,
  .step (.appendSlice 2 0) 14 6,.jump 11,.jump 24,.step (.appendSlice 2 0) 17 6,
  .step (.set 7 (.reg 3)) 18 18,.step (.cmp .lt (.reg 7) (.reg 4)) 19 24,
  .step (.bin .sub 9 (.reg 4) (.reg 7)) 20 20,
  .step (.select .lt 8 (.reg 9) (.reg 7) (.reg 9) (.reg 7)) 21 21,
  .step (.extendWithin 2 (.lit 0) (.reg 8)) 22 6,.step (.len 7 2) 23 23,.jump 18,.ret true]

abbrev Shape (q : CheckedProc) := Body q code 7

namespace Request
variable (r : Request)
def initial (w n h : Option Value := none) : Slots :=
  #[r.arg,word r.copies,none,w,n,h,none,none,none,none]
def measured := r.initial (word r.width.toUInt64)
def product := r.initial (word r.width.toUInt64) none (word r.high)
def beforeInit := r.initial (word r.width.toUInt64) (word r.total.toUInt64) (word r.high)
def start := r.beforeInit.set! 2 (some (.buffer r.total #[]))
def small (k : Nat) (prev : Option Value) : Slots :=
  #[r.arg,word r.copies,some (r.prefixValue k),word r.width.toUInt64,word r.total.toUInt64,word r.high,
    prev,none,none,none]
def active (k : Nat) (extra space : Option Value) : Slots :=
  #[r.arg,word r.copies,some (r.prefixValue k),word r.width.toUInt64,word r.total.toUInt64,word r.high,
    none,word (r.width*k).toUInt64,extra,space]
end Request
end Vive.Core.Reference.Library.Collection.Cloning.Repeat
