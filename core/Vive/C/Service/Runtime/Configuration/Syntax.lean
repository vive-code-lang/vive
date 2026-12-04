-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Runtime.Observation

/-!
# Native launch flags in a service process

The runtime stores six independent option bits, an identity bit
and two unsigned fields. Reconfiguring a process resets the
option bits and leaves the old bank and epoch behind the cleared
identity bit.
-/
namespace Vive.C.Service.Runtime.Configuration

open Vive.Runtime.Service (RunOptions)

structure State where
  branch : Bool := false
  cancel : Bool := false
  ack : Bool := false
  deliver : Bool := false
  channelIO : Bool := false
  failAll : Bool := false
  denyIdentity : Bool := false
  bank : UInt64 := 0
  epoch : UInt64 := 0

def State.view (s : State) : RunOptions :=
  {allocation := !s.failAll,branch := s.branch,cancel := s.cancel,ack := s.ack,deliver := s.deliver,channelIO := s.channelIO,
   deny := if s.denyIdentity then some (s.bank.toNat,s.epoch.toNat) else none}

inductive Bit where
  | branch | cancel | ack | deliver | channelIO | failAll | denyIdentity
  deriving DecidableEq, Repr

abbrev Assignment := Bit × Bool

def State.put (s : State) : Assignment → State
  | (.branch,b) => {s with branch := b}
  | (.cancel,b) => {s with cancel := b}
  | (.ack,b) => {s with ack := b}
  | (.deliver,b) => {s with deliver := b}
  | (.channelIO,b) => {s with channelIO := b}
  | (.failAll,b) => {s with failAll := b}
  | (.denyIdentity,b) => {s with denyIdentity := b}

def State.deny (s : State) (bank epoch : UInt64) := {s with denyIdentity := true,bank,epoch}

abbrev Flag := String × Assignment

structure Decimal where
  low : UInt32
  high : UInt32
  base : Nat
  deriving DecidableEq, Repr

def Decimal.standard : Decimal := ⟨48,57,10⟩

structure Kernel where
  initial : List Assignment
  flags : List Flag
  denial : String
  decimal : Decimal
  deriving DecidableEq, Repr

def Kernel.standard : Kernel where
  initial := [(.branch,true),(.cancel,false),(.ack,true),(.deliver,true),(.channelIO,true),(.failAll,false),(.denyIdentity,false)]
  flags := [("--allocation-fails",.failAll,true),("--branch-false",.branch,false),
            ("--cancel",.cancel,true),("--lost-ack",.ack,false),
            ("--undelivered",.deliver,false),("--channel-io-error",.channelIO,false)]
  denial := "--deny"
  decimal := .standard

def Kernel.reset (k : Kernel) (before : State) := k.initial.foldl State.put before

theorem resets (s : State) : (Kernel.standard.reset s).view = {} := rfl

end Vive.C.Service.Runtime.Configuration
