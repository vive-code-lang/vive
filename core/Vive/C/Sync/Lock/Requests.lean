-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Frame
import Vive.C.Sync.Shared.Machine
import Vive.C.Resources.Storage

/-! Represent an owned word buffer by its pointer identity, length and capacity. A pending C interaction is either a parsed vector label or one of the six shared-cell provider calls. The parameter modes identify input descriptors and writable stages, and successful replies update all descriptor fields. -/
namespace Vive.C.Sync.Lock

open Callback.Workers (Slots Cell Mode BufferOp Return)
open Native (Question)

structure Buffer (W : Type) where
  data : W
  len : W
  cap : W
  deriving DecidableEq, Repr

def Buffer.words (v : Buffer W) : Slots W V := [.word v.data,.word v.len,.word v.cap]

def empty (data : UInt64) : Buffer UInt64 := ⟨data,0,1⟩
def full (data : UInt64) : Buffer UInt64 := ⟨data,1,1⟩
def vacant : Buffer UInt64 := ⟨0,0,0⟩

def Buffer.storage (b : Buffer UInt64) : Resources.Storage :=
  ⟨if b.data = 0 then none else some b.data.toNat,b.cap.toNat,b.len.toNat,.buffer⟩

def Buffer.ofStorage (s : Resources.Storage) : Buffer UInt64 :=
  ⟨(s.pointer.getD 0).toUInt64,s.len.toUInt64,s.capacity.toUInt64⟩

inductive Kind
  | vector (op : BufferOp)
  | provider (op : Shared.Op)
  deriving DecidableEq, Repr

def vectorRef := Mode.mk .buffer true
def input := Mode.mk .buffer false
def word := Mode.mk .word false
def result := Mode.mk .word true

def Kind.modes : Kind → List Mode
  | .vector .init | .vector .release => [vectorRef]
  | .vector .put => [vectorRef,word]
  | .vector .take => [vectorRef,result]
  | .provider .create => [input,result]
  | .provider .retain | .provider .release => [word]
  | .provider .lock => [word,word,vectorRef]
  | .provider .unlock => [word,input]
  | .provider .close => [word,vectorRef]

inductive Request (W : Type) (Item : Type := W)
  | init
  | put (dest : Buffer W) (value : Item)
  | take (src : Buffer W)
  | free (src : Buffer W)
  | create (src : Buffer W)
  | retain (key : W)
  | release (key : W)
  | lock (key wait : W)
  | unlock (key : W) (src : Buffer W)
  | close (key : W)
  deriving DecidableEq, Repr

inductive Reply (W : Type) (Item : Type := W)
  | refused
  | ack
  | id (key : W)
  | buffer (desc : Buffer W)
  | item (desc : Buffer W) (value : Item)
  deriving DecidableEq, Repr

structure Event (W : Type) (Item : Type := W) where
  request : Request W Item
  reply : Reply W Item
  deriving DecidableEq, Repr

def read (s : Slots W V) (i : Nat) := s[i]?.bind Cell.word?

def readBuffer (s : Slots W V) (i : Nat) := do
  return Buffer.mk (← read s i) (← read s (i+1)) (← read s (i+2))

def operands (s : Slots W V) : Kind → Option (Request W)
  | .vector .init => some .init
  | .vector .put => do return .put (← readBuffer s 0) (← read s 3)
  | .vector .take => (readBuffer s 0).map .take
  | .vector .release => (readBuffer s 0).map .free
  | .provider .create => (readBuffer s 0).map .create
  | .provider .retain => (read s 0).map .retain
  | .provider .release => (read s 0).map .release
  | .provider .lock => do return .lock (← read s 0) (← read s 1)
  | .provider .unlock => do return .unlock (← read s 0) (← readBuffer s 1)
  | .provider .close => (read s 0).map .close

def kind (q : Question W V) : Option Kind :=
  q.saved.call.buffer.map Kind.vector <|> (Shared.named q.symbol).map Kind.provider

def decode (q : Question W V) : Option (Request W) := do
  let op ← kind q
  guard (q.modes == op.modes)
  operands q.args op

private def success (args : Slots W V) : Option (Return W V) := some ⟨.success,args⟩

def answer (args : Slots W V) : Request W → Reply W → Option (Return W V)
  | _,.refused => some ⟨.failure,args⟩
  | .retain _,.ack | .release _,.ack | .unlock ..,.ack => success args
  | .init,.buffer d | .free _,.buffer d => success d.words
  | .put _ v,.buffer d | .take _,.item d v => success (d.words ++ [.word v])
  | .create b,.id k => success (b.words ++ [.word k])
  | .lock k w,.buffer d => success (.word k :: .word w :: d.words)
  | .close k,.buffer d => success (.word k :: d.words)
  | _,_ => none

end Vive.C.Sync.Lock
