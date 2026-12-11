-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Cooperative.Select
import Vive.Core.Reference.Library.Dialogue.Stages
import Vive.Core.Reference.Interleaving.CallTree.Caller

/-! The public scalar client builds both jobs from its input.
    It observes the two tagged results on launch, or
    recovers the input on refusal, then retires the token. -/
namespace Vive.Core.Reference.Library.TaskPair.Client

open Dialogue (Method Cell Cells Target itemAt wordAt)
open Interleaving.CallTree (Selection select? serial)
open Cooperative (status)
open TaskGroup (Atomic atomic?)
def args (w : UInt64) : Slots := #[word w,none]
def result (w v : UInt64) : Slots := #[word w,word v]

def input (n : Nat) : Cells := #[wordAt n 0,.vacant]
def unused : Cells := #[.vacant]
def available (n : Nat) : Cells := #[itemAt n 0]
def packJob (n : Nat) := Adapter.Payload.tuple (W := Dialogue.Scalar) (V := Dialogue.Key) [.word (.ref (.slot (n,0)))]
def pairArgs (n : Nat) : Cells := #[itemAt n 0,.object (packJob (n+1)),.object (packJob (n+1)),.vacant,.vacant]
def tagged (good : Bool) (value : Adapter.Payload Dialogue.Scalar Dialogue.Key) : Cell :=
  .object (.tuple [.word (.lit (if good then 0 else 1)),value])

structure Values where
  hit : UInt64
  miss : UInt64
  extra : UInt64

def Values.right (v : Values) (ok : Bool) := if ok then v.hit else v.miss

def Values.paired (v : Values) (ok : Bool) : Cells :=
  #[itemAt 1 0,.vacant,.vacant,tagged ok (packJob 2),tagged ok (.word (.lit (v.right ok)))]

def Values.reply (v : Values) (ran ok : Bool) : Cells := if ran then v.paired ok else pairArgs 1

def Values.code (v : Values) (ran ok : Bool) : Dialogue.Scalar :=
  let w := Dialogue.Scalar.slot (3,0)
  if !ran then w else if ok then .add w (.lit v.hit) else .add (.add w (.lit v.extra)) (.lit v.miss)

def Values.out (v : Values) (ran ok : Bool) : Cells := #[wordAt 3 0,.word (.ref (v.code ran ok))]

def Values.answer (v : Values) (ran : Bool) (w : UInt64) :=
  if !ran then w else if status w then w + v.hit else v.extra + v.miss

structure Methods (p : Checked) where
  fresh : Target
  create : Atomic p fresh .create
  opens : Selection p create.name serial
  tasks : Target
  call : Method p tasks
  plain : call.proc.decl.nativeLeaf = none
  pair : Cooperative.Certificate p call.proc
  close : Target
  release : Atomic p close .release
  ends : Selection p release.name serial

def Methods.values (f : Methods p) (extra : UInt64) : Values :=
  ⟨f.pair.linked.right.poll.hit,f.pair.linked.right.poll.miss,extra⟩

abbrev Caller (p : Checked) (q : CheckedProc) := Dialogue.Caller p q (Cooperative.certify? p)

def methods? (caller : Caller p q) : Option (Methods p) := do
  let find := caller.calls.named?
  let fresh ← find "cancel_new"
  let tasks ← find "task_pair"
  let close ← find "cancel_release"
  let create ← atomic? p fresh .create
  let call ← Dialogue.method? p tasks
  let release ← atomic? p close .release
  if ordinary : call.proc.decl.nativeLeaf.isNone then
    return ⟨fresh,create,←select? p create.name serial,tasks,call,by simpa using ordinary,
      ←caller.resolve call,close,release,←select? p release.name serial⟩
  none

end Vive.Core.Reference.Library.TaskPair.Client
