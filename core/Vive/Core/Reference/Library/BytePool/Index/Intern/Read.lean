-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Index.Intern.Probe
import Vive.Core.Reference.Library.BytePool.Index.Intern.Install
import Vive.Core.Reference.Library.BytePool.Append.Read

namespace Vive.Core.Reference.Library.BytePool.Index.Intern
open Machine Adapter WordMap
private def reserve (a : Data) (m i : Mark) := #[atom a,scalar m,scalar i,scalar .hash]
private def append (a : Data) (v : Slot) := #[atom a,atom .query,scalar .raw,v]

def worker? [DecidableEq Instr] (cached : Bool) (s : Phase) (p : Checked) :
    Summarize (world cached s) p := fun q f m =>
  let grow := Collection.Delegate.service 0 ⟨reserve .cells .mask .pos,s.index.ok,reserve .resized .newMask .dest,1⟩
    (env:=world cached s) State.sample (fun a=>by rw [a.plan];exact a.x.growth) (fun a=>by
      rw [a.plan]
      unfold Write.Growth.spec;rw [a.alloc];rfl)
    (Write.Growth.reserve? (fun _=>fields) .insert s.index p)
  let build := Collection.Delegate.service 1
    ⟨append .pool (atom .value),s.appends,append .updated (if s.appends then .vacant else atom .value),2⟩
    (env:=world cached s) (fun a=>a.x.append)
    (fun a=>by change a.x.r.len≤a.x.work cached;unfold Input.work;omega)
    (fun a=>by unfold Append.Input.spec;rw [a.grant];cases s.appends <;>rfl) (Append.certify? p)
  grow q f m <|> build q f m <|> lookup? cached s p q f m

def paths [DecidableEq Instr] (cached : Bool) (p : Checked) :
    Family (fun x : Input => x.spec cached) Phase Mark Part p where
  all:=Phase.all
  covers:=Phase.covers
  input:=State
  request _ a:=a.x
  complete:=State.covers
  world:=world cached
  pattern:=pattern cached
  meaning:=meaning cached
  reader s:={worker:=worker? cached s p,primitive:=primitive cached s}

def certify? [DecidableEq Instr] (cached : Bool) (p : Checked) (q : CheckedProc) :=
  (paths cached p).certify? q
end Vive.Core.Reference.Library.BytePool.Index.Intern
