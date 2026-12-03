-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Bridge.Arms
import Vive.Core.Reference.Interleaving.Running

/-! A serial replay treats both arms as ordinary calls. Check the
    entry and refusal successors of each dispatch and the absence
    of faulting exits below its two workers. -/
namespace Vive.Core.Reference.Interleaving.Bridge.Sites

open Arms (part bodies eachGate)

def ordinaryExit : Instr → Bool
  | .fault => false
  | _ => true

def check (p : Checked) (name : String) := (bodies p name).toOption.any (part · ordinaryExit)

def guarded (p : Checked) :=
  part p.procs ordinaryExit || eachGate p fun site => check p site.left.name && check p site.right.name

def legal : CheckedProc → Nat → Bool := fun q pc =>
  match q.code[pc]? with
  | some (.step .joinStart y n) =>
      (Parallel.site q pc).isOk && Interleaving.serialGate q.decl.body[pc]!.totalFork y n
  | some (.step .choice ..) => false
  | _ => true

def replayable (p : Checked) := guarded p && p.procs.all fun q => (List.range q.code.size).all (legal q)

end Vive.Core.Reference.Interleaving.Bridge.Sites
