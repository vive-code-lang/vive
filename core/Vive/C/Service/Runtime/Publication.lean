-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Programs
import Vive.C.Service.Runtime.Execute

/-!
# Publication tickets and the first payload

The count is strictly below seven whenever the C unsigned
increment executes. The first successful publisher installs an
immutable decimal pointer and notifies one waiter. Every later
publication preserves that pointer.
-/
namespace Vive.C.Service.Runtime

namespace Publication

attribute [local simp] Program.run Program.waiting Program.reply Code.run Update.run Expr.eval
  Programs.on Programs.off Programs.get Programs.notify Programs.set Programs.seq
  Field.get Atom.truth Field.assign Field.bump

def publish (f : Frame) : Result Outcome :=
  let p := f.publication
  if p.count < 7 then
    let first := if p.count == 0 then some f.args.decimal else p.first
    let state := {f with room := true,publication := {p with first,count := p.count+1}}
    .ok (.returned (some true) (if p.count == 0 then state.wake .publication false else state))
  else .ok (.returned (some false) {f with room := false})

def acquire (f : Frame) : Result Outcome :=
  if f.publication.first.isSome then .ok (.returned (some true) f) else .ok .waiting

def read (f : Frame) : Result Outcome :=
  let p := f.publication
  .ok (.returned none {f with publication := {p with observed := p.first}})

theorem publish_eq : Programs.publish.run f = publish f := by
  by_cases room : f.publication.count < 7
  · have size : (f.publication.count+1)%2^32 = f.publication.count+1 := Nat.mod_eq_of_lt (by omega)
    by_cases first : f.publication.count = 0 <;>
      simp [publish,Programs.publish,bind,Except.bind,pure,Except.pure,Except.map,Atom.less,Atom.same,room,size,first,Frame.wake]
  · simp [publish,Programs.publish,bind,Except.bind,pure,Except.pure,Except.map,Atom.less,room]

theorem acquire_eq : Programs.acquire.run f = acquire f := by
  rcases f with ⟨args,q,l,⟨count,first,observed⟩,a,b,v,w⟩
  cases first <;> rfl

theorem read_eq : Programs.read.run f = read f := rfl

end Publication

end Vive.C.Service.Runtime
