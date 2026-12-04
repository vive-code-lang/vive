-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Trace
import Vive.Core.Reference.Provider.Attempt

/-! A local suffix ending in a return has a unique result including
    all slots, memory and host state. Extract its public frame. -/
namespace Vive.Compiler.Correspondence.ResidentEdit
open Core Reference Library

structure Returned (b : Case) (q : CheckedProc) (start : Given b → Point) (tag : Bool) (args : Frame) (out : Nat) where
  path : Trace b q start
  exit_ : q.code[path.pc]? = some (.ret tag)
  memory : path.memory = out
  fields : path.slots.toList.take args.size = args.toList

def Trace.returned? (path : Trace b q start) (tag : Bool) (args : Frame) (out : Nat) :
    Option (Returned b q start tag args out) :=
  match found : q.code[path.pc]? with
  | some (.ret ok) =>
    if h : ok = tag ∧ path.memory = out ∧ path.slots.toList.take args.size = args.toList then
      some ⟨path,by rw [found,h.1],h.2.1,h.2.2⟩
    else none
  | _ => none

namespace Returned
variable {b : Case} {start : Given b → Point} (r : Returned b q start tag args out) (u : Given b)

def slots := u.env.slots r.path.slots

theorem outputs : Prefix (u.env.slots args) (r.slots u) := by
  simp [Prefix,slots,Adapter.Env.slots,←List.map_take,r.fields]

theorem execution :
    Provider.Execution g u.x.policy oracle ((start u).frame q) [] (start u).mem host result final k ↔
      result = .returned tag (r.slots u) ∧ final = u.env.memory out ∧ k = host := by
  rw [(r.path.run u).execution,r.memory]
  exact Provider.Execution.ordinary_iff (Library.ret (n:=0) r.exit_)

end Returned
end Vive.Compiler.Correspondence.ResidentEdit
