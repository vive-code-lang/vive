-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Factory.Leaf
import Vive.C.Resources.Factory.Gate

namespace Vive.C.Resources.Factory
inductive Program where
  | capacity (worker : Leaf)
  | pass (test_ : Option Gate) (body : Program)
  deriving Repr

def Program.target : Program → Leaf
  | .capacity f => f
  | .pass _ body => body.target

def program (u : TranslationUnit) : Nat → String → Option Program
  | 0,_ => none
  | k+1,name => do
    let w ← find u name
    if w.literal.isSome then
      let (guard_,next) ← gate u w
      return .pass (some guard_) (← program u k next)
    if w.code.worker.locals.isEmpty then
      let next ← delegate w.code w.code.worker.entry
      return .pass none (← program u k next)
    return .capacity (← leaf u w.code)

def read (u : TranslationUnit) := program u u.definitions.length

def Program.eval (header : String) (addr : UInt64) (alloc : Growth.Reallocator) (n : UInt64) :
    Program → Option Growth.Completion
  | .capacity f => f.run header alloc n
  | .pass guard_ body => if guard_.all (·.test addr) then body.eval header addr alloc n else some ⟨none,none,none⟩

def run (u : TranslationUnit) (name header : String) (addr : UInt64) (alloc : Growth.Reallocator) (n : UInt64) :=
  (read u name).bind (Program.eval header addr alloc n)

end Vive.C.Resources.Factory
