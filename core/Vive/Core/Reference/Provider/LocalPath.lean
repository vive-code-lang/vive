-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Prefix

/-! The control path of one activation. A local call resumes only on
    an exit for which the child has its own path to a return instruction.
    Slots and memory may vary between primitive steps. -/
namespace Vive.Core.Reference.Provider

inductive LocalPath (p : Checked) : CheckedProc → Nat → Prop
  | entry : LocalPath p q 0
  | jump : LocalPath p q pc → q.code[pc]? = some (.jump k) → LocalPath p q k
  | op : LocalPath p q pc → q.code[pc]? = some (.step op y n) → runOp policy s mem op = .ok out →
      LocalPath p q (if out.ok then y else n)
  | preflight : LocalPath p q pc → q.code[pc]? = some (.step (.call name ts args (w :: ws)) y n) →
      LocalPath p q n
  | foreign {ok : Bool} : LocalPath p q pc → q.code[pc]? = some (.step (.call name ts args ws) y n) →
      p.findProc? name = some target → target.decl.nativeLeaf = some leaf → LocalPath p q (if ok then y else n)
  | returned : LocalPath p q pc → q.code[pc]? = some (.step (.call name ts args ws) y n) →
      p.findProc? name = some target → target.decl.nativeLeaf = none →
      LocalPath p target k → target.code[k]? = some (.ret ok) → LocalPath p q (if ok then y else n)

end Vive.Core.Reference.Provider
