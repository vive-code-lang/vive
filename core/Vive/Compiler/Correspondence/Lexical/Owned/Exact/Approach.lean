-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Detailed

/-!
# The path up to the next request or return

The physical frame may change between requests. The interventions
here leave memory and provider state intact and contribute no reply.
Prefixing this path preserves the entire later invocation tree.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

variable {g : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ} {q : CheckedProc}

inductive Approach (policy : RunPolicy) (q : CheckedProc) (m : Memory) (dst : Nat) (t : Slots) : Nat → Slots → Prop where
  | here : Approach policy q m dst t dst t
  | jump (fetch : q.code[pc]? = some (.jump next)) (more : Approach policy q m dst t next s) : Approach policy q m dst t pc s
  | op (fetch : q.code[pc]? = some (.step op y z)) (ran : runOp policy s m op = .ok out)
      (empty : effects q op s out = []) (equal : out.mem = m)
      (more : Approach policy q m dst t (if out.ok then y else z) out.slots) : Approach policy q m dst t pc s

theorem Approach.prepend (path : Approach policy q m dst t pc s) (run : Detailed g policy oracle q dst t m h ok out n k tree) :
    Detailed g policy oracle q pc s m h ok out n k tree := by
  induction path with
  | here => exact run
  | jump fetch _ ih => exact Detailed.jump fetch ih
  | op fetch ran none_ same _ ih =>
    rw [←same] at ih
    simpa [none_] using Detailed.operation fetch ran ih

theorem Approach.follow (path : Approach policy q m dst t pc s) (run : History g policy oracle q dst t m h events ok out n k) :
    History g policy oracle q pc s m h events ok out n k := by
  obtain ⟨_,full⟩ := recorded run
  have result := path.prepend ⟨events,run,full⟩
  rw [←full.replies]
  exact result.history

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
