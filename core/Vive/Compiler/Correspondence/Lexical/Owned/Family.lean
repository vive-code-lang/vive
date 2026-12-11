-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Local
import Vive.Core.ReferenceHistory

/-! Physical implementations of the externally supplied requests and
the certificate of each interpreted value definition. -/
namespace Vive.Compiler.Correspondence.Lexical.Owned
open Core Reference

/-- The external request is an actual selected worker invocation or
an actual native provider transition. -/
inductive External (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) :
    String → Slots → Memory → σ → Bool → Slots → Memory → σ → Prop where
  | worker (found : Machine.findProc p name = .ok q) (local_ : q.decl.nativeLeaf.isSome = false)
      (body : Provider.Execution p policy oracle (Machine.frame q args) [] m h (.returned ok slots) n k) :
      External p policy oracle name args m h ok slots n k
  | native (found : Machine.findProc p name = .ok q) (leaf : q.decl.nativeLeaf = some fn)
      (ran : oracle fn args m h out k) : External p policy oracle name args m h out.ok out.slots out.mem k

structure Member (c : Expression.Source) (p : Checked) (q : CheckedProc) where
  ready : prepared q
  incoming : incomingArity p q
  cert : Marked.Invocation.Certificate c q (some p)

structure Family (prog : Program) (p : Checked) : Prop where
  layout : prog.records = p.records
  checked : ∀ {q}, q ∈ p.procs → ∀ {c}, prog.source q.decl.name = some c → Nonempty (Member c p q)

theorem Member.internal (mem : Member c p q) : q.decl.nativeLeaf = none :=
  Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp mem.ready).1).1

theorem Member.allows (mem : Member c p q) {pc : Nat} (fetch : q.code[pc]? = some (.step op y z)) :
    allowed q op := Array.all_eq_true'.mp (Bool.and_eq_true_iff.mp mem.ready).2 _ (Array.mem_of_getElem? fetch)

theorem Member.arity (mem : Member c p child) (caller : q ∈ p.procs)
    {pc : Nat} (site : q.code[pc]? = some (.step (.call name types args ws) y z))
    (named : child.decl.name = name) (sent : prepareCall s args ws = .ok (some (actual,parents))) :
    actual.size = child.decl.args.length := by
  have checked := Array.all_eq_true'.mp (List.all_eq_true.mp mem.incoming _ caller) _ (Array.mem_of_getElem? site)
  simpa [acceptsArity,named,prepare_size sent] using checked

theorem Member.result (member : Member c p q) (same : prog.records = p.records)
    (source : prog.source name = some c) (count : args.size = q.decl.args.length)
    (run : Marked.History p policy oracle q 0 (entrySlots q args) m h calls ok out n k) :
    ResultOf prog name args calls ok out := by
  have vacant : VacantLocals q q.decl.locals.length :=
    ⟨rfl,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp member.ready).1).2⟩
  refine ⟨c,source,member.cert.meaning,?_,q.decl.locals.length,?_⟩
  · rw [same]; exact member.cert.read
  · rw [←entry_vacant_locals vacant args]; exact member.cert.conforms count run

end Vive.Compiler.Correspondence.Lexical.Owned

