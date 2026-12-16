-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SlicePair.Reply
import Vive.Compiler.Correspondence.PublicInvocation
import Vive.Core.Reference.Provider.Attempt

/-! Reconstruct the concrete callback and both continuations.
    A fault finds only inert scratch values in the saved wrapper. -/
namespace Vive.Compiler.Correspondence.SlicePair
open Core Reference Library
open PublicInvocation (publicStop published)
variable {ret : Slots} {k : Kind} {n : Nat} {q : CheckedProc} {w : Worker k n p q} {x : Input} {oracle : Provider.Oracle σ}

def Grant.saved (t : Grant w x) := t.frame.save t.site.args [] t.site.yes t.site.no
def Grant.prepared (t : Grant w x) := prepareCall t.frame.slots t.site.args []

theorem Grant.ready (t : Grant w x) : t.prepared = .ok (some (x.invoke k n,[])) := by
  change Except.ok (some (gatherArgs ((world n ⟨x,empty⟩).slots t.slots) t.site.args,[])) = _
  rw [←Adapter.Env.args,t.site.supply,Given.dispatch]

theorem Grant.invokes (t : Grant w x) :
    Provider.Execution p x.policy oracle (Machine.frame q (x.args k n)) stack x.mem host out m final ↔
      ∃ reply mid observed, Provider.Execution p x.policy oracle (Machine.frame w.handler (x.invoke k n)) [] x.mem host reply mid observed ∧
        Provider.Continues p x.policy oracle t.saved stack reply mid observed out m final := by
  have start_ := (t.run empty).execution (g:=p) (oracle:=oracle) (ks:=stack) (host:=host) (result:=out) (memory_:=m) (final:=final)
  have found_ : Machine.findProc p w.name = .ok w.handler := by rw [Machine.findProc,w.found]
  have call := Provider.Execution.invoked (policy:=x.policy) (f:=t.frame) (oracle:=oracle) (m:=x.mem)
    (stack:=stack) (host:=host) (result:=out) (mem:=m) (final:=final) t.site.call t.ready found_
  simp only [Provider.Invocation,w.ordinary] at call
  exact start_.trans call

def Grant.output (t : Grant w x) (y : Answer) := (world n ⟨x,y⟩).slots (t.slots.restore t.site.args (k.call n true))

theorem Grant.prefix_ (t : Grant w x) (y : Answer) : Prefix (y.out x k n) (t.output y) := by
  have h := (world n ⟨x,y⟩).prefix t.site.reply
  rwa [Given.out] at h

theorem Grant.restore (t : Grant w x) (y : Answer) (agrees : Prefix (y.reply x k n) ret) :
    (t.saved.resume tag ret).slots = t.output y := by
  have same : Prefix ((world n ⟨x,y⟩).slots (k.call n true)) ret := by rw [Given.reply]; exact agrees
  have eq := (world n ⟨x,y⟩).restore t.slots (k.call n true) t.site.args t.site.width same
  have got := congrArg Machine.Frame.slots (t.agrees y)
  change (world n ⟨x,y⟩).slots t.slots = t.frame.slots at got
  rw [got] at eq
  exact eq.symm

theorem Grant.returns (t : Grant w x) (y : Answer) (same : Prefix (y.reply x k n) ret) :
    Provider.Continues p x.policy oracle t.saved [] (.returned tag ret) m host out after final ↔
      out = .returned tag (t.output y) ∧ after = m ∧ final = host := by
  let f := t.saved.resume tag ret
  have end_ : f.proc.code[f.pc]? = some (.ret tag) := by
    cases tag
    · exact t.site.refused
    · exact t.site.accepted
  have run : Provider.Execution p x.policy oracle f [] m host out after final ↔
      out = .returned tag f.slots ∧ after = m ∧ final = host := Provider.Execution.ordinary_iff (Library.ret (n:=0) end_)
  rw [show f.slots = t.output y from t.restore y same] at run
  exact run

private theorem dispose (vs : List Reference.Value) (m : Memory) (plain : ∀ v ∈ vs, release v m = m) :
    vs.foldl (fun s v => release v s) m = m := by
  induction vs with
  | nil => rfl
  | cons v _ ih =>
    rw [List.foldl_cons,plain v (.head _)]
    exact ih (fun x h => plain x (.tail _ h))

theorem Grant.fault (t : Grant w x) (m : Memory) : Machine.unwindStack [t.saved] m = m := by
  let e := world n ⟨x,empty⟩
  rw [Destruction.unwind_in_order]
  apply dispose
  intro v present
  have mem : v ∈ (moveArgs t.frame.slots t.site.args).toList.filterMap id := by
    have order : t.saved.unwinding.slots.toList.Perm t.saved.caller.slots.toList :=
      Cleanup.orderedSlots_perm _ _
    apply (order.filterMap id).mem_iff.mp
    simpa [Destruction.unwindValues] using present
  change v ∈ (moveArgs (e.slots t.slots) t.site.args).toList.filterMap id at mem
  rw [←Adapter.Env.clear] at mem
  obtain ⟨_,a,eq⟩ := List.mem_filterMap.mp mem
  change _ = some v at eq
  simp only [Adapter.Env.slots,Array.toList_map] at a
  obtain ⟨o,b,rfl⟩ := List.mem_map.mp a
  have ok := List.all_eq_true.mp t.site.saved _ b
  cases o <;> first | contradiction | (cases eq; simp [release])

end Vive.Compiler.Correspondence.SlicePair
