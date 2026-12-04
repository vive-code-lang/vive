-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Runtime.Effects
import Vive.Core.Reference.Interleaving.CallTree.Exact

/-! Only requests that actually receive a reply need a physical witness. The deterministic serial interpreter and the scheduler’s projected oracle both supply these witnesses. A suspend event preserves the logical store. These facts let the same primitive proofs apply to the two library execution models. -/
namespace Vive.C.Sync.Runtime

open Core.Reference (Slots Memory Effect)
open Core.Reference.Provider (Oracle)
open Core.Reference.Interleaving.CallTree (Waiting projectedOracle)
open Core.Reference.Library.TaskGroup (Store)

def Implements (s : Installed text) (ty : Core.Ty) (oracle : Oracle σ) (map : σ → Store) :=
  ∀ {leaf args m h out k}, oracle leaf args m h out k →
    ∃ sym e a b, leaf = .external sym ∧ map h = load ty a ∧ map k = load ty b ∧ perform s e sym args m a = .ok (some out,b)

variable {s : Installed text}

theorem actual (ran : driver s choices d args m h = .ok reply) :
    ∃ sym, d.nativeLeaf = some (.external sym) ∧ perform s (choices sym args h) sym args m h = .ok reply := by
  unfold driver at ran
  split at ran <;> try contradiction
  exact ⟨_,by assumption,ran⟩

theorem wait : Waiting (driver s choices) (load ty) := by
  intro _ _ _ _ _ ran
  obtain ⟨_,_,issued⟩ := actual ran
  exact waiting issued

theorem serial_implements : Implements s ty (serial s choices).oracle (load ty) := by
  rintro _ _ _ h _ k ⟨d,leaf,ran⟩
  obtain ⟨⟨tag,next⟩,sup,reply⟩ := Core.Result.bind_ok ran
  cases tag <;> cases reply
  obtain ⟨sym,eq,r⟩ := actual sup
  exact ⟨sym,_,_,_,Option.some.inj (leaf.symm.trans eq),rfl,rfl,r⟩

theorem hosted_implements : Implements s ty (projectedOracle (driver s choices) (load ty)) id := by
  rintro _ _ _ _ _ _ ⟨d,leaf,a,b,rfl,rfl,ran⟩
  obtain ⟨sym,eq,r⟩ := actual ran
  exact ⟨sym,_,_,_,Option.some.inj (leaf.symm.trans eq),rfl,rfl,r⟩

variable {oracle : Oracle σ} {map : σ → Store} (sup : Implements s ty oracle map)
include sup

theorem Implements.external (r : oracle (.external sym) args m h out k) :
    ∃ e a b, map h = load ty a ∧ map k = load ty b ∧ perform s e sym args m a = .ok (some out,b) := by
  obtain ⟨_,e,a,b,eq,w⟩ := sup r
  cases eq
  exact ⟨e,a,b,w⟩

theorem Implements.atomic {op : Atomic.Op} (r : oracle (.external op.symbol) args m h out k) :
    ∃ (key : Option UInt64) (a : State) (q : Atomic.Request) (t : Atomic.Outcome),
      Atomic.operands op args key = some q ∧ map h = load ty a ∧
      map k = {load ty a with tokens := Atomic.registry t.heap} ∧
      Atomic.Ready a.words q ∧ Atomic.run text a.words q = some t ∧ out = q.response t.reply m := by
  obtain ⟨e,a,b,pre,post,ran⟩ := sup.external r
  obtain ⟨q,t,live,args,ready,run_,value_,rfl⟩ := invoked ran
  exact ⟨_,a,q,t,args,pre,post,ready,run_,Option.some.inj value_⟩

theorem Implements.shared {op : Shared.Op} (r : oracle (.external op.symbol) args m h out k) :
    ∃ (e : Shared.External) (a : State) (q : Shared.Request Core.Reference.Value) (t : Shared.Outcome Core.Reference.Value), Shared.decode e op args = some q ∧ map h = load ty a ∧
      map k = {load ty a with bank := Shared.bank ty id t.heap,shares := Shared.shares t.heap} ∧
      Shared.Transition a.heap q t ∧ q.effect m t.reply = some out := by
  obtain ⟨e,a,b,pre,post,ran⟩ := sup.external r
  obtain ⟨q,t,live,args,step,value_,rfl⟩ := issued ran
  exact ⟨e,a,q,t,args,pre,post,step,value_⟩

end Vive.C.Sync.Runtime
