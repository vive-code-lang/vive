-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Scheduled.Observation
import Vive.C.Sync.Runtime.Service

/-! Recover the chronological native journal from the runtime’s own physical call log. A graph using only atomic providers preserves its shared table. Every entry in its scheduled log is the actual request and reply of a completed primitive and carries that primitive's lower-level memory-order events. -/
namespace Vive.C.Sync.Scheduled

open Core.Reference
open Interleaving.CallTree (Flow)
open Runtime (State Installed driver)
variable {s : Installed text} {a b : State}

def atomicOnly (d : Core.Proc) : Bool :=
  match d.nativeLeaf with
  | some (.external sym) => (Atomic.named sym).isSome
  | _ => true

def Pure (p : Core.Checked) := ∀ q ∈ p.procs, atomicOnly q.decl
instance : Decidable (Pure p) := by unfold Pure; infer_instance

private theorem heard_one (pure_ : atomicOnly d) (r : driver s e d args m a = .ok (v,b)) :
    ∃ (q : Atomic.Request) (t : Atomic.Outcome), v = some (q.response t.reply m) ∧
      Atomic.Ready a.words q ∧ Atomic.run text a.words q = some t ∧
      b.words = t.heap ∧ b.heap = a.heap ∧ b.past = .atomic q t.reply t.events :: a.past ∧
      observe.answer d args m (q.response t.reply m) = [⟨q,t.reply⟩] := by
  obtain ⟨sym,name,raw⟩ := Runtime.actual r
  simp only [atomicOnly,name] at pure_
  obtain ⟨op,loc⟩ := Option.isSome_iff_exists.mp pure_
  have signal : op.symbol = sym := beq_iff_eq.mp (List.find?_some (p := fun o : Atomic.Op => o.symbol == sym) loc)
  subst sym
  obtain ⟨q,t,_,de,ready,exec,reply,rfl⟩ := Runtime.invoked raw
  obtain ⟨rfl,rfl⟩ := Atomic.decoded de
  exact ⟨_,t,reply,ready,exec,rfl,rfl,rfl,by simp [observe,name,heard s.atom exec]⟩

inductive Ledger (text : String) : Atomic.Heap → List Runtime.Event → List Note → Atomic.Heap → Prop
  | empty : Ledger text h [] [] h
  | post {out : Atomic.Outcome} (ready : Atomic.Ready h q) (ran : Atomic.run text h q = some out)
      (tail : Ledger text out.heap raw log k) :
      Ledger text h (.atomic q out.reply out.events :: raw) (⟨q,out.reply⟩ :: log) k

def Records (text : String) (a : State) (log : List Note) (b : State) :=
  ∃ raw, b.past = raw.reverse ++ a.past ∧ Ledger text a.words raw log b.words

theorem Ledger.history {h k : Atomic.Heap} (l : Ledger t h es xs k) : History t h xs k := by
  induction l with
  | empty => exact .nil
  | post ready ran _ ih => exact .step ⟨_,ready,ran,rfl,rfl⟩ ih

theorem records (pure_ : Pure p) (flow : Flow observe (driver s e) p policy m a log mem b) :
    Records text a log b ∧ b.heap = a.heap := by
  induction flow with
  | nil => exact ⟨⟨[],rfl,.empty⟩,rfl⟩
  | op _ _ ih => exact ih
  | wait loc _ sent _ _ =>
    have only := pure_ _ (List.mem_of_find?_eq_some (Provider.resolved loc))
    obtain ⟨_,_,bad,_⟩ := heard_one only sent
    cases bad
  | reply loc _ sent _ ih =>
    have only := pure_ _ (List.mem_of_find?_eq_some (Provider.resolved loc))
    obtain ⟨q,t,eq,ready,ran,words,heap,past,log⟩ := heard_one only sent
    cases Option.some.inj eq
    obtain ⟨⟨raw,seq,events⟩,equal⟩ := ih
    rw [log]
    rw [words] at events
    rw [past] at seq
    exact ⟨⟨.atomic q t.reply t.events :: raw,by simpa [List.append_assoc] using seq,.post ready ran events⟩,equal.trans heap⟩

end Vive.C.Sync.Scheduled
