-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Execution
import Vive.Core.Reference.Provider.Prefix

namespace Vive.Core.Reference.Ownership
open Machine Destruction

/-- A past disposal remains an observable disposal in both streams. -/
def Appends (m n : Memory) :=
  m.released.toList <+: n.released.toList ∧ m.hostReleased.toList <+: n.hostReleased.toList

theorem Appends.same (ids : m.released = n.released) (tokens : m.hostReleased = n.hostReleased) :
    Appends m n := by simp [Appends,ids,tokens]

theorem Appends.dispose (inv : Inventory) (m : Memory) : Appends m (inv.apply m) :=
  ⟨⟨inv.owners,by simp [Inventory.apply]⟩,⟨inv.handles,by simp [Inventory.apply]⟩⟩

theorem Appends.trans (a : Appends m n) (b : Appends n r) : Appends m r :=
  ⟨a.1.trans b.1,a.2.trans b.2⟩

private def stable (m : Memory) (out : Effect) :=
  m.released = out.mem.released ∧ m.hostReleased = out.mem.hostReleased

private theorem ensured (raw : action = Except.ok out) (h : Result.Ensures (stable m) action) : Appends m out.mem := by
  unfold Result.Ensures at h
  exact .same (h _ raw).1 (h _ raw).2

private theorem both {action : Result (α × Memory)} (raw : action = .ok (v,n))
    (h : Result.Ensures (fun p => m.released = p.2.released ∧ m.hostReleased = p.2.hostReleased) action) :
    Appends m n := by
  unfold Result.Ensures at h; exact .same (h _ raw).1 (h _ raw).2

private theorem unchanged_request (policy : RunPolicy) (m : Memory) (n : Nat) :
    m.released = (Reference.request policy m n).2.released ∧
      m.hostReleased = (Reference.request policy m n).2.hostReleased := by
  unfold Reference.request; split <;> exact ⟨rfl,rfl⟩

theorem receipts (raw : runOp policy s m op = .ok out) : Appends m out.mem := by
  cases op <;> try contradiction
  case drop =>
    obtain ⟨v,_,done⟩ := Result.bind_ok raw
    cases done
    obtain ⟨_,checked⟩ := inventory_exists v
    rw [release_inventory checked]
    exact .dispose _ _
  case host =>
    obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok raw
    cases done
    exact .same rfl rfl
  case lendOctets | returnOctets =>
    obtain ⟨⟨_,_⟩,action,done⟩ := Result.bind_ok raw
    cases done
    apply both action
    simp only [lendOctets,returnOctets]
    repeat' first
      | intro _
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
      | exact ⟨True.intro,True.intro⟩
      | exact ⟨rfl,rfl⟩
      | split
  case' destination o => cases o
  case' object o => cases o
  case object.lend =>
    obtain ⟨_,_,_,_,_,rfl⟩ := ElementLoan.lent raw
    exact .same rfl rfl
  case object.restore =>
    obtain ⟨_,closed,_⟩ := ElementLoan.restored raw
    rw [(ElementLoan.readonly closed).2]
    exact .same rfl rfl
  all_goals
    apply ensured raw
    simp only [runOp,objectOp,destinationOp,newOwner,lendOctets,returnOctets]
    repeat' first
      | intro _
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
      | exact ⟨rfl,rfl⟩
      | exact unchanged_request _ _ _
      | split

theorem advance_receipts (ran : advance p policy f stack m = .ok next) : Appends m (memory next) := by
  cases InstructionStep.observed ran with
  | fault site =>
    obtain ⟨entries,valid⟩ := stack_accounts (f :: stack.map Continuation.caller)
    obtain ⟨_,done⟩ := fault_inventory p policy f stack m site valid
    cases Except.ok.inj (ran.symm.trans done)
    exact .dispose _ _
  | op _ raw => exact receipts raw
  | ret => cases stack <;> exact .same rfl rfl
  | call | jump | refused => exact .same rfl rfl

/-- Needed for an oracle that could otherwise resurrect a released ID
    by silently deleting its receipt. -/
def Durable (oracle : Provider.Oracle σ) :=
  ∀ leaf args m state out next, oracle leaf args m state out next → Appends m out.mem

theorem durable_closed : Durable (@Provider.closed σ) := fun _ _ _ _ _ _ h => h.elim

theorem received (durable : Durable oracle) (step : Provider.Step p policy oracle f stack m state next final) :
    Appends m (memory next) := by
  cases step with
  | ordinary ran => exact advance_receipts ran
  | foreign call => cases call with
    | dispatch _ _ _ _ ran => exact durable _ _ _ _ _ _ ran

theorem records (durable : Durable oracle) (done : Provider.Execution p policy oracle f stack m state result final last) :
    Appends m final := by
  induction done with
  | stop step => exact received durable step
  | next step _ ih => exact (received durable step).trans ih

/-- A released ID cannot reappear, even below a container or suspended
    frame. A faithful incoming account and durable receipts suffice. -/
theorem Balance.retired (h : Balance s m t n) (logs : Appends m n) (old : i ∈ m.released.toList)
    (initial : s (.owner i) + m.released.toList.count i = if i < m.owners then 1 else 0) :
    t (.owner i) = 0 ∧ n.released.toList.count i = 1 := by
  have count := h.owner_count i initial
  have remains : i ∈ n.released.toList := by
    obtain ⟨tail,same⟩ := logs.1
    rw [← same]; exact List.mem_append_left _ old
  have := List.count_pos_iff.mpr remains
  split at count <;> omega

theorem Balance.handles (h : Balance s m t n) (key : String × Nat) :
    t (.handle key) + n.hostReleased.toList.count key = s (.handle key) + m.hostReleased.toList.count key :=
  (h.2 (.handle key)).symm

/-- Missing identities and capacity can belong to other activations.
    The local account may use each issued ID at most once. -/
structure Valid (m : Memory) (quantity : Asset → Nat) : Prop where
  owners : ∀ i, quantity (.owner i) + m.released.toList.count i ≤ if i < m.owners then 1 else 0
  tokens : ∀ k, quantity (.handle k) + m.hostReleased.toList.count k ≤ 1
  capacity : quantity .capacity ≤ m.held

theorem Balance.valid (h : Balance s m t n) (initial : Valid m s) : Valid n t := by
  refine ⟨fun i => ?_,fun k => by rw [h.handles]; exact initial.tokens k,h.funded initial.capacity⟩
  have eq := h.2 (.owner i)
  have unique := initial.owners i
  simp only [Asset.held,Asset.released] at eq
  omega

private theorem nodup [BEq α] [LawfulBEq α] {xs : List α} (single : ∀ x, xs.count x ≤ 1) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro hit
      have positive := List.count_pos_iff.mpr hit
      have all := single x
      simp only [List.count_cons,beq_self_eq_true,if_true] at all
      omega
    · apply ih
      intro y
      have all := single y
      rw [List.count_cons] at all
      omega

theorem Valid.separated (valid : Valid m (assets f stack))
    (actual : Accounts (f :: stack.map Continuation.caller) es) : Separated m (total es) := by
  have owners (i : Nat) : (total es).owners.count i + m.released.toList.count i ≤ 1 := by
    have h := valid.owners i
    rw [← Asset.stack _ actual] at h
    simp only [Asset.units] at h
    split at h <;> omega
  have handles (token : String × Nat) : (total es).handles.count token + m.hostReleased.toList.count token ≤ 1 := by
    have h := valid.tokens token
    rwa [← Asset.stack _ actual] at h
  refine ⟨nodup (fun i => by have := owners i;omega),nodup (fun k => by have := handles k;omega),?_,?_,?_⟩
  · intro i present used
    have := owners i; have := List.count_pos_iff.mpr present; have := List.count_pos_iff.mpr used; omega
  · intro k present used
    have := handles k; have := List.count_pos_iff.mpr present; have := List.count_pos_iff.mpr used; omega
  · have := valid.capacity
    rwa [← Asset.stack _ actual] at this

end Vive.Core.Reference.Ownership

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership Machine

/-- Nontermination and fuel exhaustion do not erase the guarantee on
    intermediate frames. All finite prefixes keep the complete account. -/
theorem Certificate.lifetime {root : CheckedProc} (cert : Certificate source p name hosted)
    (resolved : p.findProc? name = some root) (inputs : Inputs p.records root.decl args)
    (funds : Asset.capacity.frame args ≤ m.held) (host : Accounted p oracle) (durable : Durable oracle)
    (ran : Provider.Prefix p policy oracle root args m start f stack mem last) :
    Balance (fun a => a.frame args) m (assets f stack) mem ∧ Appends m mem := by
  induction ran with
  | begin => exact ⟨same fun a => (a.entry _ _).symm,.same rfl rfl⟩
  | next prior step ih =>
    have done := cert.balance resolved inputs (prior.current host.1) (ih.1.funded funds) host step
    exact ⟨ih.1.trans done,ih.2.trans (Ownership.received durable step)⟩

/-- Concrete ordinary execution needs no host assumptions. In either
    return or fault, every surviving identity is issued and unreleased. -/
theorem Certificate.finalized {root : CheckedProc} {outcome : Stop} (cert : Certificate source p name hosted)
    (resolved : p.findProc? name = some root) (inputs : Inputs p.records root.decl args)
    (initial : Valid m (fun a => a.frame args))
    (ran : Machine.exec p policy fuel (frame root args) [] m = .ok (outcome,after)) :
    Valid after (remaining (.stop outcome after)) ∧ Appends m after := by
  exact ⟨(cert.owners resolved inputs initial.capacity ran).valid initial,
    Ownership.records durable_closed (Provider.Execution.of_exec (host := ()) ran)⟩

theorem Certificate.separated {root : CheckedProc} (cert : Certificate source p name hosted)
    (resolved : p.findProc? name = some root) (inputs : Inputs p.records root.decl args)
    (initial : Valid m (fun a => a.frame args)) (host : Accounted p oracle) (durable : Durable oracle)
    (ran : Provider.Prefix p policy oracle root args m start f stack mem last)
    (account : Destruction.Accounts (f :: stack.map Continuation.caller) es) :
    Destruction.Separated mem (Destruction.total es) :=
  ((cert.lifetime resolved inputs initial.capacity host durable ran).1.valid initial).separated account

end Vive.Core.Reference.FrameOccupancy.Composition
