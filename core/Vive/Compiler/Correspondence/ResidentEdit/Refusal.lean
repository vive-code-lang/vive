-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Return
import Vive.Compiler.Correspondence.ResidentEdit.Arguments
import Vive.Compiler.Correspondence.ResidentEdit.Answer
import Vive.Core.Reference.Provider.Execution

/-! After resident selection fails, the adapter drops only live state
    columns omitted on refusal, starting at the last formal. -/
namespace Vive.Compiler.Correspondence.ResidentEdit
open Core Reference
open PublicInvocation (publicStop)

abbrev Absent (kind : Kind) (n : Nat) := Case.mk kind n false

def discarded (k : Kind) (d : Proc) : List Nat :=
  let args := d.args.toArray
  (List.range args.size).reverse.filter fun i =>
    k.width ≤ i && args[i]?.any (fun f => f.live && !d.liveOnExit false f)

theorem discarded_once (k : Kind) (d : Proc) : (discarded k d).Nodup := by
  unfold discarded List.Nodup
  apply List.Pairwise.filter
  apply List.pairwise_reverse.mpr
  exact List.nodup_range.imp (fun h => Ne.symm h)

abbrev Occupied (s : Slots) (i : Nat) := ∃ v, s[i]? = some (some v)

theorem discarded_live (inputs : FrameOccupancy.Composition.Inputs rs d s)
    (hit : i ∈ discarded k d) : Occupied s i := by
  obtain ⟨_,active⟩ := (List.mem_filter.mp hit)
  have active := (Bool.and_eq_true_iff.mp active).2
  rw [List.getElem?_toArray] at active
  cases form : d.args[i]? with
  | none => simp [form] at active
  | some f =>
    simp only [form,Option.any_some,Bool.and_eq_true] at active
    obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp ((inputs.present i f form).trans active.1)
    exact ⟨v,Option.join_eq_some.mp h⟩

def dispose : List Nat → Slots → Memory → Slots × Memory
  | [],s,m => (s,m)
  | i::is,s,m => dispose is (s.set! i none) (s[i]?.join.elim m (fun v => release v m))

inductive Refuse (q : CheckedProc) : Nat → List Nat → Prop where
  | done (site : q.code[pc]? = some (.ret false)) : Refuse q pc []
  | jump (site : q.code[pc]? = some (.jump dst)) (next : Refuse q dst is) : Refuse q pc is
  | drop (site : q.code[pc]? = some (.step (.drop i) yes no)) (next : Refuse q yes is) : Refuse q pc (i::is)

def refuse? (q : CheckedProc) : Nat → (pc : Nat) → (is : List Nat) → Option (PLift (Refuse q pc is))
  | 0,_,_ => none
  | n+1,pc,is => do
    match site : q.code[pc]? with
    | some (.ret false) => if h : is = [] then some ⟨h.symm ▸ .done site⟩ else none
    | some (.jump dst) =>
      let next ← refuse? q n dst is
      return ⟨.jump site next.down⟩
    | some (.step (.drop i) yes _) =>
      match is with
      | [] => none
      | j :: rest =>
        if h : i = j then
          let next ← refuse? q n yes rest
          return ⟨h ▸ .drop site next.down⟩
        else none
    | _ => none

theorem Refuse.public (h : Refuse q pc ids) (once : ids.Nodup) (pref : Library.Prefix args slots)
    (live : ∀ i ∈ ids, Occupied args i) :
    (∃ result, Provider.Execution p policy oracle ⟨q,pc,slots⟩ [] mem host result out final ∧
      publicStop args.size result = reply) ↔
      reply = .returned false (dispose ids args mem).1 ∧ out = (dispose ids args mem).2 ∧ final = host := by
  induction h generalizing args slots mem with
  | done site =>
    have one (result) := Provider.Execution.ordinary_iff (result:=result) (oracle:=oracle)
      (h:=host) (mem:=out) (k:=final) (Library.ret (n:=0) (p:=p) (policy:=policy) (s:=slots) (mem:=mem) site)
    simp only [one,dispose]
    constructor
    · rintro ⟨_,⟨rfl,m,f⟩,rfl⟩; exact ⟨published pref,m,f⟩
    · rintro ⟨rfl,m,f⟩; exact ⟨_,⟨rfl,m,f⟩,published pref⟩
  | @jump pc dst is site _ ih =>
    have hop : Machine.advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next ⟨q,dst,slots⟩ [] mem) := by
      simp [Machine.advance,site,pure,Except.pure]
    simp only [Provider.Execution.after hop]
    exact ih once pref live
  | @drop pc yes is i no site _ ih =>
    obtain ⟨fresh,once⟩ := List.nodup_cons.mp once
    obtain ⟨v,here⟩ := live i (by simp)
    obtain ⟨valid,_⟩ := Array.getElem?_eq_some_iff.mp here
    have at_ := (pref.get i valid).trans here
    have step : runOp policy slots mem (.drop i) = .ok ⟨true,slots.set! i none,release v mem⟩ := by
      simp [runOp,liveAt,at_,bind,Except.bind,pure,Except.pure]
    have tail_ : ∀ j ∈ is, Occupied (args.set! i none) j := by
      intro j has
      have ne : i ≠ j := fun e => fresh (e.symm ▸ has)
      simpa [Occupied,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne ne] using live j (List.mem_cons_of_mem _ has)
    have rest := ih (mem:=release v mem) once (pref.set i none) tail_
    simp only [Provider.Execution.after (Library.advance_step site step),dispose,here]
    simpa only [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds] using rest

structure Before (k : Kind) (n : Nat) (q : CheckedProc) where
  path : Trace (Absent k n) q (Given.entry q)
  memory : path.memory = 0
  fields : Library.Prefix (Absent k n).args path.slots
  finish : Refuse q path.pc (discarded k q.decl)

def Trace.miss? (path : Trace (Absent k n) q (Given.entry q)) : Option (Before k n q) := do
  let done_ ← refuse? q q.code.size path.pc (discarded k q.decl)
  if h : path.memory = 0 ∧ Library.Prefix (Absent k n).args path.slots then
    return ⟨path,h.1,h.2,done_.down⟩
  none

def Refusal (k : Kind) (q : CheckedProc) (x : Input) (n : Nat)
    (host : σ) (reply : Machine.Stop) (out : Memory) (final : σ) : Prop :=
  let result := dispose (discarded k q.decl) (x.args n) x.mem
  reply = .returned false result.1 ∧ out = result.2 ∧ final = host

theorem Before.execution (miss : Before k n q) (u : Given (Absent k n))
    (live : ∀ i ∈ discarded k q.decl, Occupied (u.x.args n) i) :
    Public p q oracle u.x n host reply out final ↔ Refusal k q u.x n host reply out final := by
  have pref := u.env.prefix miss.fields
  rw [u.args] at pref
  have run (result) := (miss.path.run u).execution (g:=p) (ks:=[]) (oracle:=oracle)
    (host:=host) (result:=result) (memory_:=out) (final:=final)
  rw [miss.memory] at run
  change ∀ result, Provider.Execution p u.x.policy oracle (Machine.frame q (u.x.args n)) [] u.x.mem host result out final ↔
    Provider.Execution p u.x.policy oracle ⟨q,miss.path.pc,u.env.slots miss.path.slots⟩ [] u.x.mem host result out final at run
  unfold Public PublicInvocation.Runs Refusal
  simp only [run]
  exact miss.finish.public (discarded_once k q.decl) pref live

end Vive.Compiler.Correspondence.ResidentEdit
