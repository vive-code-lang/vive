-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Derivation

/-! At an entry with one fresh result, every finite lexical execution has
    a corresponding Reference return. Conversely, each completed
    Reference execution follows the lexical computation and publishes
    its exact answer. The proofs permit arbitrary numbers of loop iterations. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

def callArgs (args : List UInt64) : Slots :=
  (args.map (fun x => some (Value.word x)) ++ [none]).toArray

def rawVars (args : List UInt64) : Scope := args.map (fun x => ("",x))

private theorem raw_from {slots : Slots} {args : List UInt64}
    (known : ∀ i w, args[i]? = some w → slots[k+i]? = some (some (.word w))) :
    Located slots ((List.range' k args.length).map (fun i => ("",Home.mk (.reg i) .word))) (rawVars args) := by
  induction args generalizing k with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.length_cons,List.range'_succ,List.map_cons]
    apply Located.cons
    · exact known 0 _ rfl
    · simp [Domain.contains,Domain.word,UInt64.le_iff_toNat_le]
      have := x.toNat_lt
      omega
    · apply ih
      intro i w h
      have := known (i+1) w h
      simpa only [Nat.add_assoc,Nat.add_comm 1 i] using this

abbrev start (q : CheckedProc) (args : List UInt64) := Machine.frame q (callArgs args)

private theorem initial (w : Worker) (count : args.length = w.output) (arity : w.proc.decl.args.length = w.output + 1) :
    ((Destination.of (origin w.output)).accept (rawVars args)).rep w graph policy m host
      (.next (start w.proc args) [] m,host) := by
  let slots := entrySlots w.proc (callArgs args)
  have read (i) (ok : i ≤ args.length) : slots[i]? = (callArgs args)[i]? := by
    have bound : i < (callArgs args).size := by simp [callArgs]; omega
    exact Array.getElem?_append_left bound
  have size : slots.size = w.proc.decl.slots.length := by
    simp [slots,entrySlots,callArgs,Proc.slots,count,arity]; omega
  have fresh : slots[w.output]? = some none := by rw [←count,read _ (by omega)]; simp [callArgs]
  have valid : Located slots (rawLayout w.output) (rawVars args) := by
    rw [rawLayout,←count,List.range_eq_range']
    apply raw_from
    intro i x h
    have ok := (List.getElem?_eq_some_iff.mp h).1
    rw [Nat.zero_add,read _ (by omega)]
    rw [callArgs,List.getElem?_toArray,List.getElem?_append_left (by simp; omega),List.getElem?_map,h]
    rfl
  rw [Destination.of_accept]
  exact ⟨.here 0,slots,⟨rfl,size,fresh,valid⟩,Reached.initial size,rfl⟩

private theorem raw_invocation (args : List UInt64) :
    invocation p (rawVars args) e out ↔ p.run args e out := by
  have eq : (rawVars args).map Prod.snd = args := by simp [rawVars,Function.comp_def]
  simp only [invocation,after,Procedure.run,Region.seq,Region.pure,eq]

private theorem finalized {w : Worker} (h : (({} : Edges).resolve result).rep w graph policy m host x) :
    ∃ y slots, result = .inr (.answer y) ∧ slots[w.output]? = some (y.map Value.word) ∧
      x = (.stop (.returned y.isSome slots) m,host) := by
  obtain ⟨loc,slots,out,_,rfl⟩ := h
  rcases result with vars | (l|r|v)
  · cases out
  · cases out
  · cases out
  · obtain ⟨rfl,value⟩ := out
    exact ⟨v,slots,rfl,value,rfl⟩

theorem Valid.forward (ok : Valid proc w) (count : args.length = w.output)
    (returns : proc.returns args value) :
    ∃ slots, Provider.Execution graph policy oracle (start w.proc args) [] m host
      (.returned value.isSome slots) m host ∧ slots[w.output]? = some (value.map Value.word) := by
  have impl := ok.sound _ graph policy oracle m host
  obtain ⟨_,_,path,out,_⟩ := impl.forward (initial w count ok.arity) ((raw_invocation args).mpr returns)
  obtain ⟨y,slots,eq,live,rfl⟩ := finalized out
  cases Signal.answer.inj (Sum.inr.inj eq)
  exact ⟨slots,Region.Reference.execution path,live⟩

theorem Valid.backward (ok : Valid proc w) (count : args.length = w.output)
    (returns : Provider.Execution graph policy oracle (start w.proc args) [] m host stop final last) :
    ∃ v slots, proc.returns args v ∧ slots[w.output]? = some (v.map Value.word) ∧
      stop = .returned v.isSome slots ∧ final = m ∧ last = host := by
  have impl := ok.sound _ graph policy oracle m host
  obtain ⟨_,path⟩ := Region.Reference.of_execution returns
  obtain ⟨_,_,_,_,_,_,src,out,_,rest,_,events,_⟩ :=
    impl.backward (initial w count ok.arity) path True.intro
  obtain ⟨v,slots,rfl,live,rfl⟩ := finalized out
  have run := (raw_invocation args).mp src
  obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp events.symm
  cases rest with
  | nil => exact ⟨v,slots,run,live,rfl,rfl,rfl⟩
  | cons step _ => cases step

theorem Valid.exec_iff (ok : Valid proc w) (count : args.length = w.output) :
    proc.returns args value ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start w.proc args) [] m = .ok (.returned value.isSome slots,m) ∧
      slots[w.output]? = some (value.map Value.word) := by
  constructor
  · intro source
    obtain ⟨slots,run,e⟩ := ok.forward (graph := graph) (policy := policy) (oracle := Provider.closed)
      (m := m) (host := ()) count source
    obtain ⟨_,k,h⟩ := run.closed
    exact ⟨k,slots,h,e⟩
  · rintro ⟨k,slots,run,e⟩
    obtain ⟨v,other,source,out,eq,_⟩ := ok.backward count
      (Provider.Execution.of_exec (oracle := Provider.closed) (host := ()) run)
    obtain ⟨_,rfl⟩ := Machine.Stop.returned.inj eq
    rw [e] at out
    cases value <;> cases v <;> simp_all

end Vive.Compiler.Correspondence.Lexical
