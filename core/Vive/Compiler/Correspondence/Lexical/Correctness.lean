-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Derivation

/-! At an entry with one fresh result, every finite lexical execution has
    a corresponding Reference return. Conversely, each completed
    Reference execution follows the lexical computation and publishes
    its exact answer. The proofs permit arbitrary numbers of loop iterations. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

open Region.Reference (World Activated)

def rawVars (args : List UInt64) : Scope := args.map (fun x => (.named "",x))

private theorem raw_from {slots : Slots} {args : List UInt64}
    (known : ∀ i w, args[i]? = some w → slots[k+i]? = some (some (.word w))) :
    Located slots ((List.range' k args.length).map (fun i => (.named "",Home.mk (.reg i) .word))) (rawVars args) := by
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

private theorem initial (w : Worker) (count : args.length = w.output) (arity : w.proc.decl.args.length = w.output + 1) :
    ((Destination.of (origin w.output)).accept (rawVars args)).rep w graph policy (m,host)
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
  have holes : vacant slots (w.vacancies 0) := by
    intro i hi
    obtain ⟨⟨lo,up⟩,locals⟩ := Worker.bounds hi
    have base : (callArgs args).size = w.output+1 := by simp [callArgs,count]
    have inside : i-(callArgs args).size < w.proc.decl.locals.length := by
      simp only [Proc.slots,List.length_append] at up
      omega
    rw [show slots = _ from entry_vacant_locals locals (callArgs args),
      Array.getElem?_append_right (by omega)]
    simp [inside]
  rw [Destination.of_accept]
  exact ⟨⟨.here 0,slots,⟨rfl,size,fresh,holes,valid⟩,rfl⟩,Reached.initial size⟩

private theorem raw_invocation (args : List UInt64) :
    invocation p (rawVars args) e out ↔ p.run args e out := by
  have eq : (rawVars args).map Prod.snd = args := by simp [rawVars,Function.comp_def]
  simp only [invocation,after,Procedure.run,Region.seq,Region.pure,eq]

private theorem finalized {w : Worker} (h : (({} : Edges).resolve result).presence w world x) :
    ∃ y slots, result = .inr (.answer y) ∧ produced w.output w.result y slots ∧
      x = (.stop (.returned y.isSome slots) world.1,world.2) := by
  obtain ⟨loc,slots,out,rfl⟩ := h
  rcases result with vars | (l|r|v)
  · cases out
  · cases out
  · cases out
  · obtain ⟨rfl,value⟩ := out
    exact ⟨v,slots,rfl,value,rfl⟩

theorem Valid.produce (ok : Valid proc w) (count : args.length = w.output)
    (agreement : Agreement w.imports graph policy oracle calls meaning)
    (run : proc.yields args trace value) (received : Region.Trace meaning before trace after_) :
    ∃ slots, Activated graph policy oracle calls (start w.proc args) before.1 before.2
      (.returned value.isSome slots) after_.1 after_.2 ∧ produced w.output w.result value slots := by
  have impl := ok.sound _ graph policy oracle calls meaning agreement
  have src := (raw_invocation args).mpr run
  obtain ⟨_,_,path,out,_⟩ := impl.forward (a := (rawVars args,before)) (b := (.inr (.answer value),after_))
    (initial w count ok.arity) ⟨rfl,_,src,received⟩
  obtain ⟨y,slots,eq,live,rfl⟩ := finalized out.1
  cases Signal.answer.inj (Sum.inr.inj eq)
  exact ⟨slots,⟨_,path⟩,live⟩

theorem Valid.observe (ok : Valid proc w) (count : args.length = w.output)
    (agreement : Agreement w.imports graph policy oracle calls meaning)
    (run : Activated graph policy oracle calls (start w.proc args) m host stop final last) :
    ∃ value slots trace, proc.yields args trace value ∧ Region.Trace meaning (m,host) trace (final,last) ∧
      produced w.output w.result value slots ∧ stop = .returned value.isSome slots := by
  have impl := ok.sound _ graph policy oracle calls meaning agreement
  obtain ⟨_,path⟩ := run
  obtain ⟨⟨b,m',h'⟩,_,_,_,_,_,⟨_,trace,src,calls⟩,out,_,rest,_⟩ :=
    impl.backward (a := (rawVars args,(m,host))) (initial w count ok.arity) path True.intro
  obtain ⟨v,slots,rfl,live,rfl⟩ := finalized out.1
  have result := (raw_invocation args).mp src
  cases rest with
  | nil => exact ⟨v,slots,trace,result,calls,live,rfl⟩
  | cons step _ => cases step

private def silent : Responses σ := fun _ _ _ => False

theorem Valid.forward (ok : Valid proc ⟨q,i,d,isolated⟩) (count : args.length = i)
    (returns : proc.returns args value) :
    ∃ slots, Provider.Execution graph policy oracle (start q args) [] m host
      (.returned value.isSome slots) m host ∧ slots[i]? = some (value.map Value.word) := by
  obtain ⟨slots,run,out⟩ := ok.produce count
    (Agreement.isolated (accepts := silent) (p := graph) (policy := policy) (oracle := oracle))
    returns (Region.Trace.nil (a := (m,host)))
  exact ⟨slots,Activated.actual (fun r => r) run,out.1⟩

theorem Valid.backward (ok : Valid proc ⟨q,i,d,isolated⟩) (count : args.length = i)
    (returns : Provider.Execution graph policy oracle (start q args) [] m host stop final last) :
    ∃ v slots, proc.returns args v ∧ slots[i]? = some (v.map Value.word) ∧
      stop = .returned v.isSome slots ∧ final = m ∧ last = host := by
  obtain ⟨v,slots,_,src,t,out,answer⟩ :=
    ok.observe count (Agreement.isolated (accepts := silent)) (Region.Reference.actual_activated returns)
  cases t with
  | nil => exact ⟨v,slots,src,out.1,answer,rfl,rfl⟩
  | cons impossible _ => cases impossible

theorem Valid.exec_iff (ok : Valid proc ⟨q,i,d,isolated⟩) (count : args.length = i) :
    proc.returns args value ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start q args) [] m = .ok (.returned value.isSome slots,m) ∧
      slots[i]? = some (value.map Value.word) := by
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
