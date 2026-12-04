-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Derivation

/-! At an entry with fresh result places, every finite lexical execution has
    a corresponding Reference return. Conversely, each completed
    Reference execution follows the lexical computation and publishes
    its exact answer. The proofs permit arbitrary numbers of loop iterations. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

open Region.Reference (World Activated)

def rawVars (args : List UInt64) : Scope := [(.named "",args)]

private theorem raw_from {slots : Slots} {args : List UInt64}
    (known : ∀ i w, args[i]? = some w → slots[k+i]? = some (some (.word w))) :
    represents slots ((List.range' k args.length).map IR.Arg.reg) args := by
  induction args generalizing k with
  | nil => exact True.intro
  | cons x xs ih =>
    rw [List.length_cons,List.range'_succ,List.map_cons]
    constructor
    · exact known 0 _ rfl
    · apply ih
      intro i w h
      have := known (i+1) w h
      simpa only [Nat.add_assoc,Nat.add_comm 1 i] using this

private theorem initial (w : Worker) (plain : w.ports = []) (vector : w.encoding = .packet) (count : args.length = w.output) (arity : w.proc.decl.args.length = w.output + w.result.width) :
    ((Destination.of (origin w.output)).accept (rawVars args)).rep w graph policy Roots.empty (m,host)
      (.next (start w.proc args w.result.width) [] m,host) := by
  let slots := entrySlots w.proc (callArgs args w.result.width)
  have read (i) (ok : i < args.length + w.result.width) : slots[i]? = (callArgs args w.result.width)[i]? := by
    have bound : i < (callArgs args w.result.width).size := by simp [callArgs]; omega
    exact Array.getElem?_append_left bound
  have size : slots.size = w.proc.decl.slots.length := by
    simp [slots,entrySlots,callArgs,Proc.slots,count,arity]; omega
  have fresh : vacant slots w.outputs := by
    intro i mem
    have fit : w.output ≤ i ∧ i < w.output+w.result.width := by
      simp [Worker.outputs,Worker.width,vector,Encoding.width] at mem
      omega
    rw [read _ (by omega),callArgs,List.getElem?_toArray,List.getElem?_append_right (by simp; omega)]
    simp [show i-args.length < w.result.width by omega]
  have valid : Located slots (rawLayout w.output) (rawVars args) := by
    rw [rawLayout,rawAt,List.length_range,←count,List.range_eq_range']
    refine .cons ?_ ((Shape.row_iff _).mpr (raw_words args)) .nil
    apply raw_from
    intro i x h
    have ok := (List.getElem?_eq_some_iff.mp h).1
    rw [Nat.zero_add,read _ (by omega)]
    rw [callArgs,List.getElem?_toArray,List.getElem?_append_left (by simp; omega),List.getElem?_map,h]
    rfl
  have holes : vacant slots (w.vacancies 0) := Worker.holes (by simp [callArgs,count,Worker.width,vector,Encoding.width])
  rw [Destination.of_accept]
  exact ⟨⟨.here 0,slots,by rw [plain]; exact Ports.no_ports,⟨rfl,size,Position.vacant fresh _,holes,valid⟩,rfl⟩,Reached.initial size⟩

private theorem raw_invocation (args : List UInt64) :
    invocation p (rawVars args) e out ↔ p.run args e out := by
  have eq : (rawVars args).flatMap Prod.snd = args := by simp [rawVars]
  simp only [invocation,after,Procedure.run,Region.seq,Region.pure,eq]

private theorem finalized {w : Worker} (h : (({} : Edges).resolve result).presence w roots world x) :
    ∃ y slots, result = .inr (.answer y) ∧ w.encoding.present w.output w.result y slots ∧ w.ports.hold roots slots ∧
      x = (.stop (.returned (w.encoding.flag y) slots) world.1,world.2) := by
  obtain ⟨loc,slots,held,out,rfl⟩ := h
  rcases result with vars | (l|r|v)
  · cases out
  · cases out
  · cases out
  · obtain ⟨rfl,value⟩ := out
    exact ⟨v,slots,rfl,value,held,rfl⟩

private theorem raw_plan (site : SmallStep.Activation) :
    (entryPlan proc).code site (rawVars args) = (syntaxPlan.procedure proc).code site args := by
  have eq : (rawVars args).flatMap Prod.snd = args := by simp [rawVars]
  change SmallStep.Code.seq (.done (arguments proc ((rawVars args).flatMap Prod.snd))) _ = _
  rw [eq]
  rfl

private theorem publish_silent {result : Flow} : ¬SmallStep.Notices supply mark (SmallStep.publish result) w := by
  intro h
  rcases result with _|(_|_|_) <;> cases h

theorem Implements.notices (body : Implements w at_ (entryPlan proc) ({} : Edges).resolve)
    (agreement : Agreement w.imports graph policy oracle calls meaning roots probe)
    (env : SmallStep.Listener SmallStep.Activation probe.focus meaning)
    (ready : (at_ (rawVars args)).rep w graph policy roots before x) :
    SmallStep.Notices env.supply env.marks (SmallStep.invoke env.site proc args) before ↔
      ∃ i, SmallStep.Detects (Region.Reference.activation graph policy oracle calls) probe.focus.location i x := by
  let ok := body _ graph policy oracle calls meaning roots agreement
  have v := ok.visible env (a := rawVars args) ready
  unfold SmallStep.invoke
  change SmallStep.Notices _ _ (((syntaxPlan.procedure proc).code env.site args).seq _) _ ↔ _
  rw [←raw_plan env.site]
  constructor
  · intro seen
    rcases SmallStep.Notices.seq.mp seen with here|⟨_,_,_,last⟩
    · exact v.forward here
    · exact (publish_silent last).elim
  · rintro ⟨_,marked⟩
    rcases v.backward marked with here|⟨_,_,_,_,_,_,end_,_,seen,_⟩
    · exact .first here
    · obtain ⟨_,_,_,_,_,rfl⟩ := finalized end_.1
      rcases SmallStep.Detects.first seen with (bad|bad)|⟨_,_,bad,_⟩ <;> contradiction

theorem Implements.safe (body : Implements w at_ (entryPlan proc) ({} : Edges).resolve)
    (agreement : Agreement w.imports graph policy oracle calls meaning roots)
    (env : SmallStep.Environment SmallStep.Activation (w.imports.Allows roots) meaning)
    (ready : (at_ (rawVars args)).rep w graph policy roots before x) :
    SmallStep.Safe env.offers env.reply (SmallStep.invoke env.site proc args) before := by
  let ok := body _ graph policy oracle calls meaning roots agreement
  unfold SmallStep.invoke
  change SmallStep.Safe _ _ (((syntaxPlan.procedure proc).code env.site args).seq _) _
  rw [←raw_plan env.site]
  refine .seq (ok.safe env (a := rawVars args) ready) ?_
  intro v z ran
  obtain ⟨_,post,_⟩ := ok.reached env (x := rawVars args) ready ran
  obtain ⟨_,_,rfl,_⟩ := finalized post
  exact .done

theorem Implements.produce (body : Implements w at_ (entryPlan proc) ({} : Edges).resolve)
    (agreement : Agreement w.imports graph policy oracle calls meaning roots)
    (ready : (at_ (rawVars args)).rep w graph policy roots before (.next frame [] before.1,before.2))
    (run : proc.yields args trace value) (received : Region.Trace meaning before trace after_) :
    ∃ slots, Activated graph policy oracle calls frame before.1 before.2
      (.returned (w.encoding.flag value) slots) after_.1 after_.2 ∧ w.encoding.present w.output w.result value slots ∧ w.ports.hold roots slots := by
  have impl := (body _ graph policy oracle calls meaning roots agreement).tracks
  have src := (raw_invocation args).mpr run
  obtain ⟨_,_,path,out,_⟩ := impl.forward (a := (rawVars args,before)) (b := (.inr (.answer value),after_))
    ready ⟨rfl,_,src,received⟩
  obtain ⟨y,slots,eq,live,held,rfl⟩ := finalized out.1
  cases Signal.answer.inj (Sum.inr.inj eq)
  exact ⟨slots,⟨_,path⟩,live,held⟩

theorem Implements.observe (body : Implements w at_ (entryPlan proc) ({} : Edges).resolve)
    (agreement : Agreement w.imports graph policy oracle calls meaning roots)
    (ready : (at_ (rawVars args)).rep w graph policy roots (m,host) (.next frame [] m,host))
    (run : Activated graph policy oracle calls frame m host stop final last) :
    ∃ value slots trace, proc.yields args trace value ∧ Region.Trace meaning (m,host) trace (final,last) ∧
      w.encoding.present w.output w.result value slots ∧ w.ports.hold roots slots ∧ stop = .returned (w.encoding.flag value) slots := by
  have impl := (body _ graph policy oracle calls meaning roots agreement).tracks
  obtain ⟨_,path⟩ := run
  obtain ⟨⟨b,m',h'⟩,_,_,_,_,_,⟨_,trace,src,calls⟩,out,_,rest,_⟩ :=
    impl.backward (a := (rawVars args,(m,host))) ready path True.intro
  obtain ⟨v,slots,rfl,live,held,rfl⟩ := finalized out.1
  have result := (raw_invocation args).mp src
  cases rest with
  | nil => exact ⟨v,slots,trace,result,calls,live,held,rfl⟩
  | cons step _ => cases step

theorem Valid.produce (ok : Valid proc w) (count : args.length = w.output)
    (agreement : Agreement w.imports graph policy oracle calls meaning)
    (run : proc.yields args trace value) (received : Region.Trace meaning before trace after_) :
    ∃ slots, Activated graph policy oracle calls (start w.proc args w.result.width) before.1 before.2
      (.returned value.isSome slots) after_.1 after_.2 ∧ published w.output w.result value slots := by
  obtain ⟨slots,ran,out,_⟩ := ok.sound.produce agreement (initial w ok.plain ok.vector count ok.arity) run received
  rw [ok.vector] at ran out
  exact ⟨slots,ran,out⟩

theorem Valid.observe (ok : Valid proc w) (count : args.length = w.output)
    (agreement : Agreement w.imports graph policy oracle calls meaning)
    (run : Activated graph policy oracle calls (start w.proc args w.result.width) m host stop final last) :
    ∃ value slots trace, proc.yields args trace value ∧ Region.Trace meaning (m,host) trace (final,last) ∧
      published w.output w.result value slots ∧ stop = .returned value.isSome slots := by
  obtain ⟨v,slots,trace,src,calls,out,_,eq⟩ := ok.sound.observe agreement (initial w ok.plain ok.vector count ok.arity) run
  rw [ok.vector] at out eq
  exact ⟨v,slots,trace,src,calls,out,eq⟩

private def silent : Responses σ := fun _ _ _ => False

theorem Valid.forward (ok : Valid proc ⟨q,i,d,isolated,[],.packet⟩) (one : d.width = 1) (count : args.length = i)
    (returns : proc.returns args value) :
    ∃ slots, Provider.Execution graph policy oracle (start q args) [] m host
      (.returned value.isSome slots) m host ∧ slots[i]? = some (value.map Value.word) := by
  obtain ⟨slots,run,out⟩ := ok.produce count
    (Agreement.isolated (accepts := silent) (p := graph) (policy := policy) (oracle := oracle))
    returns (Region.Trace.nil (a := (m,host)))
  change Activated graph policy oracle _ (start q args d.width) _ _ (.returned (Packet.atom value).isSome slots) _ _ at run
  rw [one,Packet.atom_isSome] at run
  exact ⟨slots,Activated.actual (fun r => r) run,((published_atom one).mp out).1⟩

theorem Valid.backward (ok : Valid proc ⟨q,i,d,isolated,[],.packet⟩) (one : d.width = 1) (count : args.length = i)
    (returns : Provider.Execution graph policy oracle (start q args) [] m host stop final last) :
    ∃ v slots, proc.returns args v ∧ slots[i]? = some (v.map Value.word) ∧
      stop = .returned v.isSome slots ∧ final = m ∧ last = host := by
  rw [show start q args = start q args d.width by rw [one]] at returns
  obtain ⟨v,slots,_,src,t,out,answer⟩ :=
    ok.observe count (Agreement.isolated (accepts := silent)) (Region.Reference.actual_activated returns)
  have value : emitted i 1 v slots := by rw [←one]; exact out.1
  obtain ⟨a,rfl⟩ := value.one
  rw [Packet.atom_isSome] at answer
  cases t with
  | nil => exact ⟨a,slots,src,emitted_atom.mp value,answer,rfl,rfl⟩
  | cons impossible _ => cases impossible

theorem Valid.exec_iff (ok : Valid proc ⟨q,i,d,isolated,[],.packet⟩) (one : d.width = 1) (count : args.length = i) :
    proc.returns args value ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start q args) [] m = .ok (.returned value.isSome slots,m) ∧
      slots[i]? = some (value.map Value.word) := by
  constructor
  · intro source
    obtain ⟨slots,run,e⟩ := ok.forward (graph := graph) (policy := policy) (oracle := Provider.closed)
      (m := m) (host := ()) one count source
    obtain ⟨_,k,h⟩ := run.closed
    exact ⟨k,slots,h,e⟩
  · rintro ⟨k,slots,run,e⟩
    obtain ⟨v,other,source,out,eq,_⟩ := ok.backward one count
      (Provider.Execution.of_exec (oracle := Provider.closed) (host := ()) run)
    obtain ⟨_,rfl⟩ := Machine.Stop.returned.inj eq
    rw [e] at out
    cases value <;> cases v <;> simp_all

end Vive.Compiler.Correspondence.Lexical
