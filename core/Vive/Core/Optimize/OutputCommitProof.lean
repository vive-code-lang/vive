import Vive.Analysis.Reachable
import Vive.Core.IR.Operands.Laws
import Vive.Core.Optimize.OutputCommit
import Vive.Core.Reference.Refusal
import Vive.Core.Reference.Machine
import Vive.Core.Foreign.SlotEffects

namespace Vive.Core.OutputCommit
open Reference

/-- A normally returning suffix preserves memory and follows every
    accepted pack with the field values actually gathered by the machine. -/
theorem tail_exec {p : CheckedProc} {state : α} {result : β}
    (holds : Slots → α → Prop) (step : ∀ s st d fs vs next, holds s st → pack d fs st = some next →
      holds ((moveArgs s fs).set! d (some (.record vs))) next)
    (init : holds slots state) (cert : RecordFields.tail p pack finish reject pc state budget = result)
    (accepted : reject ≠ result)
    (run : Machine.exec program policy fuel ⟨p,pc,slots⟩ [] mem = .ok (.returned tag out,lastMem)) :
    ∃ st, holds out st ∧ finish tag st = result ∧ lastMem = mem := by
  induction budget generalizing pc slots state fuel with
  | zero => exact (accepted cert).elim
  | succ budget ih =>
    cases fuel with
    | zero => simp [Machine.exec,throw,MonadExceptOf.throw] at run
    | succ fuel =>
      rw [RecordFields.tail] at cert
      split at cert
      · rename_i ok site
        simp [Machine.exec,Machine.advance,site,bind,Except.bind,pure,Except.pure] at run
        rcases run with ⟨⟨rfl,rfl⟩,rfl⟩
        exact ⟨state,init,cert,rfl⟩
      · rename_i dst site
        simp [Machine.exec,Machine.advance,site,bind,Except.bind,pure,Except.pure] at run
        exact ih init cert run
      · rename_i d fs y n site
        split at cert
        · exact (accepted cert).elim
        rename_i next advanced
        cases got : fs.mapM (liveAt slots) with
        | error e => simp [Machine.exec,Machine.advance,site,runOp,got,bind,Except.bind,pure,Except.pure] at run
        | ok vs =>
          apply ih (step slots state d fs vs next init advanced) cert
          simpa [Machine.exec,Machine.advance,site,runOp,got,bind,Except.bind,pure,Except.pure,moveArgs] using run
      · exact (accepted cert).elim

/-- The certified suffix agrees with the actual reference machine. Packs and
    jumps on it cannot turn a normally returned result into a refusal. -/
theorem returnsOk_exec {p : CheckedProc} (cert : returnsOk p pc budget = true)
    (run : Machine.exec program policy fuel ⟨p,pc,slots⟩ [] mem =
      .ok (.returned tag out,lastMem)) : tag = true ∧ lastMem = mem := by
  obtain ⟨_,_,tag,memory⟩ := tail_exec (fun _ _ => True) (by intros; trivial) trivial cert (by decide) run
  exact ⟨tag,memory⟩

private theorem scan_sound (p : CheckedProc) (slot : Nat) (code : List Instr) (acc done : List Key)
    (checked : code.foldlM (collect p slot) acc = some done) :
    acc ⊆ done ∧ ∀ ins ∈ code, ∃ target,
      requirement p slot ins = some target ∧ ∀ k, target = some k → k ∈ done := by
  induction code generalizing acc with
  | nil =>
    cases Option.some.inj checked
    simp
  | cons ins rest ih =>
    rw [List.foldlM_cons] at checked
    obtain ⟨more,picked,run⟩ := Option.bind_eq_some.mp checked
    obtain ⟨target,hit,rfl⟩ := Option.map_eq_some'.mp picked
    obtain ⟨kept,all⟩ := ih _ run
    rw [List.forall_mem_cons]
    refine ⟨fun k m => kept (by cases target <;> simp [m]),⟨target,hit,?_⟩,all⟩
    exact fun _ got => kept (by simp [got])

/-- Every instruction of an ordinary selected producer passed its own rule.
    If it delegates custody, its actual callee/formal occurs in the closure. -/
theorem dependency_instruction {p : CheckedProc}
    (found : program.findProc? name = some p) (ordinary : p.decl.nativeLeaf.isSome = false)
    (checked : dependencies program (name,slot) = some deps) (member : instr ∈ p.code.toList) :
    ∃ target, requirement p slot instr = some target ∧ ∀ k, target = some k → k ∈ deps := by
  unfold dependencies at checked
  rw [found] at checked
  simp [ordinary] at checked
  rw [← Array.foldlM_toList] at checked
  exact (scan_sound p slot _ _ _ checked.2).2 _ member

/-- When a checked call actually mentions this result slot, a successful call
    enters a success-only suffix. On refusal the exact callee/formal is the
    dependency discharged by the closed set. -/
theorem call_requirement (present : slot ∈ args)
    (checked : requirement p slot (.step (.call name params args []) yes no) = some target) :
    returnsOk p yes p.code.size = true ∧ args.count slot = 1 ∧
    ∃ pos, args.findIdx? (· == slot) = some pos ∧ target = some (name,pos) := by
  simp [requirement,SlotUse.disjoint,present,guard,failure] at checked
  split at checked <;> try contradiction
  split at checked <;> try contradiction
  simp only [Option.some_bind] at checked
  obtain ⟨pos,hit,eq⟩ := Option.bind_eq_some.mp checked
  exact ⟨by assumption,by assumption,pos,hit,(Option.some.inj eq).symm⟩

/-- The existing foreign ABI publishes only staged outputs live on this exit. -/
theorem foreign_refusal_unpublished {d : Proc} {formal : Slot} (absent : d.liveOnExit false formal = false) :
    (formal,i) ∉ Foreign.exitWrites d (vacantParams d.args.zipIdx) false := by
  intro published
  have member := (Foreign.mem_exitWrites.mp published).2.2
  have ref : formal.name ∉ d.no := by simpa [Proc.liveOnExit] using absent
  exact ref (by simpa using member)

/-- A successful touching instruction cannot be followed by a normal
    refusal. This includes primitives whose refusal behavior is opaque. -/
theorem touching_success_returns {p : CheckedProc} {op : Op}
    (touch : SlotUse.disjoint slot op = false)
    (checked : requirement p slot (.step op yes no) = some target)
    (run : Machine.exec program policy fuel ⟨p,yes,slots⟩ [] mem =
      .ok (.returned tag out,lastMem)) : tag = true ∧ lastMem = mem := by
  apply returnsOk_exec (budget := p.code.size) _ run
  by_cases ok : returnsOk p yes p.code.size = true
  · exact ok
  · simp [requirement,touch,ok,guard,failure] at checked

/-- On a normally refusing continuation, the only touching instructions
    admitted by the scan are total transfers or a delegated windowless call.
    Other operations need success-only continuations for both outcomes. -/
theorem refusing_instruction {p : CheckedProc} {op : Op}
    (touch : SlotUse.disjoint slot op = false)
    (checked : requirement p slot (.step op yes no) = some target)
    (suffix : Machine.exec program policy fuel ⟨p,no,slots⟩ [] mem =
      .ok (.returned false out,lastMem)) :
    (∃ fields, op = .pack slot fields) ∨ (∃ src, op = .move src slot) ∨
      (∃ callee params args, op = .call callee params args []) := by
  have ok : returnsOk p yes p.code.size = true := by
    by_cases valid : returnsOk p yes p.code.size = true
    · exact valid
    · simp [requirement,touch,valid,guard,failure] at checked
  have blocked : returnsOk p no p.code.size = false := by
    cases cert : returnsOk p no p.code.size with
    | false => rfl
    | true => have impossible := (returnsOk_exec cert suffix).1; contradiction
  simp [requirement,touch,ok,guard,failure] at checked
  split at checked <;> simp_all [guard,failure]
  all_goals split at checked <;> first | assumption | contradiction

/-- A packed or moved descriptor cannot be published along a normally
    refusing execution: either the primitive errors or it takes its success edge. -/
theorem transfer_never_refuses {p : CheckedProc} {op : Op}
    (kind : (∃ fields, op = .pack slot fields) ∨ (∃ src, op = .move src slot))
    (checked : requirement p slot (.step op yes no) = some target)
    (actual : runOp policy slots mem op = .ok step)
    (suffix : Machine.exec program policy fuel ⟨p,if step.ok then yes else no,step.slots⟩ [] step.mem =
      .ok (.returned tag out,lastMem)) : tag = true := by
  have touch : SlotUse.disjoint slot op = false := by
    rcases kind with ⟨fields,rfl⟩ | ⟨src,rfl⟩ <;>
      dsimp only [SlotUse.disjoint,Operation.foldOperands,Operation.traverse] <;> simp
  have ok : step.ok = true := (runOp_outcome actual).resolve_right (by
    rcases kind with ⟨fields,rfl⟩ | ⟨src,rfl⟩ <;> exact Bool.false_ne_true)
  rw [ok] at suffix
  exact (touching_success_returns touch checked (by simpa using suffix)).1

/-- An actual primitive touching a selected output can occur only in a
    normally successful local invocation. Windowless calls instead delegate
    to their certified callee argument; the machine handles those with a stack. -/
theorem touching_primitive_returns {p : CheckedProc} {op : Op}
    (touch : SlotUse.disjoint slot op = false)
    (checked : requirement p slot (.step op yes no) = some target)
    (actual : runOp policy slots mem op = .ok step)
    (suffix : Machine.exec program policy fuel ⟨p,if step.ok then yes else no,step.slots⟩ [] step.mem =
      .ok (.returned tag out,lastMem)) : tag = true := by
  cases status : step.ok with
  | true => exact (touching_success_returns touch checked (by simpa [status] using suffix)).1
  | false =>
    cases tag with
    | true => rfl
    | false =>
      have refused := refusing_instruction touch checked (by simpa [status] using suffix)
      rcases refused with pack | move | ⟨_,_,_,rfl⟩
      · exact transfer_never_refuses (Or.inl pack) checked actual suffix
      · exact transfer_never_refuses (Or.inr move) checked actual suffix
      · simp [runOp,throw,MonadExceptOf.throw] at actual

/-- The producer check succeeds exactly when the root belongs to a finite closed
    set of supported producer slots, including recursive edges. -/
theorem preservesOnRefusal_iff :
    preservesOnRefusal program name slot = true ↔
    ∃ keys : List Key, (name,slot) ∈ keys ∧ ∀ key ∈ keys,
      ∃ deps, dependencies program key = some deps ∧ ∀ dep ∈ deps, dep ∈ keys := by
  have ok {α : Type} (r : Result α) : r.isOk = true ↔ ∃ x, r = .ok x := by
    cases r <;> simp <;> rfl
  have found (ds : Option (List Key)) (why : String) (deps : List Key) :
      ds.elim (.error why) Except.ok = .ok deps ↔ ds = some deps := by
    cases ds <;> simp
  rw [preservesOnRefusal, ok,
    Analysis.Reachable.extendFromRoots_iff (by simp [Analysis.Reachable.Closed]),
    Analysis.Reachable.admits_iff_finite_solution]
  simp only [List.mem_singleton, forall_eq, found]

/-- Every reachable, output-touching checked call names a member of the same
    finite set, with its unique concrete formal index and certified return edge. -/
theorem selected_call_obligations (selected : preservesOnRefusal program name slot = true) :
    ∃ keys : List Key, (name,slot) ∈ keys ∧
      ∀ key ∈ keys, ∀ (p : CheckedProc), program.findProc? key.1 = some p →
        p.decl.nativeLeaf.isSome = false → ∀ callee params args yes no,
        IR.Instruction.step (Op.call callee params args []) yes no ∈ p.code.toList → key.2 ∈ args →
        returnsOk p yes p.code.size = true ∧ args.count key.2 = 1 ∧
          ∃ pos, args.findIdx? (· == key.2) = some pos ∧ (callee,pos) ∈ keys := by
  obtain ⟨keys,root,closed⟩ := preservesOnRefusal_iff.mp selected
  refine ⟨keys,root,?_⟩
  intro key member p found ordinary callee params args yes no instr used
  obtain ⟨deps,checked,children⟩ := closed key member
  obtain ⟨target,rule,edge⟩ := dependency_instruction found ordinary checked instr
  obtain ⟨ok,once,pos,index,value⟩ := call_requirement used rule
  exact ⟨ok,once,pos,index,children _ (edge _ value)⟩

end Vive.Core.OutputCommit
