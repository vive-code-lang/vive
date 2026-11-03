import Vive.Core.Native.OutputCommit
import Vive.Core.Reference.Machine
import Vive.Core.Foreign

namespace Vive.Core.Native.OutputCommit
open Reference

/-- The certified suffix agrees with the actual reference machine. Packs and
    jumps on it cannot turn a normally returned result into a refusal. -/
theorem returnsOk_exec {p : CheckedProc} (cert : returnsOk p pc budget = true)
    (run : Machine.exec program policy fuel ⟨p,pc,slots⟩ [] mem =
      .ok (.returned tag out,lastMem)) : tag = true ∧ lastMem = mem := by
  induction budget generalizing pc slots fuel with
  | zero => simp [returnsOk] at cert
  | succ budget ih =>
    cases fuel with
    | zero => simp [Machine.exec,throw,MonadExceptOf.throw] at run
    | succ fuel =>
      cases ins : p.code[pc]? with
      | none => simp [returnsOk,ins] at cert
      | some instr =>
        cases instr with
        | fault => simp [returnsOk,ins] at cert
        | ret ok =>
          simp [returnsOk,ins] at cert
          simp [Machine.exec,Machine.advance,ins,bind,Except.bind,pure,Except.pure] at run
          rcases run with ⟨⟨rfl,rfl⟩,rfl⟩
          exact ⟨cert,rfl⟩
        | jump dst =>
          simp [returnsOk,ins] at cert
          simp [Machine.exec,Machine.advance,ins,bind,Except.bind,pure,Except.pure] at run
          exact ih cert run
        | step op yes no =>
          cases op <;> try simp [returnsOk,ins] at cert
          case pack dst fields =>
            cases gathered : fields.mapM (liveAt slots) with
            | error err =>
              simp [Machine.exec,Machine.advance,ins,runOp,gathered,bind,Except.bind,pure,Except.pure] at run
            | ok values =>
              apply ih cert
              simpa [Machine.exec,Machine.advance,ins,runOp,gathered,bind,Except.bind,pure,Except.pure] using run

private theorem scan_sound (p : CheckedProc) (slot : Nat) (code : List Instr) (acc done : List Key)
    (checked : scan p slot code acc = some done) :
    (∀ k ∈ acc, k ∈ done) ∧ ∀ instr ∈ code, ∃ target,
      requirement p slot instr = some target ∧ ∀ k, target = some k → k ∈ done := by
  induction code generalizing acc with
  | nil =>
    simp [scan] at checked
    subst done
    simp
  | cons first rest ih =>
    cases req : requirement p slot first with
    | none => simp [scan,req] at checked
    | some target =>
      let next := target.elim acc (· :: acc)
      have result := ih next (by simpa [scan,req,next] using checked)
      have retained (k : Key) (h : k ∈ acc) : k ∈ next := by
        cases target <;> simp [next,h]
      refine ⟨fun k h => result.1 k (retained k h),?_⟩
      intro instr member
      rcases List.mem_cons.mp member with rfl | later
      · refine ⟨target,req,?_⟩
        intro k equal
        apply result.1
        simp [next,equal]
      · exact result.2 _ later

/-- Every instruction of an ordinary selected producer passed its own rule.
    If it delegates custody, its actual callee/formal occurs in the closure. -/
theorem dependency_instruction {p : CheckedProc}
    (found : program.findProc? name = some p) (ordinary : p.decl.foreignSymbol.isSome = false)
    (checked : dependencies program (name,slot) = some deps) (member : instr ∈ p.code.toList) :
    ∃ target, requirement p slot instr = some target ∧ ∀ k, target = some k → k ∈ deps := by
  by_cases allowed : p.decl.args[slot]?.any (eligible p) = true
  · have run : scan p slot p.code.toList [] = some deps := by
      simpa only [dependencies,Prod.fst,Prod.snd,found,Option.bind,allowed,ordinary,
        Bool.false_eq_true,if_true,if_false] using checked
    exact (scan_sound p slot _ _ _ run).2 _ member
  · simp only [dependencies,Prod.fst,Prod.snd,found,Option.bind,allowed,Bool.false_eq_true,if_false] at checked
    contradiction

/-- When a checked call actually mentions this result slot, a successful call
    enters a success-only suffix. On refusal the exact callee/formal is the
    dependency discharged by the closed set. -/
theorem call_requirement (present : slot ∈ args)
    (checked : requirement p slot (.step (.call name params args []) yes no) = some target) :
    returnsOk p yes p.code.size = true ∧ args.count slot = 1 ∧
    ∃ pos, args.findIdx? (· == slot) = some pos ∧ target = some (name,pos) := by
  by_cases ok : returnsOk p yes p.code.size = true
  · by_cases unique : args.count slot = 1
    · cases pos : args.findIdx? (· == slot) with
      | none => simp [requirement,SlotUse.disjoint,guard,failure,present,ok,unique,pos] at checked
      | some i =>
        have same : some (name,i) = target := by
          simpa [requirement,SlotUse.disjoint,guard,failure,present,ok,unique,pos] using checked
        exact ⟨ok,unique,i,rfl,same.symm⟩
    · simp [requirement,SlotUse.disjoint,guard,failure,present,ok,unique] at checked
  · simp [requirement,SlotUse.disjoint,guard,failure,present,ok] at checked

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
  cases op <;> try solve | simp [requirement,touch,ok,blocked,guard,failure] at checked
  case pack dst fields =>
    by_cases same : dst = slot
    · subst dst; exact Or.inl ⟨fields,rfl⟩
    · simp [requirement,touch,ok,same,guard,failure] at checked
  case move src dst =>
    by_cases same : dst = slot
    · subst dst; exact Or.inr (Or.inl ⟨src,rfl⟩)
    · simp [requirement,touch,ok,same,guard,failure] at checked
  case call callee params args windows =>
    cases windows with
    | nil => exact Or.inr (Or.inr ⟨callee,params,args,rfl⟩)
    | cons window rest => simp [requirement,touch,ok,blocked,guard,failure] at checked

/-- A packed or moved descriptor cannot be published along a normally
    refusing execution: either the primitive errors or it takes its success edge. -/
theorem transfer_never_refuses {p : CheckedProc} {op : Op}
    (kind : (∃ fields, op = .pack slot fields) ∨ (∃ src, op = .move src slot))
    (checked : requirement p slot (.step op yes no) = some target)
    (actual : runOp policy slots mem op = .ok step)
    (suffix : Machine.exec program policy fuel ⟨p,if step.ok then yes else no,step.slots⟩ [] step.mem =
      .ok (.returned tag out,lastMem)) : tag = true := by
  have touch : SlotUse.disjoint slot op = false := by
    rcases kind with ⟨fields,rfl⟩ | ⟨src,rfl⟩ <;> simp [SlotUse.disjoint,Operation.foldOperands,Operation.traverse]
  have ok : step.ok = true := by
    rcases kind with ⟨fields,rfl⟩ | ⟨src,rfl⟩
    · cases args : fields.mapM (liveAt slots) with
      | error err => simp [runOp,args,bind,Except.bind] at actual
      | ok vals =>
        simp [runOp,args,bind,Except.bind,pure,Except.pure] at actual
        subst step
        rfl
    · cases val : liveAt slots src with
      | error err => simp [runOp,val,bind,Except.bind] at actual
      | ok v =>
        simp [runOp,val,bind,Except.bind,pure,Except.pure] at actual
        subst step
        rfl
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

private theorem pendingKeys_mem (seen deps added : List Key) (key : Key) :
    key ∈ pendingKeys seen deps added ↔ key ∈ added ∨ (key ∈ deps ∧ key ∉ seen) := by
  induction deps generalizing added with
  | nil => simp [pendingKeys]
  | cons head rest ih =>
    by_cases same : key = head
    · subst key
      by_cases old : head ∈ seen <;> simp [pendingKeys,old,ih]
    · by_cases old : head ∈ seen <;> simp [pendingKeys,old,same,ih]

private def Supported (program : Checked) (keys : List Key) (key : Key) : Prop :=
  ∃ deps, dependencies program key = some deps ∧ ∀ dep ∈ deps, dep ∈ keys

private theorem close_sound (program : Checked) (fuel : Nat) (seen pending done : List Key)
    (known : ∀ k ∈ seen, k ∈ pending ∨ Supported program seen k)
    (closed : close program seen pending fuel = some done) :
    (∀ k ∈ seen, k ∈ done) ∧ ∀ k ∈ done, Supported program done k := by
  induction fuel generalizing seen pending done with
  | zero =>
    cases pending with
    | nil =>
      simp [close] at closed
      subst done
      exact ⟨fun _ h => h,fun k h => by simpa using known k h⟩
    | cons key rest => simp [close] at closed
  | succ fuel ih =>
    cases pending with
    | nil =>
      simp [close] at closed
      subst done
      exact ⟨fun _ h => h,fun k h => by simpa using known k h⟩
    | cons key rest =>
      cases ds : dependencies program key with
      | none => simp [close,ds] at closed
      | some deps =>
        let fresh := pendingKeys seen deps []
        have contained (k : Key) (h : k ∈ seen) : k ∈ fresh ++ seen := List.mem_append_right _ h
        have newly (k : Key) (h : k ∈ deps) : k ∈ fresh ++ seen := by
          by_cases old : k ∈ seen
          · exact contained _ old
          · exact List.mem_append_left _ ((pendingKeys_mem ..).mpr (Or.inr ⟨h,old⟩))
        have next (k : Key) (h : k ∈ fresh ++ seen) :
            k ∈ fresh ++ rest ∨ Supported program (fresh ++ seen) k := by
          rcases List.mem_append.mp h with h | h
          · exact Or.inl (List.mem_append_left _ h)
          · rcases known k h with todo | ⟨ds',valid,within⟩
            · rcases List.mem_cons.mp todo with rfl | later
              · exact Or.inr ⟨deps,ds,newly⟩
              · exact Or.inl (List.mem_append_right _ later)
            · exact Or.inr ⟨ds',valid,fun dep member => contained _ (within dep member)⟩
        have result := ih (fresh ++ seen) (fresh ++ rest) done next (by simpa [close,ds,fresh] using closed)
        exact ⟨fun k h => result.1 k (contained k h),result.2⟩

/-- Selection produces a finite closed set of actual producer obligations,
    including recursive edges. Every dependency of every member is included. -/
theorem preservesOnRefusal_closed (cert : preservesOnRefusal program name slot = true) :
    ∃ keys : List Key, (name,slot) ∈ keys ∧ ∀ key ∈ keys,
      ∃ deps, dependencies program key = some deps ∧ ∀ dep ∈ deps, dep ∈ keys := by
  unfold preservesOnRefusal at cert
  dsimp only at cert
  generalize eq : close program [(name,slot)] [(name,slot)]
    (program.procs.foldl (fun n p => n+p.decl.args.length) 0) = result at cert
  cases result with
  | none => contradiction
  | some keys =>
    have source := close_sound program _ _ _ _ (fun _ h => Or.inl h) eq
    exact ⟨keys,source.1 _ (by simp),source.2⟩

/-- Every reachable, output-touching checked call names a member of the same
    finite set, with its unique concrete formal index and certified return edge. -/
theorem selected_call_obligations (selected : preservesOnRefusal program name slot = true) :
    ∃ keys : List Key, (name,slot) ∈ keys ∧
      ∀ key ∈ keys, ∀ (p : CheckedProc), program.findProc? key.1 = some p →
        p.decl.foreignSymbol.isSome = false → ∀ callee params args yes no,
        IR.Instruction.step (Op.call callee params args []) yes no ∈ p.code.toList → key.2 ∈ args →
        returnsOk p yes p.code.size = true ∧ args.count key.2 = 1 ∧
          ∃ pos, args.findIdx? (· == key.2) = some pos ∧ (callee,pos) ∈ keys := by
  obtain ⟨keys,root,closed⟩ := preservesOnRefusal_closed selected
  refine ⟨keys,root,?_⟩
  intro key member p found ordinary callee params args yes no instr used
  obtain ⟨deps,checked,children⟩ := closed key member
  obtain ⟨target,rule,edge⟩ := dependency_instruction found ordinary checked instr
  obtain ⟨ok,once,pos,index,value⟩ := call_requirement used rule
  exact ⟨ok,once,pos,index,children _ (edge _ value)⟩

end Vive.Core.Native.OutputCommit
