-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame
import Vive.Core.Optimize.Elision.Certificate
import Vive.Core.Optimize.Elision.Provider
import Vive.Core.Optimize.Elision.Reference

namespace Vive.Core.Optimizer.Elision
open Reference
open Loops.Incoming (length length_congr)

theorem values_eq (eq : s[x.slot]? = t[x.slot]?) : values s x = values t x := by
  cases x with
  | word i => exact congrArg Int.ofNat (Range.word_eq eq)
  | size i => exact congrArg Int.ofNat (extent_congr (congrArg Option.join eq))

private theorem store (raw : runOp policy s m (.store v i val) = .ok out) :
    values out.slots x = values s x := by
  by_cases hit : x.slot = v
  · obtain ⟨owner,live,more⟩ := Result.bind_ok raw
    cases owner <;> try contradiction
    · rename_i epoch cells
      obtain ⟨idx,_,more⟩ := Result.bind_ok more
      obtain ⟨word,_,done⟩ := Result.bind_ok more
      dsimp only at done
      split at done <;> cases done
      · rfl
      · have bound : v < s.size := by
          by_cases h : v < s.size
          · exact h
          simp [liveAt,Array.getElem?_eq_none (Nat.le_of_not_gt h)] at live
        have after := liveAt_set_self (s := s) bound (.owner epoch (cells.set! idx.toNat word))
        have was : s[v]?.join = some (.owner epoch cells) := by
          unfold liveAt at live
          split at live <;> simp_all
        have now : (s.set! v (some (.owner epoch (cells.set! idx.toNat word))))[v]?.join =
            some (.owner epoch (cells.set! idx.toNat word)) := by simp [Array.set!_eq_setIfInBounds,bound]
        cases x <;> simp only [Variable.slot] at hit <;> subst v <;>
          simp only [values,Range.word,readArg,extent,was,now,length,readLength,after,live,pure,bind,Except.pure,Except.bind,
            Except.toOption,Option.getD_some] <;> simp [Array.set!_eq_setIfInBounds]
  · apply values_eq
    apply Range.reference_writes raw (show Range.writtenSlots out.ok (.store v i val) =
      some (if out.ok then [v] else []) from rfl)
    split <;> simp [hit]

private def obs (s : Slots) (i : Nat) := (values s (.word i), values s (.size i))

private def observe (s : Slots) (i : Nat) := (s[i]?).map fun value => obs #[value] 0

private theorem observes (s : Slots) (i : Nat) :
    observe s i = if i < s.size then some (obs s i) else none := by
  by_cases h : i < s.size
  · have slot : (#[s[i]])[0]?.join = s[i]?.join := by simp [h]
    have eq : Range.word #[s[i]] 0 = Range.word s i := by
      simp only [Range.word,readArg,liveAt,slot]
      cases s[i]?.join <;> rfl
    simp [observe,h,obs,values,eq,extent_congr slot]
  · simp [observe,h,Array.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem observed (same : observe t x.slot = observe s x.slot) : values t x = values s x := by
  rw [observes,observes] at same
  split at same <;> split at same <;> try contradiction
  · have eq := Option.some.inj same
    cases x with
    | word i => exact congrArg Prod.fst eq
    | size i => exact congrArg Prod.snd eq
  · apply values_eq
    rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]

private theorem observed_op (raw : runOp policy s m op = .ok out)
    (kept : addressKept plan i out.ok op = true) : observe out.slots i = observe s i := by
  unfold addressKept addressOp at kept
  split at kept
  · rw [observes,observes,Reference.run_size raw]
    simp only [obs,store raw]
  · unfold observe; rw [CallFrame.primitive_frame raw kept]

def Authorized (p : Checked) (plan : CallFrame.Plan) :=
  CallFrame.closed (addressBodies (CallFrame.bodies p)) plan

private def Visit (plan : CallFrame.Plan) (p : CheckedProc) (entry : Slots) (pc : Nat) (s : Slots) :=
  ∀ i, ∃ held, CallFrame.Path (p.code.map addressInstr) plan i (pc,held) ∧
    (held = true → observe s i = observe entry i)

private theorem declared (op : Op) : CallFrame.canRefuse (addressOp op) = CallFrame.canRefuse op := by
  unfold addressOp
  split <;> rfl

private theorem Visit.step (prior : Visit plan p entry pc s)
    (site : p.code[pc]? = some (.step op yes no))
    (legal : ok = true ∨ CallFrame.canRefuse op)
    (kept : ∀ i, addressKept plan i ok op → observe t i = observe s i) :
    Visit plan p entry (if ok then yes else no) t := by
  intro i
  obtain ⟨h,trace,same⟩ := prior i
  refine ⟨CallFrame.carries plan i h (addressOp op) ok,.step trace rfl ?_,fun hit =>
    (kept i (CallFrame.carried hit).2).trans (same (CallFrame.carried hit).1)⟩
  have hit : (p.code.map addressInstr)[pc]? = some (.step (addressOp op) yes no) := by simp [site,addressInstr]
  exact CallFrame.edge hit (by rwa [declared])

private theorem addressCode_eq (code : Array Instr) : addressCode code = code.map addressInstr := by
  unfold addressCode
  split
  · rfl
  rename_i h
  have same (ins : Instr) (mem : ins ∈ code) : addressInstr ins = id ins := by
    have absent := Array.any_eq_false'.mp (Bool.eq_false_iff.mpr h) ins mem
    cases ins <;> try rfl
    simp only [addressInstr,addressOp]
    split <;> first | rfl | contradiction
  simpa using (Array.map_congr_left same).symm

private theorem restored (valid : Authorized prog plan)
    (prepared : prepareCall s args ws = .ok (some (actual,parents)))
    (found : prog.procs.find? (·.decl.name == name) = some q)
    (body : Visit plan q (entrySlots q actual) pc returned)
    (exits : q.code[pc]? = some (.ret ok))
    (test : addressKept plan i ok (.call name types args ws) = true) :
    observe (restoreArgs (moveArgs s args) args (restoreParents parents returned)) i = observe s i := by
  apply ScalarInputs.restore_projection (callee := q) _ prepared
  intro j pair
  have passed := List.all_eq_true.mp test (i,j) pair
  have both : (name,j,ok) ∈ plan.toList ∧ ws.any (·.position == j) = false := by simpa using passed
  obtain ⟨code,available,all⟩ := CallFrame.checks_iff.mp (List.all_eq_true.mp valid _ both.1)
  obtain ⟨src,read,rfl⟩ := Option.map_eq_some'.mp available
  rw [addressCode_eq] at all
  obtain ⟨_,lookup,rfl⟩ := CallFrame.body_of read
  cases Option.some.inj (lookup.symm.trans found)
  obtain ⟨h,trace,same⟩ := body j
  exact ⟨both.2,same (by simpa [CallFrame.intact,exits,addressInstr] using all pc h trace)⟩

private theorem external_call (valid : Authorized prog plan)
    (found : prog.procs.find? (·.decl.name == name) = some q) (leaf : q.decl.nativeLeaf = some provider)
    (test : addressKept plan i ok (.call name types args ws)) : i ∉ args := by
  intro used
  obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp used
  have checked := List.all_eq_true.mp test (i,j) (List.mem_zipIdx_iff_getElem?.mpr h)
  have present : (name,j,ok) ∈ plan.toList := by
    simp only [bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at checked
    simpa using checked.1
  obtain ⟨_,available,_⟩ := CallFrame.checks_iff.mp (List.all_eq_true.mp valid _ present)
  have no := CallFrame.bodies_none found (by simp [leaf])
  simp [addressBodies,no] at available

private theorem visit (valid : Authorized prog plan) (path : Provider.History prog policy grant proc init pc s) :
    Visit plan proc init pc s := by
  induction path with
  | entry => exact fun _ => ⟨true,.root List.mem_cons_self,fun _ => rfl⟩
  | jump _ site prev =>
    intro i
    obtain ⟨h,trace,eq⟩ := prev i
    exact ⟨h,.step trace rfl (by simp [CallFrame.advance,site,addressInstr]),eq⟩
  | op _ site raw prev => exact prev.step site (CallFrame.ordinary raw) (fun _ h => observed_op raw h)
  | scheduled _ site event prev =>
    apply prev.step site (CallFrame.scheduled event)
    intro i held
    unfold observe
    rw [CallFrame.scheduled_frame (plan:=plan) (i:=i) event (by cases event <;> exact held)]
  | denied _ site h prev => exact prev.step (ok := false) site (.inr (CallFrame.denied (Provider.mayDeny h))) (fun _ _ => rfl)
  | windowRefused _ site _ prev => exact prev.step (ok := false) site (.inr rfl) (fun _ _ => rfl)
  | call _ site prep found _ exits prev body => exact prev.step site (.inr rfl) (fun _ => restored valid prep found body exits)
  | native _ site _ found leaf _ prev =>
    apply prev.step site (.inr rfl)
    intro i checked
    unfold observe
    rw [Range.call_other _ _ _ i (external_call valid found leaf checked)]

/-- No provider promise is needed for a local preservation claim.
    A bodyless call can only keep a slot absent from its actuals. -/
theorem call_value (valid : Authorized prog plan)
    (prepared : prepareCall s args ws = .ok (some (actual,parents)))
    (found : prog.procs.find? (·.decl.name == name) = some q)
    (done : (∃ ret, Provider.History prog policy grant q (entrySlots q actual) ret returned ∧
                     q.code[ret]? = some (.ret ok)) ∨ q.decl.nativeLeaf.isSome)
    (test : addressKept plan x.slot ok (.call name types args ws) = true) :
    values (restoreArgs (moveArgs s args) args (restoreParents parents returned)) x = values s x := by
  rcases done with ⟨_,path,exitAt⟩ | native
  · exact observed (restored valid prepared found (visit valid path) exitAt test)
  obtain ⟨_,leaf⟩ := Option.isSome_iff_exists.mp native
  exact values_eq (Range.call_other _ _ _ _ (external_call valid found leaf test))

private theorem unprotected_eq (plan : CallFrame.Plan) (args : List Nat) (ws : List CallWindow) :
    (unprotectedActuals plan name args ws ok).contains i = !addressKept plan i ok (.call name types args ws) := by
  apply Bool.eq_iff_iff.mpr
  simp [unprotectedActuals,List.contains_iff_mem,addressKept,addressOp,CallFrame.keeps,and_comm]

/-- Remove exactly the writes whose address the plan proves unchanged on this exit. -/
theorem Frames.callWrites_eq (inputs : Frames) (types : List Ty) :
    inputs.callWrites name args ws ok = (inputs.retained.writes name args).filter
      (fun i => !addressKept (inputs.payload name) i ok (.call name types args ws)) := by
  unfold callWrites
  dsimp only
  split
  · rename_i no
    simp only [List.isEmpty_iff.mp no,List.filter_nil]
  split
  · rename_i no
    symm
    apply List.filter_eq_self.mpr
    intro i member
    cases kept : addressKept (inputs.payload name) i ok (.call name types args ws)
    · rfl
    obtain ⟨j,pair,_⟩ := InputPlan.mem_writes.mp member
    have ok_ := List.all_eq_true.mp kept (i,j) pair
    simp only [bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at ok_
    have live := Std.HashSet.isEmpty_eq_false_iff_exists_mem.mpr
      ⟨(name,j,ok),Std.HashSet.mem_iff_contains.mpr ok_.1⟩
    rw [no] at live
    contradiction
  · split
    · rename_i i single
      have same : addressKept (inputs.payload name) i ok (.call name [] args ws) =
        addressKept (inputs.payload name) i ok (.call name types args ws) := rfl
      rw [same,single]
      cases held : addressKept (inputs.payload name) i ok (.call name types args ws) <;> simp [held]
    · apply List.filter_congr
      exact fun _ _ => unprotected_eq _ _ _

@[simp] theorem Frames.opaque_callWrites : Frames.opaque.callWrites name args windows ok = args := by
  simp [Frames.callWrites,Frames.opaque,InputPlan.writes]

theorem Frames.exempt (inputs : Frames) (candidate : i ∈ inputs.retained.writes name args)
    (kept : i ∉ inputs.callWrites name args ws ok) : addressKept (inputs.payload name) i ok (.call name types args ws) := by
  rw [Frames.callWrites_eq inputs types] at kept
  simpa [candidate] using kept

def Frames.Valid (prog : Checked) (inputs : Frames) :=
  ReturnBounds.InputEvidence prog inputs.retained ∧ ∀ name, Authorized prog (inputs.payload name)

theorem Frames.payload_eq (lookup : CallFrame.Bodies) (inputs : InputPlan)
    (request : Unit → List CallFrame.Formal) (name : String) :
    (infer lookup inputs request).payload name =
      CallFrame.inferFrom (addressBodies lookup) ((request ()).filter (·.1 == name)) := rfl

theorem Frames.authorized : ∀ name, Authorized prog ((Frames.infer (CallFrame.bodies prog) inputs request).payload name) := by
  intro name
  exact CallFrame.inferredFrom_closed _ _

theorem Frames.valid (input : ReturnBounds.InputEvidence prog inputs) :
    Frames.Valid prog (Frames.infer (CallFrame.bodies prog) inputs request) :=
  ⟨input,Frames.authorized⟩

def Edge.applies (e : Edge) (s t : Slots) :=
  (∀ changed, e.writes = some changed → ∀ x : Variable, x.slot ∉ changed → values t x = values s x) ∧
  ∀ r ∈ e.rules, r.valid (values s) (values t)

theorem Edge.op {op : Op} (raw : runOp policy s m op = .ok out) (shape : len ≤ s.size) :
    (ofOp len inputs op out.ok).applies s out.slots := by
  refine ⟨?_,Rule.instruction_sound raw shape⟩
  intro changed h x kept
  simp only [ofOp,Elision.writes] at h
  split at h
  · cases raw
  · exact store raw
  · cases raw
  · cases raw
  · cases h
  · exact values_eq (ScalarInputs.reference_writes raw h _ kept)

theorem Edge.call (input : Frames.Valid prog inputs)
    (prepared : prepareCall s args ws = .ok (some (values_,parents)))
    (found : prog.procs.find? (·.decl.name == name) = some q)
    (child : History prog policy q (entrySlots q values_) ret returned)
    (exits : q.code[ret]? = some (.ret ok)) :
    (ofOp len inputs (.call name types args ws) ok).applies s
      (restoreArgs (moveArgs s args) args (restoreParents parents returned)) := by
  refine ⟨?_,by simp [ofOp,Rule.instruction]⟩
  intro changed writes x kept
  cases writes
  by_cases written : x.slot ∈ inputs.retained.writes name args
  · apply observed
    apply restored (types := types) (input.2 name) prepared found (visit (input.2 name) (Provider.History.lift (supplied := fun _ _ _ _ => False) child)) exits
    exact inputs.exempt written kept
  · exact values_eq (ReturnBounds.retained_call input.1 prepared found child written)


theorem Edge.denied {op : Op} (why : MayDeny op) : (ofOp len inputs op false).applies s s := by
  refine ⟨fun _ _ _ _ => rfl,?_⟩
  cases why <;> simp [ofOp,Rule.instruction]

theorem Edge.scheduled {op : Op} (event : Provider.Observed dec op s ok t) : (ofOp len inputs op ok).applies s t := by
  refine ⟨?_,?_⟩
  · intro changes h x away
    cases event <;> try rfl
    all_goals simp [ofOp,Elision.writes,ScalarInputs.written,Range.writtenSlots] at h
    all_goals subst changes; exact values_eq (Range.set_other _ _ _ away)
  · cases event <;> simp [ofOp,Rule.instruction]

def Frames.Supplied (p : Checked) (inputs : Frames) (grant : Provider.Supply) :=
  InputPlan.Held p inputs.retained grant ∧ ∀ name, Authorized p (inputs.payload name)

theorem Edge.localCall (input : Frames.Supplied prog inputs grant)
    (prepared : prepareCall s args ws = .ok (some (actual,parents)))
    (found : prog.procs.find? (·.decl.name == name) = some q)
    (child : Provider.History prog policy grant q (entrySlots q actual) ret returned)
    (exits : q.code[ret]? = some (.ret ok)) :
    (ofOp len inputs (.call name types args ws) ok).applies s
      (restoreArgs (moveArgs s args) args (restoreParents parents returned)) := by
  refine ⟨?_,by simp [ofOp,Rule.instruction]⟩
  intro changed writes x kept
  cases writes
  by_cases written : x.slot ∈ inputs.retained.writes name args
  · apply observed
    apply restored (types := types) (input.2 name) prepared found (visit (input.2 name) child) exits
    exact inputs.exempt written kept
  · exact values_eq (input.1.call prepared found child written)

theorem Edge.externalCall (input : Frames.Supplied prog inputs grant)
    (prepared : prepareCall s args ws = .ok (some (actual,parents)))
    (found : prog.procs.find? (·.decl.name == name) = some q)
    (leaf : q.decl.nativeLeaf = some provider) (returned_ : grant q.decl actual ok returned) :
    (ofOp len inputs (.call name types args ws) ok).applies s
      (restoreArgs (moveArgs s args) args (restoreParents parents returned)) := by
  refine ⟨?_,by simp [ofOp,Rule.instruction]⟩
  intro changed writes x kept
  cases writes
  apply values_eq
  by_cases written : x.slot ∈ inputs.retained.writes name args
  · apply Range.call_other
    apply external_call (types := types) (ws := ws) (ok := ok) (input.2 name) found leaf
    exact inputs.exempt written kept
  · exact input.1.native prepared found returned_ written

end Vive.Core.Optimizer.Elision
