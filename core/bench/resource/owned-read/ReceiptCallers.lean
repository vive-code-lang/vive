import Source

namespace Vive.Core.OwnedRead
open Reference Reference.Machine

/-- A provider unpacks its receipt and pending state, calls the checked matcher
    on their generations, and repacks the pending state on the refusal edge.
    The successful continuation can contain arbitrary code. -/
structure RefusalRoute (d : CheckedProc) (notice : Nat) (fields : List Nat) where
  yes : Nat
  no : Nat
  done : Nat
  unpackNotice : d.code[0]? = some (.step (.unpack 2 [notice]) 1 1)
  unpackState : d.code[1]? = some (.step (.unpack 1 fields) 2 2)
  guardCall : d.code[2]? = some (.step (.call "matches" [] [4,notice] []) yes no)
  repack : d.code[no]? = some (.step (.pack 1 fields) done done)
  terminal : d.code[done]? = some (.ret false)
  locals : VacantLocals d 2

def refusalRoute? (d : CheckedProc) (notice : Nat) (fields : List Nat) : Option (RefusalRoute d notice fields) :=
  match e0 : d.code[0]?, e1 : d.code[1]?, e2 : d.code[2]? with
  | some (IR.Instruction.step (Op.unpack 2 [n]) 1 1), some (IR.Instruction.step (Op.unpack 1 fs) 2 2),
    some (IR.Instruction.step (Op.call "matches" [] [4,j] []) yes no) =>
    if args : n = notice ∧ fs = fields ∧ j = notice then
      match e3 : d.code[no]? with
      | some (IR.Instruction.step (Op.pack 1 restored) done other) =>
        if returns : restored = fields ∧ other = done ∧ VacantLocals d 2 then
          match e4 : d.code[done]? with
          | some (IR.Instruction.ret false) => some ⟨yes,no,done,by simpa [args.1] using e0,
              by simpa [args.2.1] using e1,by simpa [args.2.2] using e2,
              by simpa [returns.1,returns.2.1] using e3,e4,returns.2.2⟩
          | _ => none
        else none
      | _ => none
    else none
  | _,_,_ => none

private theorem next_exec (step : advance p policy f stack mem = .ok (.next next rest after)) (fuel : Nat) :
    exec p policy (fuel+1) f stack mem = exec p policy fuel next rest after := by
  simp [exec,step,bind,Except.bind]

private def permit (gen : UInt64) : Value := .record [.word gen]
private def noticeArgs (gen received : UInt64) : Slots := #[some (permit gen),some (.word received)]

private theorem stale_call {p : Checked} (g : ReceiptMatcher p) (d : CheckedProc)
    (route : RefusalRoute d notice fields) (policy : RunPolicy) (mem : Memory) (ready : Slots)
    (gen received : UInt64) (different : gen ≠ received) (stack : List Continuation) (fuel : Nat)
    (prepared : prepareCall ready [4,notice] [] = .ok (some (noticeArgs gen received,[])))
    (restored : restoreArgs (moveArgs ready [4,notice]) [4,notice]
      (restoreParents [] (noticeArgs gen received ++ #[none])) = ready) :
    exec p policy (fuel+5) ⟨d,2,ready⟩ stack mem = exec p policy fuel ⟨d,route.no,ready⟩ stack mem := by
  let k : Continuation := ⟨⟨d,2,moveArgs ready [4,notice]⟩,[4,notice],[],route.yes,route.no⟩
  have lookup : findProc p "matches" = .ok g.proc := by
    unfold findProc
    rw [g.found]
  have enter : advance p policy ⟨d,2,ready⟩ stack mem =
      .ok (.next (frame g.proc (noticeArgs gen received)) (k::stack) mem) := by
    simp [advance,route.guardCall,prepared,lookup,g.internal,k,bind,Except.bind,pure,Except.pure]
  rw [next_exec enter (fuel+4)]
  have miss : (gen == received) = false := beq_eq_false_iff_ne.mpr different
  unfold noticeArgs permit at restored
  simpa only [k,noticeArgs,permit,miss,Bool.false_eq_true,if_false,restored] using
    g.resume policy mem gen received k stack fuel

private def refused (p : Checked) (policy : RunPolicy) (fuel : Nat) (slots : Slots)
    (stack : List Continuation) (mem : Memory) : Result (Stop × Memory) :=
  match stack with
  | [] => .ok (.returned false slots,mem)
  | k :: rest => exec p policy fuel ⟨k.caller.proc,k.no,
      restoreArgs k.caller.slots k.args (restoreParents k.parents slots)⟩ rest mem

private theorem refuse {p : Checked} (g : ReceiptMatcher p) (d : CheckedProc)
    (route : RefusalRoute d notice fields) (policy : RunPolicy) (mem : Memory)
    (input unpacked ready final : Slots) (gen received : UInt64) (different : gen ≠ received)
    (stack : List Continuation) (fuel : Nat)
    (readNotice : runOp policy input mem (.unpack 2 [notice]) = .ok ⟨true,unpacked,mem⟩)
    (readState : runOp policy unpacked mem (.unpack 1 fields) = .ok ⟨true,ready,mem⟩)
    (prepared : prepareCall ready [4,notice] [] = .ok (some (noticeArgs gen received,[])))
    (restored : restoreArgs (moveArgs ready [4,notice]) [4,notice]
      (restoreParents [] (noticeArgs gen received ++ #[none])) = ready)
    (packed : runOp policy ready mem (.pack 1 fields) = .ok ⟨true,final,mem⟩) :
    exec p policy (fuel+9) ⟨d,0,input⟩ stack mem = refused p policy fuel final stack mem := by
  calc
    _ = exec p policy (fuel+8) ⟨d,1,unpacked⟩ stack mem := next_exec (by
      simp [advance,route.unpackNotice,readNotice,bind,Except.bind,pure,Except.pure]) (fuel+8)
    _ = exec p policy (fuel+7) ⟨d,2,ready⟩ stack mem := next_exec (by
      simp [advance,route.unpackState,readState,bind,Except.bind,pure,Except.pure]) (fuel+7)
    _ = exec p policy (fuel+2) ⟨d,route.no,ready⟩ stack mem :=
      stale_call g d route policy mem ready gen received different stack (fuel+2) prepared restored
    _ = exec p policy (fuel+1) ⟨d,route.done,final⟩ stack mem := next_exec (by
      simp [advance,route.repack,packed,bind,Except.bind,pure,Except.pure]) (fuel+1)
    _ = _ := by cases stack <;> simp [exec,advance,route.terminal,refused,bind,Except.bind,pure,Except.pure]

/-- A stale acknowledgement consumes the notice and restores the exact late duty.
    No settled output is made live, and the machine memory is unchanged. -/
theorem late_ack_stale {p : Checked} (g : ReceiptMatcher p) (d : CheckedProc)
    (route : RefusalRoute d 5 [4]) (policy : RunPolicy) (mem : Memory) (view : Value)
    (gen received : UInt64) (different : gen ≠ received) :
    let late := Value.record [permit gen]
    let receipt := Value.record [.word received]
    exec p policy 9 (frame d #[some view,some late,some receipt,none]) [] mem =
      .ok (.returned false #[some view,some late,none,none,none,some (.word received)],mem) := by
  dsimp only
  unfold frame
  rw [entry_vacant_locals route.locals]
  exact refuse g d route policy mem _
    #[some view,some (.record [permit gen]),none,none,none,some (.word received)]
    #[some view,none,none,none,some (permit gen),some (.word received)] _
    gen received different [] 0 rfl rfl rfl rfl rfl

private theorem target_refusal {p : Checked} (g : ReceiptMatcher p) (d : CheckedProc)
    (route : RefusalRoute d 6 [4,5]) (policy : RunPolicy) (mem : Memory) (view : Value)
    (gen received value : UInt64) (cap : Nat) (cells : Array Value) (different : gen ≠ received)
    (stack : List Continuation) (fuel : Nat) :
    let op := Value.record [permit gen,.buffer cap cells]
    let receipt := Value.record [.word received]
    exec p policy (fuel+9) (frame d #[some view,some op,some receipt,some (.word value),none,none]) stack mem =
      refused p policy fuel #[some view,some op,none,some (.word value),none,none,some (.word received),none] stack mem := by
  dsimp only
  unfold frame
  rw [entry_vacant_locals route.locals]
  exact refuse g d route policy mem _
    #[some view,some (.record [permit gen,.buffer cap cells]),none,some (.word value),none,none,some (.word received),none]
    #[some view,none,none,some (.word value),some (permit gen),some (.buffer cap cells),some (.word received),none] _
    gen received different stack fuel rfl rfl rfl rfl rfl

/-- A stale target restores the original pending record and its entire backing. -/
theorem take_target_stale {p : Checked} (g : ReceiptMatcher p) (d : CheckedProc)
    (route : RefusalRoute d 6 [4,5]) (policy : RunPolicy) (mem : Memory) (view : Value)
    (gen received value : UInt64) (cap : Nat) (cells : Array Value) (different : gen ≠ received) :
    let op := Value.record [permit gen,.buffer cap cells]
    let receipt := Value.record [.word received]
    exec p policy 9 (frame d #[some view,some op,some receipt,some (.word value),none,none]) [] mem =
      .ok (.returned false #[some view,some op,none,some (.word value),none,none,some (.word received),none],mem) :=
  target_refusal g d route policy mem view gen received value cap cells different [] 0

structure TargetCall (p : Checked) (outer : CheckedProc) where
  worker : CheckedProc
  found : p.findProc? "take_target" = some worker
  internal : worker.decl.nativeLeaf = none
  refuses : RefusalRoute worker 6 [4,5]
  locals : VacantLocals outer 1
  yes : Nat
  no : Nat
  calls : outer.code[0]? = some (.step (.call "take_target" [.named "Both" []] [0,1,2,3,6,4] []) yes no)
  terminal : outer.code[no]? = some (.ret false)

def targetCall? (p : Checked) (outer : CheckedProc) : Option (TargetCall p outer) := do
  match h : p.findProc? "take_target" with
  | none => none
  | some worker =>
    let route ← refusalRoute? worker 6 [4,5]
    if layout : worker.decl.nativeLeaf.isNone ∧ VacantLocals outer 1 then
      match call : outer.code[0]? with
      | some (IR.Instruction.step (Op.call "take_target" [Ty.named "Both" []] [0,1,2,3,6,4] []) yes no) =>
        match terminal : outer.code[no]? with
        | some (IR.Instruction.ret false) =>
          return ⟨worker, h, Option.isNone_iff_eq_none.mp layout.1, route, layout.2, yes, no, call, terminal⟩
        | _ => none
      | _ => none
    else none

/-- The public target-first entry returns the complete pending read on a stale
    receipt. The two fresh public outputs remain vacant across the nested call. -/
theorem target_first_stale {p : Checked} (g : ReceiptMatcher p) (d : CheckedProc)
    (c : TargetCall p d) (policy : RunPolicy) (mem : Memory) (view : Value)
    (gen received value : UInt64) (cap : Nat) (cells : Array Value) (different : gen ≠ received) :
    let op := Value.record [permit gen,.buffer cap cells]
    let receipt := Value.record [.word received]
    exec p policy 11 (frame d #[some view,some op,some receipt,some (.word value),none,none]) [] mem =
      .ok (.returned false #[some view,some op,none,some (.word value),none,none,none],mem) := by
  let op := Value.record [permit gen,.buffer cap cells]
  let args : Slots := #[some view,some op,some (.record [.word received]),some (.word value),none,none]
  let input := args ++ #[none]
  let indices := [0,1,2,3,6,4]
  let k : Continuation := ⟨⟨d,0,moveArgs input indices⟩,indices,[],c.yes,c.no⟩
  have entry : frame d args = ⟨d,0,input⟩ := by
    unfold frame
    rw [entry_vacant_locals c.locals]
    rfl
  have lookup : findProc p "take_target" = .ok c.worker := by
    unfold findProc
    rw [c.found]
  have prepared : prepareCall input [0,1,2,3,6,4] [] = .ok (some (args,[])) := rfl
  have enter : advance p policy (frame d args) [] mem = .ok (.next (frame c.worker args) [k] mem) := by
    rw [entry]
    simp [advance,c.calls,prepared,lookup,c.internal,k,indices,
      bind,Except.bind,pure,Except.pure]
  have moved : moveArgs input indices = #[none,none,none,none,none,none,none] := by
    apply Array.toList_inj.mp
    simp only [moveArgs,indices,List.foldl_cons,List.foldl_nil,Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds]
    rfl
  have restored : restoreArgs (moveArgs input indices) indices (restoreParents []
      #[some view,some op,none,some (.word value),none,none,some (.word received),none]) =
      #[some view,some op,none,some (.word value),none,none,none] := by
    simp only [moved]
    apply Array.toList_inj.mp
    simp only [restoreArgs,indices,List.zipIdx_cons,List.zipIdx_nil,List.foldl_cons,List.foldl_nil,
      Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds]
    rfl
  have finish : refused p policy 1
      #[some view,some op,none,some (.word value),none,none,some (.word received),none] [k] mem =
      .ok (.returned false #[some view,some op,none,some (.word value),none,none,none],mem) := by
    simp only [refused,k,restored]
    simp [exec,advance,c.terminal,bind,Except.bind,pure,Except.pure]
  exact (next_exec enter 10).trans ((target_refusal g c.worker c.refuses policy mem view gen received value
    cap cells different [k] 1).trans finish)

#print axioms ReceiptMatcher.resume
#print axioms late_ack_stale
#print axioms take_target_stale
#print axioms target_first_stale

end Vive.Core.OwnedRead
