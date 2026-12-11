-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.ReachProof
import Vive.Core.Instantiation.Callees

/-! Feasible control flow in a checked procedure and the calls collected
    for instance selection, native linkage and permission propagation. -/
namespace Vive.Core.ProcFlow

/-- A path in the allocated code, following ordinary success edges,
    jumps and the refusal edges permitted by each operation. -/
inductive Visited (code : Array Instr) : Nat → Prop where
  | entry : Visited code 0
  | edge (prior : Visited code pc) (found : code[pc]? = some ins)
      (next : dst ∈ Instr.successors ins) : Visited code dst

private abbrev path (code : Array Instr) :=
  ControlFlow.Path (fun n => Instr.successors code[n]!)

private theorem Visited.path (h : Visited code pc) : path code pc := by
  induction h with
  | entry => exact .entry
  | @edge pc _ _ _ found next ih =>
    apply ih.follow
    obtain ⟨bound,hit⟩ := Array.getElem?_eq_some_iff.mp found
    simpa [getElem!_pos code pc bound,hit] using next

private theorem visited (bound : ∀ pc, Visited code pc → pc < code.size) (p : path code pc) :
    Visited code pc := by
  induction p with
  | root h => cases List.mem_singleton.mp h; exact .entry
  | @step pc _ _ prior edge member ih =>
    cases Except.ok.inj edge
    exact .edge ih (by simp [bound _ ih,getElem!_pos code pc (bound _ ih)]) member

theorem ofCode_iff : (ofCode code).isOk ↔ ∀ pc, Visited code pc → pc < code.size := by
  have success : (ofCode code).isOk = (ControlFlow.reachable code.size (fun pc => Instr.successors code[pc]!)).isOk := by
    unfold ofCode
    cases ControlFlow.reachable code.size (fun pc => Instr.successors code[pc]!) <;> rfl
  rw [success,ControlFlow.reachable_iff]
  exact ⟨fun ok n h => ok n h.path,fun ok n h => ok n (visited ok h)⟩

theorem mask_exact (h : ofCode code = .ok flow) :
    flow.live.size = code.size ∧ ∀ pc : Nat, flow.live[pc]? = some true ↔ Visited code pc := by
  have bound := ofCode_iff.mp (show (ofCode code).isOk by rw [h]; rfl)
  unfold ofCode at h
  cases ran : ControlFlow.reachable code.size (fun pc => Instr.successors code[pc]!) <;>
    simp only [ran,Except.mapError,bind,Except.bind,pure,Except.pure,reduceCtorEq] at h
  cases h
  obtain ⟨size,bits⟩ := ControlFlow.reachable_exact ran
  exact ⟨size,fun i => (bits i).trans ⟨visited bound,Visited.path⟩⟩

/-- The procedure has only reachable instruction positions. -/
def Entire (code : Array Instr) := ∀ pc, Visited code pc ↔ pc < code.size

theorem entire_iff (h : ofCode code = .ok flow) : flow.allReachable ↔ Entire code := by
  have checked : flow.allReachable = flow.live.all id := by
    obtain ⟨_,_,made⟩ := Result.bind_ok h
    cases made; rfl
  obtain ⟨width,bits⟩ := mask_exact h
  rw [checked,Array.all_eq_true]
  constructor
  · intro all pc
    refine ⟨?_, fun valid => (bits pc).mp ?_⟩
    · intro seen
      simpa [width] using (Array.getElem?_eq_some_iff.mp ((bits pc).mpr seen)).1
    · exact Array.getElem?_eq_some_iff.mpr ⟨_,all pc (width ▸ valid)⟩
  · intro all pc valid
    exact (Array.getElem?_eq_some_iff.mp ((bits pc).mpr ((all pc).mpr (width ▸ valid)))).2

private theorem foldLive_eq (code : Array Instr) (live : Array Bool) (init : α) (step : α → Instr → Nat → α) :
    foldLive code live init step =
      (List.range live.size).foldl (fun acc n => if live[n]! then step acc code[n]! n else acc) init := by
  let update := fun (n : Nat) (acc : α) => if live[n]! then step acc code[n]! n else acc
  simp [foldLive,Std.Range.forIn'_eq_forIn'_range',Id.run]
  apply Eq.trans (b := forIn' (m := Id) (List.range live.size) init (fun n _ xs => ForInStep.yield (update n xs)))
  · apply List.forIn'_congr List.range_eq_range'.symm rfl
    intro n valid xs
    dsimp only [update]
    have bound := List.mem_range.mp valid
    rw [getElem!_pos live n bound]
    cases h : live[n] <;> simp [h]
  · rw [List.forIn'_yield_eq_foldl,List.foldl_attach (f := fun xs n => update n xs)]

theorem selectLive_eq (code : Array Instr) (live : Array Bool) (select : Instr → Nat → Option α) :
    selectLive code live select = (List.range live.size).filterMap (fun n => if live[n]! then select code[n]! n else none) := by
  unfold selectLive
  rw [foldLive_eq]
  let f := fun n : Nat => if live[n]! then select code[n]! n else none
  change _ = (List.range live.size).filterMap f
  apply Eq.trans (b := (((List.range live.size).filterMap f).foldl (fun rows row => row :: rows) []).reverse)
  · rw [List.foldl_filterMap]
    congr 2
    funext rows n
    cases h : live[n]! <;> cases value : select code[n]! n <;> simp [f,h,value]
  · simp

theorem foldLive_rows (code : Array Instr) (live : Array Bool) (init : α) (step : α → Instr → Nat → α) :
    foldLive code live init step =
      (selectLive code live fun ins pc => some (ins,pc)).foldl (fun xs pair => step xs pair.1 pair.2) init := by
  rw [foldLive_eq,selectLive_eq,List.foldl_filterMap]
  congr 1
  funext rows n
  cases live[n]! <;> rfl

/-- The selection sees exactly the marked instructions of the actual
    frame, including their program counters. -/
theorem selectLive_iff (h : ofCode code = .ok flow) (select : Instr → Nat → Option α) :
    x ∈ selectLive code flow.live select ↔
      ∃ pc ins, Visited code pc ∧ code[pc]? = some ins ∧ select ins pc = some x := by
  obtain ⟨size,exact_⟩ := mask_exact h
  rw [selectLive_eq,List.mem_filterMap]
  constructor
  · rintro ⟨n,mem,pick⟩
    have hi := List.mem_range.mp mem
    have valid : n < code.size := by simpa [size] using hi
    rw [getElem!_pos flow.live n hi,getElem!_pos code n valid] at pick
    split at pick
    · rename_i live
      exact ⟨n,_,(exact_ n).mp (by simp [hi,live]),getElem?_pos code n valid,pick⟩
    · cases pick
  · rintro ⟨n,ins,reached,found,pick⟩
    obtain ⟨hi,live⟩ := Array.getElem?_eq_some_iff.mp ((exact_ n).mpr reached)
    obtain ⟨bound,hit⟩ := Array.getElem?_eq_some_iff.mp found
    exact ⟨n,List.mem_range.mpr hi,by simpa [getElem!_pos code n bound,getElem!_pos flow.live n hi,hit,live] using pick⟩

private def direct (ins : Instr) (_ : Nat) : Option (String × List Ty) :=
  match ins with
  | .step (.call name ts ..) .. => some (name,ts)
  | _ => none

/-- A direct call on some feasible path from the entry PC. -/
def Direct (code : Array Instr) (name : String) (ts : List Ty) :=
  ∃ pc args windows yes no, Visited code pc ∧
    code[pc]? = some (.step (.call name ts args windows) yes no)

theorem calls_iff (h : ofCode code = .ok flow) : (n,ts) ∈ flow.calls ↔ Direct code n ts := by
  have selected : flow.calls = selectLive code flow.live direct := by
    obtain ⟨_,_,done⟩ := Result.bind_ok h
    cases done
    rfl
  rw [selected,selectLive_iff h]
  constructor
  · rintro ⟨pc,ins,seen,fetch,pick⟩
    unfold direct at pick
    split at pick
    · cases pick; exact ⟨pc,_,_,_,_,seen,fetch⟩
    · cases pick
  · rintro ⟨pc,args,ws,y,n,seen,fetch⟩
    exact ⟨pc,_,seen,fetch,rfl⟩

theorem firstLive_eq (code : Array Instr) (live : Array Bool) (select : Instr → Nat → Option α) :
    firstLive code live select = (selectLive code live select).head? := by
  rw [selectLive_eq,List.head?_filterMap]
  let pick := fun n : Nat => if live[n]! then select code[n]! n else none
  let step := fun (n : Nat) (old : Option α) => match pick n with
    | some v => ForInStep.done (some v)
    | none => ForInStep.yield old
  simp [firstLive,Std.Range.forIn'_eq_forIn'_range',Id.run]
  apply Eq.trans (b := forIn' (m := Id) (List.range live.size) none fun n _ => step n)
  · apply List.forIn'_congr List.range_eq_range'.symm rfl
    intro n valid old
    have bound := List.mem_range.mp valid
    dsimp [step,pick]
    rw [getElem!_pos live n bound]
    cases h : live[n] <;> cases value : select code[n]! n <;> simp [h,value]
  have walk (ns : List Nat) :
      forIn' (m := Id) ns none (fun n _ => step n) = ns.findSome? pick := by
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      rw [List.forIn'_cons,List.findSome?_cons]
      cases e : pick n <;> simp [step,e]
      simpa [step] using ih
  exact walk _

end Vive.Core.ProcFlow

namespace Vive.Core.CheckedProc

theorem foldReachable_eq (q : CheckedProc) (init : α) (step : α → Instr → Nat → α) :
    q.foldReachable init step = (do return (← q.reachable).foldl (fun acc row => step acc row.1 row.2) init) := by
  simp only [foldReachable,reachable,filterMapReachable,bind_assoc,pure_bind,ProcFlow.foldLive_rows]

theorem firstReachable?_eq (q : CheckedProc) (select : Instr → Nat → Option α) :
    q.firstReachable? select = (do return (← q.filterMapReachable select).head?) := by
  simp only [firstReachable?,filterMapReachable,bind_assoc,pure_bind,ProcFlow.firstLive_eq]

theorem anyReachable_eq (q : CheckedProc) (test : Instr → Bool) :
    q.anyReachable test = (do return (← q.reachable).any (fun x => test x.1)) := by
  unfold anyReachable reachable
  rw [firstReachable?_eq]
  unfold filterMapReachable
  cases q.bodyFlow
  · rfl
  rename_i f
  simp only [bind,Except.bind,pure,Except.pure,Except.ok.injEq,ProcFlow.selectLive_eq,List.head?_filterMap]
  generalize List.range f.live.size = ids
  induction ids with
  | nil => rfl
  | cons i rest ih => cases active : f.live[i]! <;> cases hit : test q.code[i]! <;> simp [active,hit,ih]

variable {q : CheckedProc}

def LocalBody (q : CheckedProc) := q.decl.nativeLeaf = none ∧ q.decl.isMethod = false

/-- The only outbound edge of a native leaf or a method declaration is
    its declared callback. Local procedures select from feasible PCs. -/
def Invokes (q : CheckedProc) (name : String) (ts : List Ty) : Prop :=
  (q.LocalBody ∧ ProcFlow.Direct q.code name ts) ∨ (¬q.LocalBody ∧ q.decl.callback = some (name,ts))

theorem bodyFlow_local (h : q.LocalBody) : q.bodyFlow = ProcFlow.ofCode q.code := by
  rw [bodyFlow,Proc.bodyFlow,h.1,h.2]
  exact q.graph.flow_eq

theorem bodyFlow_callback (h : ¬q.LocalBody) :
    q.bodyFlow = .ok ⟨#[],q.decl.callback.toList,q.code.isEmpty⟩ := by
  unfold bodyFlow Proc.bodyFlow
  rw [if_pos]
  cases native : q.decl.nativeLeaf <;> cases method : q.decl.isMethod <;> simp_all [LocalBody]

theorem reachableMask_exact (m : q.reachableMask = .ok bits) :
    bits.size = q.code.size ∧ ∀ pc : Nat, bits[pc]? = some true ↔ ProcFlow.Visited q.code pc := by
  rw [reachableMask, q.graph.flow_eq] at m
  obtain ⟨_,hit,done⟩ := Result.bind_ok m
  cases done
  exact ProcFlow.mask_exact hit

theorem allReachable_iff (q : CheckedProc) :
    q.allReachable = .ok true ↔
      (q.LocalBody ∧ ProcFlow.Entire q.code) ∨ (¬q.LocalBody ∧ q.code.isEmpty) := by
  by_cases local_ : q.LocalBody
  · rw [allReachable,bodyFlow_local local_]
    simp only [local_,true_and,not_true,false_and,or_false]
    cases h : ProcFlow.ofCode q.code with
    | ok flow => simpa [Except.map] using ProcFlow.entire_iff h
    | error msg =>
      have bad : ¬ProcFlow.Entire q.code := by
        intro entire
        have ok := ProcFlow.ofCode_iff.mpr (fun pc => (entire pc).mp)
        rw [h] at ok; contradiction
      simp [Except.map,bad]
  · simp [allReachable,bodyFlow_callback local_,local_,Except.map]

theorem callSites_iff {q : CheckedProc} (ran : q.callSites = .ok calls) :
    (name,ts) ∈ calls ↔ q.Invokes name ts := by
  by_cases local_ : q.LocalBody
  · rw [callSites,bodyFlow_local local_] at ran
    obtain ⟨_,found,done⟩ := Result.bind_ok ran
    cases done
    simpa [Invokes,local_] using ProcFlow.calls_iff (n := name) (ts := ts) found
  · rw [callSites,bodyFlow_callback local_] at ran
    cases ran
    simp [Invokes,local_]

theorem callSites_ok_iff (q : CheckedProc) :
    q.callSites.isOk ↔ (q.LocalBody → ∀ pc, ProcFlow.Visited q.code pc → pc < q.code.size) := by
  by_cases local_ : q.LocalBody
  · rw [callSites,bodyFlow_local local_]
    cases h : ProcFlow.ofCode q.code <;> simpa [h,Except.isOk,local_] using ProcFlow.ofCode_iff (code := q.code)
  · rw [callSites,bodyFlow_callback local_]
    exact ⟨fun _ h => (local_ h).elim,fun _ => rfl⟩

/-- Every emitted reachable instruction is at its original PC. -/
theorem reachable_iff {q : CheckedProc} (ran : q.reachable = .ok rows) :
    (ins,pc) ∈ rows ↔ q.LocalBody ∧ ProcFlow.Visited q.code pc ∧ q.code[pc]? = some ins := by
  unfold reachable filterMapReachable at ran
  by_cases local_ : q.LocalBody
  · rw [bodyFlow_local local_] at ran
    obtain ⟨_,found,done⟩ := Result.bind_ok ran
    cases done
    rw [ProcFlow.selectLive_iff found]
    constructor
    · rintro ⟨_,_,seen,site,eq⟩
      cases Option.some.inj eq
      exact ⟨local_,seen,site⟩
    · rintro ⟨_,seen,site⟩
      exact ⟨pc,ins,seen,site,rfl⟩
  · rw [bodyFlow_callback local_] at ran
    cases ran
    simp [ProcFlow.selectLive_eq,local_]

/-- The native selector substitutes the caller's type arguments at
    every direct site and declared callback that enters its worklist. -/
theorem calleesAt_iff {q : CheckedProc} (ran : q.calleesAt args = .ok selected) :
    i ∈ selected ↔ ∃ n ts, q.Invokes n ts ∧ i = ProcInstance.ofCall n ts (q.decl.params.zip args) := by
  obtain ⟨_,found,done⟩ := Result.bind_ok ran
  cases done
  rw [ProcInstance.atSites,List.mem_map]
  constructor
  · rintro ⟨⟨n,ts⟩,hit,resolved⟩; exact ⟨n,ts,(callSites_iff found).mp hit,resolved.symm⟩
  · rintro ⟨n,ts,hit,same⟩; exact ⟨(n,ts),(callSites_iff found).mpr hit,same.symm⟩

end Vive.Core.CheckedProc
