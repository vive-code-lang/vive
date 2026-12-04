-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Protocol.Geometry

/-! SSA operand allocation preserves every joined dispatch, its whole-argument worker arms and all outside-predecessor checks. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

open Allocation (Allocates)
open Parallel

variable {pc : Nat}

abbrev Renaming := ProcInstance → ProcInstance

def label (f : Renaming) : Instr → Instr
  | .step (.call n ts args ws) y z => .step (.call (f ⟨n,ts⟩).name (f ⟨n,ts⟩).types args ws) y z
  | ins => ins

structure Renamed (f : Renaming) (q r : CheckedProc) : Prop where
  code : Allocates (q.code.map (label f)) r.code
  body : q.decl.body = r.decl.body

theorem Renamed.at_ (h : Renamed f q r) (pc : Nat) :
    ∃ view : ReadMap, r.code[pc]? = q.code[pc]?.map (view.instruction ∘ label f) := by
  simpa only [Array.getElem?_map,Option.map_map] using h.code pc

theorem Renamed.gate (map_ : Renamed f q r) (hit : q.code[pc]? = some (.step .joinStart y n)) :
    r.code[pc]? = some (.step .joinStart y n) := by
  obtain ⟨view,eq⟩ := map_.at_ pc
  rw [eq,hit]; rfl

private theorem forbidden (f : Renaming) (view : ReadMap) (ins : Instr) (s : Site) (pc : Nat) :
    s.forbidden ((view.instruction ∘ label f) ins,pc) = s.forbidden (ins,pc) := by
  cases ins <;> try rfl
  rename_i op _ _
  cases op <;> rfl

private def Outside (q : CheckedProc) (s : Site) := ∃ (pc : Nat) (ins : Instr), q.code[pc]? = some ins ∧ s.forbidden (ins,pc)

private theorem outside_iff (q : CheckedProc) (s : Site) : outside q s ↔ Outside q s := by
  unfold outside
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨ins,pc⟩,mem,use_⟩
    exact ⟨pc,ins,by simpa using List.mem_zipIdx_iff_getElem?.mp mem,use_⟩
  rintro ⟨pc,ins,mem,use_⟩
  exact ⟨(ins,pc),List.mem_zipIdx_iff_getElem?.mpr (by simpa using mem),use_⟩

theorem Renamed.outside (map_ : Renamed f q r) (s : Site) : Parallel.outside r s = Parallel.outside q s := by
  have agree : Parallel.outside r s ↔ Parallel.outside q s := by
    rw [outside_iff,outside_iff]
    constructor
    · rintro ⟨pc,ins,yes,taken⟩
      obtain ⟨view,eq⟩ := map_.at_ pc
      rw [eq] at yes
      obtain ⟨op,hit,rfl⟩ := Option.map_eq_some'.mp yes
      exact ⟨pc,op,hit,(forbidden f view op s pc) ▸ taken⟩
    rintro ⟨pc,ins,yes,taken⟩
    obtain ⟨view,eq⟩ := map_.at_ pc
    exact ⟨pc,(view.instruction ∘ label f) ins,by rw [eq,yes]; rfl,by rw [forbidden]; exact taken⟩
  cases a : Parallel.outside r s <;> cases b : Parallel.outside q s <;> simp_all

private abbrev Whole := String × List Ty × List Nat × Nat × Nat

private def marked (f : Renaming) (w : Whole) : Whole :=
  let k := f ⟨w.1,w.2.1⟩
  (k.name,k.types,w.2.2)

private theorem Renamed.arm (map_ : Renamed f q r) (pc : Nat) : callAt r pc = (callAt q pc).map (marked f) := by
  obtain ⟨view,eq⟩ := map_.at_ pc
  unfold callAt
  rw [eq]
  cases q.code[pc]? with
  | none => rfl
  | some ins =>
    cases ins <;> try rfl
    rename_i op y z
    cases op <;> try rfl
    case call n ts args ws =>
      let k := f ⟨n,ts⟩
      have eq' := @Allocation.map_call k.name k.types args ws view
      rw [show Option.map (view.instruction ∘ label f) (some (.step (.call n ts args ws) y z)) =
        some (.step (view.operation (.call k.name k.types args ws)) y z) from rfl,eq']
      cases ws <;> rfl
    case destination op | object op | host op | protocol op | bank op => cases op <;> rfl
    all_goals simp [label,Except.map,ReadMap.instruction,ReadMap.operation,Operation.mapOperands,Operation.traverse,Id.run,List.mapM_id]

def WholeCall (q : CheckedProc) (k : ProcInstance) :=
  ∃ i args y n, callAt q i = .ok (k.name,k.types,args,y,n)

def Distinct (f : Renaming) (q : CheckedProc) :=
  ∀ {i j}, WholeCall q i → WholeCall q j → f i = f j → i = j

private theorem Renamed.source (h : Renamed f q r) {pc : Nat}
    (call : r.code[pc]? = some (.step (.call n ts args []) y z)) :
    ∃ i : ProcInstance, callAt q pc = .ok (i.name,i.types,args,y,z) ∧ f i = ⟨n,ts⟩ := by
  have found : callAt r pc = .ok (n,ts,args,y,z) := by rw [callAt,call]; rfl
  rw [h.arm] at found
  cases hit : callAt q pc <;> rw [hit] at found
  · contradiction
  rename_i row
  obtain ⟨a,b,ids,c,d⟩ := row
  have same : ((f ⟨a,b⟩).name,(f ⟨a,b⟩).types,ids,c,d) = (n,ts,args,y,z) := Except.ok.inj found
  obtain ⟨name,types,args,first,last⟩ := (by simpa only [Prod.mk.injEq] using same :
    _ = n ∧ _ = ts ∧ ids = args ∧ c = y ∧ d = z)
  refine ⟨⟨a,b⟩,by rw [args,first,last],?_⟩
  rw [←name,←types]

theorem Renamed.gates (map_ : Renamed f q r) (ok : Distinct f q) (valid : Gates r) : Gates q := by
  intro pc y n hit
  have dispatch := map_.gate hit
  obtain ⟨s,known⟩ := valid dispatch
  obtain ⟨_,at_,⟨lt,l⟩,⟨rt,a,b⟩⟩ := Reference.ParallelReturn.site_calls r pc s known
  rw [at_] at dispatch
  have dest : s.leftPC = y := (IR.Instruction.step.inj (Option.some.inj dispatch)).2.1
  have no : s.unstarted = n := (IR.Instruction.step.inj (Option.some.inj dispatch)).2.2
  rw [←dest,←no] at hit
  obtain ⟨i,li,_⟩ := map_.source l
  obtain ⟨j,rj,symj⟩ := map_.source a
  obtain ⟨k,rk,symk⟩ := map_.source b
  have same := ok (i:=j) (j:=k) ⟨_,_,_,_,rj⟩ ⟨_,_,_,_,rk⟩ (symj.trans symk.symm)
  subst k
  have one : callAt r s.leftPC = .ok (s.left.name,lt,s.left.slots,s.rightYes,s.rightNo) := by rw [callAt,l]; rfl
  have two : callAt r s.rightYes = .ok (s.right.name,rt,s.right.slots,s.both,s.leftOnly) := by rw [callAt,a]; rfl
  have three : callAt r s.rightNo = .ok (s.right.name,rt,s.right.slots,s.rightOnly,s.neither) := by rw [callAt,b]; rfl
  have success : (Parallel.site q pc).isOk = (Parallel.site r pc).isOk := by
    simp only [Parallel.site,hit,at_,li,rj,rk,one,two,three,bind,Except.bind,beq_self_eq_true,Bool.and_self,if_true,
      s.separate,dif_pos,pure,Except.pure,←map_.body,map_.outside]
    repeat' first | rfl | contradiction | split
  rw [known] at success
  cases h : Parallel.site q pc
  · rw [h] at success; contradiction
  exact ⟨_,rfl⟩

end ViveProofs.Typing.Producer.Protocol
