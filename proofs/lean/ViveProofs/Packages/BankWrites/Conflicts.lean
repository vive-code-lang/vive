-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.BankWrites.Routes
import ViveProofs.Packages.BankWrites.Uses
import Vive.Core.Instantiation.ReachProof

/-! A potential bank conflict is a reachable write, an inherited
    conflict, or a target that cannot discharge the obligation.
    Forwarding follows exact positions at feasible call instructions. -/
namespace ViveProofs.Packages.BankWrites
open Vive.Core BankEffects

def Live (q : CheckedProc) (pc : Nat) (ins : Instr) :=
  q.LocalBody ∧ ProcFlow.Visited q.code pc ∧ q.code[pc]? = some ins

def Intact (q : CheckedProc) (i : Nat) :=
  q.decl.isMethod = false ∧ i < q.decl.args.length ∧ q.callSites.isOk ∧ i ∉ inherited q ∧
    ∀ pc ins, Live q pc ins → i ∉ writes q.decl.args.length ins

def Resolved (p : Checked) (procs : Procedures) (key : Formal) (impl : ProcInstance) (q : CheckedProc) :=
  p.methods.select key.1 = .ok impl ∧ procs[impl.name]? = some q ∧ Intact q key.2

def Target (p : Checked) (procs : Procedures) (key : Formal) (impl : ProcInstance) (q : CheckedProc) :=
  conditional p.methods (index procs) key = false ∧ Resolved p procs key impl q

def Carries (ins : Instr) (i : Nat) (vs : List (String × Ty)) (child : Formal) :=
  ∃ name ts args ws yes no, ins = .step (.call name ts args ws) yes no ∧
    args[child.2]? = some i ∧ child.1 = ProcInstance.ofCall name ts vs

def Passes (q : CheckedProc) (i : Nat) (impl : ProcInstance) (child : Formal) :=
  ∃ pc ins, Live q pc ins ∧ Carries ins i (q.decl.params.zip impl.types) child

inductive MayWrite (p : Checked) (procs : Procedures) : Formal → Prop where
  | direct (block : ∀ impl q, ¬Target p procs key impl q) : MayWrite p procs key
  | call (read : Target p procs key impl q) (via : Passes q key.2 impl child)
      (requires : MayWrite p procs child) : MayWrite p procs key

private theorem usable (q : CheckedProc) : q.callSites.isOk ↔ ∃ xs, q.reachable = .ok xs := by
  unfold CheckedProc.reachable CheckedProc.filterMapReachable CheckedProc.callSites
  cases q.bodyFlow <;> simp [Except.map,Except.isOk,Except.toBool,bind,Except.bind,pure,Except.pure]

private theorem intact_iff {q : CheckedProc} (seen : q.reachable = .ok sites) :
    Clean q i sites ↔ Intact q i := by
  have flag : q.callSites.isOk := (usable q).mpr ⟨_,seen⟩
  simp only [Clean,Intact,flag,true_and]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  constructor
  · exact fun all pc ins h => all (ins,pc) ((CheckedProc.reachable_iff seen).mpr h)
  · rintro all ⟨ins,pc⟩ m
    exact all pc ins ((CheckedProc.reachable_iff seen).mp m)

private theorem carried (ins : Instr) (i : Nat) (vs) (child : Formal) :
    child ∈ (peers i ins).map (instantiate vs) ↔ Carries ins i vs child := by
  constructor
  · intro m
    obtain ⟨x,edge,rfl⟩ := List.mem_map.mp m
    unfold peers at edge
    split at edge
    · rename_i name ts args ws yes no
      obtain ⟨⟨j,k⟩,index,hit⟩ := List.mem_filterMap.mp edge
      dsimp only at hit
      split at hit
      · rename_i eq
        cases eq
        cases Option.some.inj hit
        exact ⟨_,_,_,_,_,_,rfl,List.mk_mem_zipIdx_iff_getElem?.mp index,rfl⟩
      · contradiction
    · cases edge
  · obtain ⟨req,j⟩ := child
    rintro ⟨name,ts,args,ws,yes,no,rfl,slot,eq⟩
    change req = ProcInstance.ofCall name ts vs at eq
    subst req
    refine List.mem_map.mpr ⟨(⟨name,ts⟩,j),?_,rfl⟩
    exact List.mem_filterMap.mpr ⟨(i,j),List.mk_mem_zipIdx_iff_getElem?.mpr slot,by simp⟩

private theorem passed {q : CheckedProc} (seen : q.reachable = .ok sites) :
    child ∈ (argumentsAt sites i).map (instantiate (q.decl.params.zip impl.types)) ↔ Passes q i impl child := by
  simp only [argumentsAt,List.map_reverse,List.mem_reverse,List.map_flatMap,List.mem_flatMap,carried]
  constructor
  · rintro ⟨⟨ins,pc⟩,m,h⟩
    exact ⟨pc,ins,(CheckedProc.reachable_iff seen).mp m,h⟩
  · rintro ⟨pc,ins,hit,call⟩
    exact ⟨(ins,pc),(CheckedProc.reachable_iff seen).mpr hit,call⟩

theorem resolved (hit : Route p.methods procs key xs) :
    ∃ impl q, Resolved p procs key impl q ∧ ∀ x, x ∈ xs ↔ Passes q key.2 impl x := by
  obtain ⟨impl,q,rs,vs,choice,get,run,record,rfl⟩ := hit
  obtain ⟨sites,found,safe,rfl⟩ := (uses_iff _ _ _).mp ⟨rs,run,record⟩
  exact ⟨impl,q,⟨choice,get,(intact_iff found).mp safe⟩,fun _ => passed found⟩

theorem resolve (target : Resolved p procs key impl q) :
    ∃ xs, Route p.methods procs key xs ∧ ∀ x, x ∈ xs ↔ Passes q key.2 impl x := by
  obtain ⟨choice,get,safe⟩ := target
  obtain ⟨sites,ran⟩ := (usable q).mp safe.2.2.1
  obtain ⟨rs,run,read⟩ := (uses_iff _ _ _).mpr ⟨_,ran,(intact_iff ran).mpr safe,rfl⟩
  exact ⟨_,⟨_,_,_,_,choice,get,run,read,rfl⟩,fun _ => passed ran⟩

theorem selected (hit : outgoing p procs key = some xs) :
    ∃ impl q, Target p procs key impl q ∧ ∀ x, x ∈ xs ↔ Passes q key.2 impl x := by
  obtain ⟨active,r⟩ := next_iff.mp hit
  obtain ⟨_,_,c,paths⟩ := resolved r
  exact ⟨_,_,⟨active,c⟩,paths⟩

theorem available (target : Target p procs key impl q) :
    ∃ xs, outgoing p procs key = some xs ∧ ∀ x, x ∈ xs ↔ Passes q key.2 impl x := by
  obtain ⟨xs,r,paths⟩ := resolve target.2
  exact ⟨xs,next_iff.mpr ⟨target.1,r⟩,paths⟩

theorem conflict_iff : Conflict (outgoing p procs) k ↔ MayWrite p procs k := by
  constructor
  · intro h
    induction h with
    | direct stop =>
      apply MayWrite.direct
      intro _ _ valid
      obtain ⟨_,hit,_⟩ := available valid
      rw [stop] at hit
      contradiction
    | @forwarded i j via _ ih =>
      cases read : outgoing p procs i <;> simp only [Forward,read,Option.getD_none,Option.getD_some,List.not_mem_nil] at via
      obtain ⟨_,_,target,step⟩ := selected read
      exact .call target ((step _).mp via) ih
  · intro h
    induction h with
    | @direct i neg =>
      apply Conflict.direct
      cases e : outgoing p procs i
      · rfl
      obtain ⟨_,_,ok,_⟩ := selected e
      exact (neg _ _ ok).elim
    | call found step _ ih =>
      obtain ⟨xs,read,paths⟩ := available found
      exact .forwarded (by rw [Forward,read]; exact (paths _).mpr step) ih

def Required (p : Checked) (procs : Procedures) (banked : String → Bool) (n : String) (i : Nat) :=
  ∃ q ∈ p.procs, q.decl.name = n ∧ banked n ∧
    (∃ s, q.decl.args[i]? = some s ∧ s.ty.isView) ∧ MayWrite p procs (parameter q,i)

/-- Each published position is a banked view formal from which
    a conflict can be reached by forwarding. Every such position is
    present, including through a chain of selected implementations. -/
theorem required_iff (ok : byteBankWrites p procs banked = .ok table) :
    i ∈ table.getD n [] ↔ Required p procs banked n i := by
  rw [position_iff ok]
  constructor
  · rintro ⟨⟨name,j⟩,⟨q,m,active,rfl,lease⟩,rfl,rfl,conflict⟩
    exact ⟨q,m,rfl,active,lease,conflict_iff.mp conflict⟩
  · rintro ⟨q,m,rfl,flag,s,need⟩
    exact ⟨(parameter q,i),⟨q,m,flag,rfl,s⟩,rfl,rfl,conflict_iff.mpr need⟩

end ViveProofs.Packages.BankWrites
