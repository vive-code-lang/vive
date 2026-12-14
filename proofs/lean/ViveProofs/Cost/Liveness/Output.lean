-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Liveness.Routes
import ViveProofs.ControlFlow

/-! Carry the lifetime routing proof through register allocation. A
    read can have a new home at each generated site. Group ends clear
    slots in their declared homes, so their operands survive verbatim. -/
namespace ViveProofs.Cost.Liveness

open Vive.Core Check.LoanLiveness
open Vive.Core.Admission (Origin Body)

def incoming (o : Origin) (b : Body) := input o.batch.callees o.batch.withoutErr b.decl b.code
def layout (o : Origin) (b : Body) := plan o.batch.callees o.batch.withoutErr b.decl b.code

namespace Release

def active (a : Input) := !(a.decl.nativeLeaf.isSome || a.decl.isMethod) && needsPlan a.can a.decl a.code

def loaded (code : Array Instr) (pc : Nat) (ins : Instr) := ∃ r : ReadMap, fetch code pc (r.instruction ins)

structure Rewritten (a : Input) (p : Plan) (code : Array Instr) : Prop where
  graph : ControlFlow.Graph a.code
  guard : Guarded a p
  sites : ∀ pc < a.code.size, Redirected p (loaded code) a.code.size pc a.code[pc]!

structure Output (a : Input) (p : Plan) (code : Array Instr) : Prop where
  preserved : ¬active a → ∀ pc ins, fetch a.code pc ins → loaded code pc ins
  inserted : active a → Rewritten a p code

private theorem placement (o : Origin) (b : Body) :
    (o.candidate b).code = if active (incoming o b) then ((layout o b).apply b.decl b.code).2 else b.code := by
  by_cases skip : b.decl.nativeLeaf.isSome || b.decl.isMethod
  · simp only [Origin.candidate,Body.elaborate,active,incoming,input,skip,Bool.not_true,Bool.false_and,
      Bool.false_eq_true,↓reduceIte]
  have : (b.decl.nativeLeaf.isSome || b.decl.isMethod) = false := Bool.eq_false_iff.mpr skip
  simp only [Origin.candidate,Body.elaborate,elaborate,active,incoming,input,this,Bool.not_false,Bool.true_and,
    Bool.false_eq_true,↓reduceIte]
  cases needsPlan (canRefuse o.batch.withoutErr) b.decl b.code <;> rfl

theorem installed {o : Origin} {b : Body} (raw : ControlFlow.Worker b.decl b.code)
    (f : o.Frame q (o.candidate b)) : Output (incoming o b) (layout o b) q.code := by
  have read (i ins) (hit : fetch (o.candidate b).code i ins) : loaded q.code i ins := by
    obtain ⟨r,lookup⟩ := f.reads i
    exact ⟨r,by unfold fetch at hit ⊢; rw [lookup,hit]; rfl⟩
  constructor
  · intro no
    rw [placement,if_neg no] at read
    exact read
  intro yes
  rw [placement,if_pos yes] at read
  have g : ControlFlow.Graph b.code := by
    rcases raw with ⟨header,_⟩ | normal
    · simp [active,incoming,input,header] at yes
    exact normal.toGraph
  exact ⟨g,guarded g,fun pc hi => (routed _ b.decl g hi).keep (read pc) (fun i _ => read i)⟩

inductive Allocated : List Op → List Op → Prop where
  | empty : Allocated [] []
  | step (r : ReadMap) (tail : Allocated xs ys) : Allocated (op::xs) (r.operation op::ys)

theorem Allocated.length (same : Allocated xs ys) : ys.length = xs.length := by
  induction same <;> simp_all

theorem Allocated.original (same : Allocated xs ys) (hit : ins ∈ ys) :
    ∃ op ∈ xs, ∃ r : ReadMap, r.operation op = ins := by
  induction same with
  | empty => contradiction
  | step r _ ih =>
    rcases List.mem_cons.mp hit with rfl|more
    · exact ⟨_,List.mem_cons_self,r,rfl⟩
    obtain ⟨op,from_,r,eq⟩ := ih more
    exact ⟨op,List.mem_cons_of_mem _ from_,r,eq⟩

theorem Route.extract (path : Route (loaded code) base dst head xs) :
    ∃ ys, Route (fetch code) base dst head ys ∧ Allocated xs ys := by
  induction path with
  | stop => exact ⟨[],.stop,.empty⟩
  | next fresh down load _ ih =>
    obtain ⟨r,ins⟩ := load
    obtain ⟨ys,tail,eq⟩ := ih
    exact ⟨_,.next fresh down ins tail,.step r eq⟩

theorem unchanged (r : ReadMap) (xs : List Nat) : r.operation (.endLoans xs) = .endLoans xs := by
  simp [ReadMap.operation,Operation.mapOperands,Operation.traverse,ReadMap.operand,Id.run,List.mapM_id]
  exact List.map_id xs

/-- With unchanged refusal edges, rechecking preserves each loan end,
    including its position, descriptor order and successors. -/
theorem Output.preserves_end (ok : Output a p code) (same : a.code.any (prunes a.can) = false)
    (hit : fetch a.code pc (.step (.endLoans ids) y n)) :
    fetch code pc (.step (.endLoans ids) y n) := by
  obtain ⟨bound,at_⟩ := Array.getElem?_eq_some_iff.mp hit
  have inactive : ¬active a := by
    simp [active,needsPlan,same]
    intros
    exact ⟨pc,bound,by rw [at_]⟩
  obtain ⟨r,read⟩ := ok.preserved inactive _ _ hit
  simpa only [ReadMap.instruction,unchanged] using read

def Emitted (a : Input) (dst : Nat) (op : Op) := ∃ src, Discharged a dst src ∧ ∃ r : ReadMap, r.operation src = op

theorem Emitted.group (hit : Emitted a dst (.endLoans xs)) : Safe a dst xs ∧ xs ≠ [] := by
  obtain ⟨op,safe,r,eq⟩ := hit
  cases op <;> try contradiction
  case endLoans ls =>
    rw [unchanged] at eq
    cases Operation.endLoans.inj eq
    exact safe

structure SegmentAt (a : Input) (code : Array Instr) (t : Target) (start : Nat) (xs : List Op) : Prop where
  dst : t.dst < a.code.size
  path : Route (fetch code) a.code.size t.dst start xs
  mapping : Allocated t.ops xs
  length : xs.length ≤ a.width+1
  released : ∀ op ∈ xs, Emitted a t.dst op

private theorem extract (safe : Target.safe a t) (link : Target.routed t (loaded code) a.code.size start) :
    ∃ xs, SegmentAt a code t start xs := by
  obtain ⟨xs,path,map⟩ := Route.extract link
  refine ⟨xs,safe.1,path,map,map.length.symm ▸ safe.2.1,?_⟩
  intro op hit
  obtain ⟨source,mem,r,eq⟩ := map.original hit
  exact ⟨source,safe.2.2 source mem,r,eq⟩

/-- Read both branch heads from the allocated code. The physical
    chains contain at most one return per selected slot and one group
    end, at fresh positions that lead back to the original body. -/
theorem Rewritten.branches (ok : Rewritten a p code) (hit : fetch a.code pc (.step op yes no)) :
    ∃ (r : ReadMap) (y n : Nat) (ys ns : List Op),
      fetch code pc (.step (r.operation op) y n) ∧
      SegmentAt a code (success p pc yes) y ys ∧ SegmentAt a code (refusal p pc op yes no) n ns := by
  obtain ⟨here,src⟩ := Array.getElem?_eq_some_iff.mp hit
  have routes := ok.sites pc here
  have fit := ok.graph.get pc here
  rw [getElem!_pos a.code pc here,src] at routes fit
  obtain ⟨y,n,⟨r,ins⟩,yp,np⟩ := routes
  obtain ⟨yok,nok⟩ := ok.guard.both_safe (pc := pc) fit
  obtain ⟨ys,yp⟩ := extract yok yp
  obtain ⟨ns,np⟩ := extract nok np
  exact ⟨r,y,n,ys,ns,ins,yp,np⟩

end Release
end ViveProofs.Cost.Liveness
