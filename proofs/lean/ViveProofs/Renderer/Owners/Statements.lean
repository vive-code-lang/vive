-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Emission
import Vive.Compiler.Optimization.OwnerDefaults.Certificate
import Vive.Compiler.Optimization.OwnerDefaults.Producer.Lowering
import ViveProofs.Renderer.Owners.Bytes

/-! Tie the reviewed range list and the parsed C statement to the
    same instruction in the selected worker. -/
namespace ViveProofs.Renderer.Owners
open Vive Vive.Core Native C.Owners.Allocation
open Vive.Compiler.Optimization.OwnerDefaults
open Optimizer.Workers (WorkerVariant)
variable {l : Lowering} {pc : Nat} {rs : Initialization.ZeroRanges} {f : Optimizer.Workers.Frame} {w : WorkerPlan}

theorem parts (ran : verify l = .ok n) : certify l = .ok n ∧ problem l = none := by
  unfold verify at ran
  cases src : certify l <;> simp only [src,bind,Except.bind] at ran
  · contradiction
  · cases out : problem l <;> simp [out,pure,Except.pure,throw] at ran
    subst n
    exact ⟨rfl,rfl⟩

private theorem render_frame (ok : problem l = none) (h : f ∈ l.workerFrames) (plan : f.freshOwners[pc]? = some rs) :
    rendered (l.emitter f) pc rs = true := by
  have clean := List.findSome?_eq_none_iff.mp ok f h
  dsimp only at clean
  generalize absent : List.find? _ _ = bad at clean
  cases bad <;> try contradiction
  have mem : (pc,rs) ∈ f.freshOwners.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr plan
  simpa using List.find?_eq_none.mp absent _ mem

private theorem shape (selected : w ∈ (l.planWorkers reader_ kernels).workers) :
    ∃ f ∈ l.workerFrames, w.toProcedure = f.toProcedure ∧
      ∀ pc rs, rendered w.toEmitter pc rs = rendered (l.emitter f) pc rs := by
  obtain ⟨plan,fromPlan,rfl⟩ := List.mem_map.mp selected
  obtain ⟨ready,fromFrame,h⟩ := List.mem_map.mp fromPlan
  obtain ⟨frame,mem,k⟩ := List.mem_map.mp fromFrame
  subst plan
  subst ready
  exact ⟨frame,mem,rfl,fun _ _ => rfl⟩

private theorem render_worker (ok : problem l = none)
    (selected : w ∈ (l.planWorkers reader_ kernels).workers) (plan : w.freshOwners[pc]? = some rs) :
    rendered w.toEmitter pc rs = true := by
  obtain ⟨f,h,eq,output⟩ := shape selected
  rw [output]
  change w.toProcedure.freshOwners[pc]? = some rs at plan
  rw [eq] at plan
  exact render_frame ok h plan

private theorem all_variants (h : rendered e pc rs) (variant : WorkerVariant) (site : Request.at? e.proc pc = some req) :
    (e.graph.findProc? e.proc.decl.name).bind (Request.at? · pc) = some req ∧
      req.valid (variantFrame variant e) pc rs := by
  simp only [rendered,site,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,?_⟩
  cases variant
  case checked => exact h.2
  all_goals exact h.1.2

private theorem allocations (ran : verify l = .ok count)
    (selected : w ∈ (l.planWorkers reader_ kernels).workers) (plan : w.freshOwners[pc]? = some rs)
    (site : w.proc.code[pc]? = some (.step (.alloc i (.lit n)) y z)) (v : WorkerVariant) :
    (∃ regions, review l.graph ⟨w.proc.decl.name,y,i,[]⟩ n.toNat rs = .ok regions) ∧
      (Request.mk i n y z).valid (variantFrame v w.toEmitter) pc rs := by
  obtain ⟨f,m,eq,_⟩ := shape selected
  have plans : f.freshOwners[pc]? = some rs := by
    change f.toProcedure.freshOwners[pc]? = some rs
    rw [←eq]
    exact plan
  obtain ⟨q,j,k,a,b,regions,lookup,at_,check⟩ := certified (parts ran).1 m plans
  have same : w.proc.decl.name = f.proc.decl.name := congrArg (·.proc.decl.name) eq
  have g : w.graph = l.graph := by obtain ⟨_,_,rfl⟩ := List.mem_map.mp selected; rfl
  have found : Request.at? w.proc pc = some ⟨i,n,y,z⟩ := by rw [Request.at?,site]
  obtain ⟨source,match_⟩ := all_variants (render_worker (parts ran).2 selected plan) v found
  refine ⟨?_,match_⟩
  rw [g,same,lookup] at source
  simp only [Option.some_bind,Request.at?,at_,Option.some.injEq,Request.mk.injEq] at source
  obtain ⟨rfl,rfl,rfl,rfl⟩ := source
  rw [same]
  exact ⟨regions,check⟩

def Parsed (e : Emitter) (r : Request) (rs : Initialization.ZeroRanges) (stmt : C.Statement) (b : Block) :=
  read (e.place r.dst) (e.bank r.dst) (C.Statement.renderLines [stmt]) = some b ∧
  r.Agrees e rs b ∧ ∀ s ∈ b.stores, Inside r.words.toNat s

theorem statement (ran : verify l = .ok count)
    (selected : w ∈ (l.planWorkers reader_ kernels).workers) (plan : w.freshOwners[pc]? = some rs)
    (site : w.proc.code[pc]? = some (.step (.alloc i (.lit n)) y z))
    (emitted : Instructions.emitOp (variantFrame v w.toEmitter) plans pc (.alloc i (.lit n)) y z body gate fp win = .ok stmt) :
    ∃ b, Parsed (variantFrame v w.toEmitter) ⟨i,n,y,z⟩ rs stmt b ∧
      ∃ regions, review l.graph ⟨w.proc.decl.name,y,i,[]⟩ n.toNat rs = .ok regions := by
  obtain ⟨⟨regions,safe⟩,extracted⟩ := allocations ran selected plan site v
  let e := variantFrame v w.toEmitter
  have equivalent : Instructions.emitOp e [] pc (.alloc i (.lit n)) y z .ordinary = .ok stmt := emitted
  unfold Request.valid Request.block at extracted
  change ((Instructions.emitOp e [] pc (.alloc i (.lit n)) y z .ordinary).toOption.bind
    (fun s => read (e.place i) (e.bank i) (C.Statement.renderLines [s]))).any _ = true at extracted
  rw [equivalent] at extracted
  change (read (e.place i) (e.bank i) (C.Statement.renderLines [stmt])).any _ = true at extracted
  cases parsed : read (e.place i) (e.bank i) (C.Statement.renderLines [stmt]) with
  | none => rw [parsed] at extracted; contradiction
  | some b =>
    rw [parsed] at extracted
    have h : (Request.mk i n y z).Agrees e rs b := of_decide_eq_true extracted
    refine ⟨b,⟨parsed,h,?_⟩,regions,safe⟩
    intro s mem
    apply (reviewed safe).1
    rw [←h.2.2.2.2]
    exact List.mem_map.mpr ⟨s,mem,rfl⟩

theorem Parsed.writes {r : Request} {b : Block} (p : Parsed e r rs stmt b) (data : Array UInt64)
    (length : data.size = b.words) (size : WellSized maxSize b.words) :
    Owners.writes maxSize (encode big data) b.stores = encode big (zeroRanges data rs) := by
  obtain ⟨_,⟨count,_,_,_,eq⟩,inside⟩ := p
  rw [←eq]
  exact contents (by rw [length,count]; exact inside) (by rw [length]; exact size)

end ViveProofs.Renderer.Owners
