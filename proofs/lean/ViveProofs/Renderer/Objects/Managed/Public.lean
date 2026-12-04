-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Managed.Workers
import ViveProofs.Renderer.Workers.WordStorage

namespace ViveProofs.Renderer.Objects.Managed
open Vive Core
open Compiler.Rendered.ObjectStorage renaming Entry → Wrapper
open Native.ObjectC.Managed (ResultPair paired requests path reproduced)
open C.Objects.Managed (Permit Output Contents)
open C.Service (Profile)
open C.Scalar (Status Store)
variable {p : Checked} {u : C.TranslationUnit} {xs : List UInt64} {cfg : Profile} {c : Wrapper p root u symbol xs}

private theorem word {o : Output} (t : Target c.worker cfg) (hit : t.results.pick permit = some o) :
    ∃ val : Option UInt64, o.value = val.map Contents.word := by
  rw [t.source.symm.trans c.worker.primary.source] at hit
  have valid := c.result _ (path _ hit)
  change (C.Objects.Managed.scalar o.value).isSome = true at valid
  cases eq : o.value with
  | none => exact ⟨none,rfl⟩
  | some data =>
    rw [eq] at valid
    cases data with
    | word x => exact ⟨some x,rfl⟩
    | product | buffer => contradiction

def delivered (caller : Store) (dst : Nat) : Option UInt64 → Status
  | none => .returned false caller
  | some n => .returned true (C.Scalar.put caller dst ⟨.u64,some n.toNat,true⟩)

theorem stage (sig : C.Objects.Managed.single adapter n) (writable : caller dst = some ⟨.u64,old,true⟩) (x : Option UInt64) :
    adapter.finish dst caller (.returned x.isSome (C.Objects.Managed.stage n x)) = delivered caller dst x := by
  have arity : adapter.inputs.length = n := by simpa using congrArg List.length sig.1
  cases x <;> simp [delivered,C.Scalar.Adapter.finish,C.Scalar.Adapter.publish,C.Objects.Managed.stage,sig.2.1,
    arity,writable,guard,Workers.word_cast]

def Published (c : Wrapper p root u symbol xs) (profile : Profile) (permit : Permit) (caller : Store)
    (dst : Nat) (policy : RunPolicy) :=
  ∃ (out : Option UInt64) (raw : Output) (t : Target c.worker profile), ResultPair t policy permit raw ∧
    raw.value = out.map Contents.word ∧ raw.held = 0 ∧
    C.Objects.Managed.invoke u profile symbol xs permit dst caller c.worker.fuel = some (delivered caller dst out)

private theorem publication (t : Target c.worker cfg) (hit : t.results.pick permit = some o) (rel : ResultPair t policy permit o)
    (writable : caller dst = some ⟨.u64,old,true⟩) : Published c cfg permit caller dst policy := by
  obtain ⟨val,payload⟩ := word t hit
  obtain ⟨state,done,r,obs⟩ := rel.2.1
  have held : o.held = 0 := by
    rw [←obs,r.credits,obs,Output.credits,payload]
    cases val <;> rfl
  refine ⟨val,o,t,rel,payload,held,?_⟩
  have invoke := t.entered
  unfold Native.ObjectC.Managed.Worker.start at invoke
  unfold Native.ObjectC.Managed.Worker.run at done
  have read := r.read
  have ok := r.status
  rw [obs,payload] at read ok
  have staged := stage c.signature writable val
  cases val <;> simpa [C.Objects.Managed.invoke,c.parsed,guard,if_pos c.signature,invoke,done,read,C.Objects.Managed.scalar,
    ok] using staged

/-- Each source policy is implemented by the corresponding provider
    in the independently parsed public C definition. Only success
    changes the designated scalar. The allocation table is empty of
    live storage on both exits. -/
theorem publicCall (c : Wrapper p root u symbol xs) (profile : cfg.observe = false)
    (writable : caller dst = some ⟨.u64,old,true⟩) (policy : RunPolicy) :
    Published c cfg (Native.ObjectC.Managed.Source.permit policy) caller dst policy := by
  obtain ⟨t⟩ := c.worker.covered cfg profile
  obtain ⟨_,hit⟩ := t.results.reached t.complete (Native.ObjectC.Managed.Source.permit policy)
  exact publication t hit (paired hit hit rfl) writable

/-- A sequence of actual hook decisions determines a policy yielding
    that same result and the same ordered requests in the source. -/
theorem publicProvider (c : Wrapper p root u symbol xs) (profile : cfg.observe = false)
    (writable : caller dst = some ⟨.u64,old,true⟩) (permit : Permit) : ∃ policy, Published c cfg permit caller dst policy := by
  obtain ⟨t⟩ := c.worker.covered cfg profile
  obtain ⟨_,hit⟩ := t.results.reached t.complete permit
  obtain ⟨ok,same⟩ := reproduced t.possible hit
  exact ⟨_,publication t hit (paired ok hit same) writable⟩

theorem publicIndices (c : Compiler.Rendered.ObjectStorage.Indexed.All req p root) (profile : cfg.observe = false)
    (writable : caller dst = some ⟨.u64,old,true⟩) (policy : RunPolicy) :
    ∀ i, Published (c i).artifact.adapter cfg (Native.ObjectC.Managed.Source.permit policy) caller dst policy :=
  fun i => publicCall (c i).artifact.adapter profile writable policy

end ViveProofs.Renderer.Objects.Managed
