-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Cache.Archive

/-! Declared procedure signatures, refusal guarantees, methods and
    exclusive-slice interfaces determine local body admission.
    Abstract over the independently loaded implementation bodies. -/
namespace ViveProofs.Cost.Cache

open Vive.Core Admission
open Vive.Compiler.Package (packageMemo coalesce admissionProgram bindData imported)

structure Interface where
  signatures : List (Proc × Bool)
  methods : MethodTable
  slices : List SliceInterface

def signature (m : Member) := (m.signature,m.withoutRefusal)
def visible (e : Imports) : Interface := ⟨e.members.map signature,e.methods,e.slices⟩

private def erase (m : Member) := {m with checked := default}

private def frame (i : Interface) : Imports :=
  {members := i.signatures.map fun (d,b) => ⟨d,default,b⟩,methods := i.methods,slices := i.slices}

private theorem frames (e : Imports) : (frame (visible e)).members = e.members.map erase := by
  simp only [frame,visible,List.map_map]; rfl

private theorem names (xs : List Member) : (xs.map erase).map Member.signature = xs.map Member.signature := by
  rw [List.map_map]; rfl

private theorem find (xs : List Member) (n : String) :
    (xs.map erase).find? (·.signature.name == n) = (xs.find? (·.signature.name == n)).map erase := by
  rw [List.find?_map]; rfl

private theorem aliasLookup (alias : String) (x : Option Member) (m : Std.HashMap String Proc) :
    (x.map erase).elim m (fun r => m.insert alias r.signature) = x.elim m (fun r => m.insert alias r.signature) := by
  cases x <;> rfl

private theorem fixed (xs : List Member) :
    (((xs.map erase).filter (·.withoutRefusal)).map (·.signature.name)) =
      ((xs.filter (·.withoutRefusal)).map (·.signature.name)) := by
  rw [List.filter_map,List.map_map]; rfl

private theorem parts (env : Imports) : (frame (visible env)).methods = env.methods ∧
    (frame (visible env)).slices = env.slices := ⟨rfl,rfl⟩

private theorem binding_view (p recheck env memo) :
    bindBodies p recheck (frame (visible env)) memo = bindBodies p recheck env memo := by
  simp only [bindBodies,lowerSlices,callScope,frames,names,find,aliasLookup,(parts env).1,(parts env).2]

theorem binding_eq (same : visible a = visible b) :
    bindBodies p recheck a memo = bindBodies p recheck b memo := by rw [←binding_view _ _ a,same,binding_view]

private theorem quiet_view (ms env rows_) : quietNames ms (frame (visible env)) rows_ = quietNames ms env rows_ := by
  simp only [quietNames,frames,fixed]

private theorem prepared_view (b : BoundBodies) (env : Imports) : b.batch (frame (visible env)) = b.batch env := by
  simp only [BoundBodies.batch,prepareBodies,resolveBodies,localCalls,quiet_view]

theorem prepared_eq (s : BoundBodies) (same : visible a = visible b) : s.batch a = s.batch b := by
  rw [←prepared_view s a,same,prepared_view]

structure SourceContext where
  identity : String
  program : Program
  env : Imports
  memoRecords : Option Vive.Compiler.Package.RecordTerms := none

def Request.context (r : Request) : Result SourceContext := do
  let combined ← coalesce r.dependencies
  let (source,_) ← Vive.Frontend.packageDeclarations r.modules ([combined].flatMap (·.headers))
  let env ← imported [combined]
  return ⟨r.identity,admissionProgram (bindData source.program r.dataSymbols) r.origins r.edits,env,r.memoRecords⟩

def SourceContext.descriptor (s : SourceContext) := (s.identity,s.program,visible s.env)

def Request.descriptor (r : Request) := r.context.map SourceContext.descriptor

private def dispatch (s : SourceContext) : Result Job := do
  let b ← bindBodies s.program false s.env (some (packageMemo s.identity {} plain))
  return ⟨s.identity,s.program,s.env,b,s.memoRecords⟩

theorem prepared (r : Request) : r.prepare = (r.context >>= dispatch) := by
  simp only [Request.prepare,Request.context,bind_assoc,pure_bind,dispatch]

/-- Changes to loaded implementation bodies, requirement facts and
    resident edits are permitted when the local input program and
    visible import interface agree. -/
theorem carries (r q : Request) (same : r.descriptor = q.descriptor) : Carries r q := by
  intro job done
  rw [prepared] at done
  obtain ⟨⟨id_,p,env,terms⟩,here,done⟩ := Result.bind_ok done
  obtain ⟨b,bound,done⟩ := Result.bind_ok done
  cases Except.ok.inj done
  unfold Request.descriptor at same
  rw [here] at same
  cases h : r.context with
  | error _ => rw [h] at same; contradiction
  | ok ctx =>
    rcases ctx with ⟨identity,program,prior,previous⟩
    rw [h] at same
    have eq : (identity,program,visible prior) = (id_,p,visible env) := Except.ok.inj same
    obtain ⟨nameEq,rest⟩ := Prod.mk.inj eq
    obtain ⟨p_,vis⟩ := Prod.mk.inj rest
    subst identity
    subst program
    refine ⟨⟨id_,p,prior,b,previous⟩,?_,rfl,prepared_eq b vis⟩
    rw [prepared,h]
    simp only [dispatch,bind,Except.bind]
    rw [binding_eq vis,bound]
    rfl

theorem History.edit (h : History r prev) (same : r.descriptor = q.descriptor) : History q prev :=
  h.transport (carries r q same)

theorem edit {q : Request} (prev : History r xs) (same : r.descriptor = q.descriptor) (ready : q.prepare = .ok job) :
    (job.check xs plain).map observed = (job.check [] plain).map observed :=
  independent (prev.edit same) .empty ready

end ViveProofs.Cost.Cache
