-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Client.Selection
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.VectorDedup.Adjacent.Keys
import Vive.Core.Reference.Library.VectorDedup.Shared.Execution
import Vive.Core.Reference.Library.VectorDedup.Natural.Execution
import ViveProofs.Libraries.StructuralKeys.Reader.Relations

/-! Match the policy methods selected for the caller's concrete type tuple
    with the callees seen at each decision and disposal instruction. -/
namespace ViveProofs.Libraries.Authored.Deduplication
open Vive.Core
open Reference.Library.VectorDedup
variable {lib : Inventory files}

structure Target (s : Client.Root lib.checked root) (name : String) (types : List Ty)
    (callee : Adjacent.Selected s.graph) where
  request : Query lib
  asked : lib.query name types = .ok request
  selected : Client.Installed s request
  called : selected.val.proc = callee.proc

def target (s : Client.Root lib.checked root) (name : String) (types : List Ty)
    (callee : Adjacent.Selected s.graph) : Result (Target s name types callee) :=
  match ask : lib.query name types with
  | .error err => .error err
  | .ok q => do
    let some ⟨selected,same_⟩ := s.link? q callee
      | throw s!"'{name}' does not select the worker at this call"
    return ⟨q,ask,selected,same_⟩

structure Filter (s : Client.Root lib.checked root) (name : String) (types : List Ty)
    (rule : CheckedProc → Type := Adjacent.Public s.graph) where
  request : Query lib
  asked : lib.query name types = .ok request
  selected : Client.Installed s request
  body : rule selected.val.proc

def captureWith {rule : CheckedProc → Type} (s : Client.Root lib.checked root) (name : String) (types : List Ty)
    (read? : (q : CheckedProc) → Option (rule q)) : Result (Filter s name types rule) :=
  match ask : lib.query name types with
  | .error err => .error err
  | .ok q => do
    let some entry := s.lookup? q | throw s!"'{root}' did not select this instance of '{name}'"
    let some body := read? entry.val.proc
      | throw s!"'{name}' does not match the adjacent worker"
    return ⟨q,ask,entry,body⟩

def capture (s : Client.Root lib.checked root) (name : String) (types : List Ty) :=
  captureWith s name types (Adjacent.public? s.graph)

/-- Link structural equality for the element type selected by the original client. -/
structure Structural (s : Client.Root lib.checked root) (T : Ty) where
  entry : Filter s "vector_dedup" [T] (Natural.Certificate s.graph)
  plan : StructuralKeys.Plan
  declared : StructuralKeys.Declared lib.checked.records .structural T plan
  related : StructuralKeys.Related .equality s.graph entry.body.cmp.proc plan

def structural (s : Client.Root lib.checked root) (T : Ty) : Result (Structural s T) := do
  let entry ← captureWith s _ [T] (Natural.read? s.graph)
  let some k := StructuralKeys.infer lib.checked.records .structural s.graph.procs.length T
    | throw "no structural key plan for this resident"
  let some cmp := StructuralKeys.relate s.graph entry.body.cmp.proc .equality k.val
    | throw "changed structural equality worker"
  return ⟨entry,k.val,k.property,cmp.down⟩

/-- Every ready key compares, even across records with separately allocated fields. -/
theorem Structural.executes {s : Client.Root lib.checked root} (g : Structural s T) (cap : Nat)
    (xs : List Reference.Value) (fit : xs.length < UInt64.size) (ready : ∀ x ∈ xs, g.plan.Ready x) :
    let out := Natural.runs g.plan.same xs
    ∃ ticks, Reference.Library.Returns s.graph pol (ticks+11*xs.length+7)
      (Reference.Machine.frame g.entry.selected.val.proc (Natural.slots cap xs)) m true
      (Natural.slots cap out.kept) (Natural.settle id m out.released) := by
  have cmp : Natural.Reads g.entry.body.cmp pol id g.plan.same g.plan.Ready (fun _ _ => True) := by
    intro mem x y hx hy
    obtain ⟨n,_,done_,same⟩ := g.related pol mem x y hx hy
    change _ = StructuralKeys.bit (g.plan.same x y) at same
    rw [same] at done_
    exact ⟨n,done_,True.intro⟩
  obtain ⟨n,walk,_⟩ := cmp.walk m ready
  simp only [List.map_id] at walk
  exact ⟨n,g.entry.body.executes cap fit walk⟩

structure Borrowed (s : Client.Root lib.checked root) (P T : Ty) where
  entry : Filter s "vector_dedup_by_ref" [P,T] (Shared.Certificate s.graph)
  predicate : Target s "same_vector_neighbors" [P,T] entry.body.h.compare
  resident : Target s "settle_vector_dedup_value" [P,T] entry.body.h.dispose

def borrowed (s : Client.Root lib.checked root) (P T : Ty) : Result (Borrowed s P T) := do
  let entry ← captureWith s _ [P,T] (Shared.read? s.graph)
  return ⟨entry,←target s _ [P,T] entry.body.h.compare,←target s _ [P,T] entry.body.h.dispose⟩

def Filter.handlers {s : Client.Root lib.checked root} (a : Filter s name types) := a.body.worker.cert.h

structure Mutable (s : Client.Root lib.checked root) (P S T : Ty) where
  entry : Filter s "vector_dedup_by_with_settlement" [P,S,T]
  decision : Adjacent.Mutable entry.handlers
  predicate : Target s "same_vector_dedup_items" [P,T] decision.predicate
  resident : Target s "settle_vector_dedup_value" [S,T] entry.handlers.dispose

def mutable (s : Client.Root lib.checked root) (P S T : Ty) : Result (Mutable s P S T) := do
  let entry ← capture s _ [P,S,T]
  let some decision := Adjacent.mutable? entry.handlers | throw "changed mutable predicate"
  return ⟨entry,decision,←target s _ [P,T] decision.predicate,←target s _ [S,T] entry.handlers.dispose⟩

structure Projected (s : Client.Root lib.checked root) (P S T K : Ty) where
  entry : Filter s "vector_dedup_by_key_with_policy" [P,S,T,K]
  decision : Adjacent.Projected entry.handlers
  project : Target s "project_vector_dedup_key" [P,T,K] decision.project
  equal : Target s "equal_vector_dedup_keys" [S,K] decision.equal
  key : Target s "settle_vector_dedup_value" [S,K] decision.settle
  resident : Target s "settle_vector_dedup_value" [S,T] entry.handlers.dispose

def projected (s : Client.Root lib.checked root) (P S T K : Ty) : Result (Projected s P S T K) := do
  let entry ← capture s _ [P,S,T,K]
  let some decision := Adjacent.projected? entry.handlers | throw "changed projected decision"
  return ⟨entry,decision,←target s _ [P,T,K] decision.project,←target s _ [S,K] decision.equal,
    ←target s _ [S,K] decision.settle,←target s _ [S,T] entry.handlers.dispose⟩

open Reference Library Adjacent

def defaultCode (key : String) : List Instr :=
  [.step (.set 3 (.lit 1)) 1 1,.step (.call key [] [1,2,3] []) 2 2,.ret true]

structure DefaultKey {h : Handlers p} (rs : List Record) (g : Adjacent.Projected h) (ty : Ty) where
  key : Adjacent.Selected p
  plan : StructuralKeys.Plan
  declared : StructuralKeys.Declared rs .structural ty plan
  related : StructuralKeys.Related .equality p key.proc plan
  body : Body g.equal.proc (defaultCode key.name) 0
  drops : Drops g.settle.proc

variable {h : Handlers p}

def defaultKey? (rs : List Record) (g : Adjacent.Projected h) (ty : Ty) :
    Option (DefaultKey rs g ty) := do
  let key ← Worker.find? p g.equal.proc 1 (fun _ => some ())
  let plan ← StructuralKeys.infer rs .structural p.procs.length ty
  let related ← StructuralKeys.relate p key.proc .equality plan.val
  let body ← body? g.equal.proc (defaultCode key.name) 0
  let drop_ ← drops? g.settle.proc
  return ⟨key,plan.val,plan.property,related.down,body.down,drop_.down⟩

variable {g : Adjacent.Projected h}

theorem DefaultKey.settled (d : DefaultKey rs g ty) (a : Pair) (key : Value) :
    g.settled pol a key ⟨a.state.settlement,release key a.state.memory⟩ true 2 :=
  ⟨by simp,d.drops.executes a.state.settlement key a.state.memory⟩

theorem DefaultKey.compared (d : DefaultKey rs g ty) (a : Pair)
    (hx : d.plan.Ready x) (hy : d.plan.Ready y) :
    ∃ n, g.compared pol a x y ⟨a.state.settlement,a.state.memory⟩
      (some (StructuralKeys.bit (d.plan.same x y))) n := by
  let state := a.state.settlement
  let m := a.state.memory
  obtain ⟨n,r,done,same⟩ := d.related pol m x y hx hy
  change r = StructuralKeys.bit (d.plan.same x y) at same
  rw [←same]
  let s : Slots := #[some state,some (.reference x),some (.reference y),none]
  let t := s.set! 3 (word 1)
  let out := s.set! 3 (word r)
  have start : runOp pol s m (.set 3 (.lit 1)) = .ok ⟨true,t,m⟩ := rfl
  have end_ : Returns p pol 1 ⟨g.equal.proc,2,out⟩ m true out m := ⟨out,ret (d.body.site 2),rfl⟩
  have ran := d.key.call (s:=t) (d.body.site 1) rfl done (Nat.le_refl 3) rfl end_
  refine ⟨n+3,by simp,.reference x,.reference y,?_⟩
  rw [Machine.frame,entry_vacant_locals d.body.vacant]
  exact ran.before (step (d.body.site 0) start)

end ViveProofs.Libraries.Authored.Deduplication
