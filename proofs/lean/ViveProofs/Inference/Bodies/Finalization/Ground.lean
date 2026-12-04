-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Finalization.Snapshot

/-! A solved row has a ground parameter vector, local
    binding types and expression types with call targets.
    The constant evaluator consumes this interpretation. -/
namespace ViveProofs.Inference.Bodies.Finalization
open Vive.Surface Vive.Surface.Elaboration Unification

open Persistence (signature)
open ViveProofs.Effects.Generation (Relates)

structure Values where
  exprs : SiteMap ExprInfo
  bindings : SiteMap Ty
  params : Array (String × Ty)

def values (row : Inferred) (sig : Signature) (σ : Assignment) : Values :=
  ⟨exprs row σ,bindings row σ,params sig σ⟩

def vars (row : Inferred) (sig : Signature) := exprVars row ++ (bindingVars row ++ paramVars sig)

def read (row : Inferred) (sig : Signature) : Solve Values := do
  return ⟨←row.resolveSites,←resolveBindings row,←resolveParams sig⟩

theorem query (row : Inferred) (sig : Signature) : Query (read row sig) (vars row sig) (values row sig) := by
  unfold read
  simp only [bind_pure_comp]
  exact (expression_queries row).bind (fun es => (binding_queries row).bind fun bs => (parameter_queries sig).map (Values.mk es bs))

def body (w : Work) : Array Stmt := match w.function.body with | .statements xs => xs | _ => #[]

def fold (q : Problem) (row : Inferred) (v : Values) :=
  constants ⟨row.work.path,q.env,row.stored,v.exprs,q.binder?,q.needs⟩ (body row.work)

def make (row : Inferred) (v : Values) (f : Constants) (t : Ty) : CheckedFunction :=
  { path := row.work.path
    decl := row.work.decl
    params := v.params
    result := t
    exprs := f.exprs
    bindings := v.bindings
    origins := row.origins
    calls := row.calls
    effects := if row.task then #["spawn"] else #[] }

def ground (q : Problem) (row : Inferred) (σ : Assignment) : Except String CheckedFunction := do
  let sig := signature q row.work
  let v := values row sig σ
  return make row v (←fold q row v) (σ sig.result)

def required (q : Problem) (row : Inferred) :=
  let sig := signature q row.work
  vars row sig ++ [sig.result]

def update (q : Problem) (f : Constants) : Solve Unit := do
  if q.binder?.isSome then modify fun st => {st with needs := f.needs}

def result (q : Problem) (row : Inferred) (f : Constants) := do
  update q f
  known row.work.decl.name.toSite (signature q row.work).result

private theorem update_query (q c) : Query (update q c) [] (fun _ => ()) := by
  unfold update
  split
  · let setter := fun st : Problem => {st with needs := c.needs}
    exact ⟨Relates.modify setter (fun _ => Output.ReadOnly.fixed rfl rfl rfl),fun _ x => by cases x; simp [Agrees,ViveProofs.Parser.reads_modify]⟩
  · exact Query.pure _

theorem result_query (q row f) : Query (result q row f) [(signature q row.work).result] (· (signature q row.work).result) :=
  (update_query q f).bind (fun _ => Query.known ..)

def start (q : Problem) (row : Inferred) := {q with path := row.work.path}

private theorem if_bind {p : Prop} [Decidable p] (a b : Solve α) (k : α → Solve β) :
    ((if p then a else b) >>= k) = if p then a >>= k else b >>= k := by split <;> rfl

theorem stages (q : Problem) (row : Inferred) :
    Elaboration.finish row q = ((do
      let v ← read row (signature q row.work)
      let f ← liftM (fold q row v)
      return make row v f (←result q row f)) : Solve CheckedFunction) (start q row) := by
  simp only [read,resolveBindings,resolveParams,fold,make,result,update,if_bind,bind_assoc,pure_bind]
  rfl

end ViveProofs.Inference.Bodies.Finalization
