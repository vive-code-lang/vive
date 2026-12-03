-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Recorded

/-!
# The required opaque transitions of a tree

A demand gives the exact input and returned role vectors, the outcome
and both intermediate states of one opaque invocation. The sequence
follows execution order through retained helpers.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

structure Demand (σ : Type) where
  name : String
  args : Slots
  before : Memory
  state : σ
  ok : Bool
  result : Slots
  after_ : Memory
  resumed : σ

def Demand.met (req : Demand σ) (supply : Supply σ) :=
  supply req.name req.args req.before req.state req.ok req.result req.after_ req.resumed

def Meets (supply : Supply σ) (ds : List (Demand σ)) := ∀ d ∈ ds, d.met supply

@[simp] theorem meets_nil : Meets supply [] := by simp [Meets]

@[simp] theorem meets_cons : Meets supply [x] ↔ x.met supply := by simp [Meets]

theorem meets_append : Meets supply (xs ++ ys) ↔ Meets supply xs ∧ Meets supply ys := by
  simp [Meets,List.mem_append,or_imp,forall_and]

def Tree.demands (query : Demand σ) : Tree σ → List (Demand σ)
  | .external => [query]
  | .done => []
  | .response r child m h next =>
    let calls := match r.name with
      | .procedure name => child.demands ⟨name,r.args,query.before,query.state,r.ok,r.returned,m,h⟩
      | _ => []
    calls ++ next.demands {query with before := m, state := h}

private theorem itemName (eq : Exchange.replace i a b = some r) : r.name = .item i := by
  cases a with
  | none => contradiction
  | some val =>
    cases val <;> try contradiction
    case record fields =>
      cases hit : fields[i.toNat]? <;> cases b <;> simp [Exchange.replace,hit] at eq <;> cases eq <;> rfl
    case' reference v => cases v <;> try contradiction
    all_goals
      rename_i cap cells
      cases b <;> try contradiction
      rename_i item
      cases hit : IndexedBuffer.exchange cells i.toNat item <;> simp [Exchange.replace,hit] at eq <;> cases eq <;> rfl

theorem Tree.demands_item (tree : Tree σ) (eq : Exchange.replace i a b = some r) :
    (Tree.primitive r m h tree).demands req = tree.demands {req with before := m, state := h} := by
  simp [Tree.primitive,Tree.demands,itemName eq]

theorem Records.needs {run : Runs p supply name args prior m h ok out n k} (info : Records run tree) :
    Meets supply (tree.demands ⟨name,args,m,h,ok,out,n,k⟩) := by
  induction info with
  | external _ used => exact meets_cons.mpr used
  | done => exact meets_nil
  | call _ _ _ sub later => exact meets_append.mpr ⟨sub,later⟩
  | release _ _ ih | text _ _ _ ih => exact ih
  | item _ effect _ ih => rw [Tree.demands_item _ effect]; exact ih

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
