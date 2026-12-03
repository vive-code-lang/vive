-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Allocation.Atomic

/-! Describe compound constructors using a list of allocation
    demands and a final publication. The checked decision tree
    implements the atomic transaction and its reverse unwinding. -/
namespace Vive.Core.Reference.Library.Collection

namespace Bundle
open Adapter (Diagram)
structure Want where
  kind : Kind
  size : Scalar
def Want.demand (d : Want) := Demand.fresh d.kind d.size
def Want.order (r : Input) (d : Want) : Order := ⟨d.kind,index r d.size⟩
def orders (r : Input) (ds : List Want) := ds.map (Want.order r)
def charge (trace : List Action) (d : Want) (ok : Bool) := trace++[.request d.demand ok]
def marks (trace : List Action) : List Want → List Term
  | [] => []
  | d::ds => Issue.mark trace d.demand :: marks (charge trace d true) ds
def stages (args out : Fields) (trace : List Action) (held : List Term) : List Want → Tree Outcome
  | [] => Collection.success out trace
  | d::ds => .branch (.admit trace d.demand)
    (stages args out (charge trace d true) (Issue.mark trace d.demand :: held) ds)
    (.leaf ⟨false,args,charge trace d false ++ held.map .drop⟩)
def open_ (args out : Fields) (ds : List Want) : Tree Outcome := stages args out [] [] ds
def state (r : Input) (trace : List Action) := trace.foldl (Action.apply r) r.mem
def give (r : Input) (d : Want) (id : Nat) := (d.order r).value id
theorem formed (r : Input) (past : List Action) (d : Want) :
    value r (Issue.mark past d.demand)=give r d (state r past).owners := by
  rw [state,Issue.issued]; rfl
private theorem paid (r : Input) (past) (d : Want) (h : (d.order r).admit r.policy (state r past)=ok) :
    state r (charge past d ok)=(d.order r).pay (state r past) ok := by
  simp only [charge,state,List.foldl_append,List.foldl_cons,List.foldl_nil,Action.apply]
  exact Order.charge _ _ _ _ rfl h
private theorem stamp (r : Input) (past) (d : Want) :
    (state r (charge past d true)).owners = (state r past).owners + (d.order r).serial := by
  simp only [charge,state,List.foldl_append,List.foldl_cons,List.foldl_nil,Issue.action]
  cases d with | mk k size => cases k <;> rfl
theorem contents (r : Input) (trace : List Action) (ds : List Want) :
    (marks trace ds).map (value r)=values (state r trace).owners (orders r ds) := by
  induction ds generalizing trace with
  | nil => rfl
  | cons d ds ih => simp [orders,marks,formed,ih,stamp,values,give]

def unwind (r : Input) (m : Memory) (vs : List Term) := vs.foldl (fun q v => Reference.release (value r v) q) m
def pack (r : Input) (o : Outcome) := (o.ok,o.fields,state r o.trace)
def read (r : Input) (t : Tree Outcome) := pack r (t.eval (Question.test r))
def answer (r : Input) (args out : Fields) (held : List Term) (res : Receipt) :=
  if res.ok then (true,out,res.mem) else (false,args,unwind r res.mem held)
private theorem add {held : List Term} (r : Input) (d : Want) (trace : List Action) (res : Receipt) :
    answer r args out held (res.add (d.order r) (state r trace).owners) =
    answer r args out (Issue.mark trace d.demand :: held) res := by
  have same : (res.add (d.order r) (state r trace).owners).ok = res.ok := rfl
  simp only [answer,same,unwind,List.foldl_cons,formed,give,Order.release]
  unfold Receipt.add; cases res.ok <;> rfl

private theorem actual (r : Input) (t : List Action) (d : Want) :
    Question.test r (.admit t d.demand)=(d.order r).admit r.policy (state r t) := Order.decision ..
theorem follows (r : Input) (args out : Fields) (past : List Action) (held : List Term) (ds : List Want) :
    read r (stages args out past held ds) =
      answer r args out held (issue r.policy (state r past) (orders r ds)) := by
  induction ds generalizing past held with
  | nil => rfl
  | cons d ds ih =>
    simp only [read,stages,Diagram.eval,actual,orders,List.map_cons,issue]
    cases h : (d.order r).admit r.policy (state r past)
    · change (false,args,state r (charge past d false ++ held.map .drop)) = (false,args,unwind r ((d.order r).pay (state r past) false) held)
      rw [←paid r past d h]
      simp only [state,List.foldl_append,List.foldl_map,Action.apply,unwind]
    · simp only [↓reduceIte,add,←paid r past d h]
      exact ih _ _

def transaction (r : Input) (ds : List Want) := issue r.policy r.mem (orders r ds)
def contract (args out : Fields) (ds : List Want) : Contract := ⟨args,open_ args out ds⟩
def result (r : Input) (args out : Slots) (res : Receipt) : Adapter.Call :=
  ⟨args,r.mem,r.policy,0,res.ok,if res.ok then out else args,res.mem⟩
theorem exact (r : Input) (args out : Fields) (ds : List Want) :
    (contract args out ds).spec r = result r (interpret r args) (interpret r out) (transaction r ds) := by
  have eq := follows r args out [] [] ds
  let dest := fun v : Bool × Fields × Memory => Adapter.Call.mk (interpret r args) r.mem r.policy 0 v.1 (interpret r v.2.1) v.2.2
  change dest (read r (stages args out [] [] ds)) = _
  rw [eq]
  change dest (answer r args out [] (transaction r ds)) = _
  unfold answer result
  cases (transaction r ds).ok <;> rfl
end Bundle

end Vive.Core.Reference.Library.Collection
