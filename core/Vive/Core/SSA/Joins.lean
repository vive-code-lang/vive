-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR

/-! The SSA builder shares a predecessor list among a block's
    parameters. Its cached edge order and arity describe exactly the
    input rows stored when it creates each parameter. -/
namespace Vive.Core.SSA.Parameter

def Describes (valid : Edge → Value → Prop) (rows : List (Edge × Value)) :=
  ∀ e v, (e,v) ∈ rows → valid e v

abbrev Rows (valid : Edge → Value → Prop) (order : List Edge) :=
  {rows : List (Edge × Value) // rows.map Prod.fst = order ∧ Describes valid rows}

@[specialize] def gather [Monad m] {keys : List Edge → Prop} {valid : Edge → Value → Prop}
    (read : (e : Edge) → m {v // valid e v}) (todo : List Edge) (seen : List (Edge × Value))
    (order : keys (todo.reverse ++ seen.map Prod.fst)) (holds : Describes valid seen) :
    m {rs : List (Edge × Value) // keys (rs.map Prod.fst) ∧ Describes valid rs} :=
  match todo with
  | [] => pure ⟨seen,order,holds⟩
  | e :: rest => do
    let v ← read e
    have yes : Describes valid ((e,v.val) :: seen) := by
      intro k w hit
      rcases List.mem_cons.mp hit with eq | before
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact v.property
      exact holds k w before
    gather read rest ((e,v.val) :: seen) (by simpa [List.reverse_cons,List.append_assoc] using order) yes

@[inline] def rows [Monad m] {valid : Edge → Value → Prop} (read : (e : Edge) → m {v // valid e v}) (edges : List Edge) :
    m (Rows valid edges.reverse) :=
  gather (keys := (· = edges.reverse)) read edges [] (by simp) (by simp [Describes])

inductive Built : Parameter → Prop where
  | fresh (key : Value) (rows : List (Edge × Value)) : Built (pack key (rows.map Prod.fst) rows.length rows)
  | renamed : Built p → Built (p.rename norm)

/-- Only the ordered parameter array is stored in the mutable reference. -/
abbrev Batch := {ps : Array Parameter // ∀ p ∈ ps, Built p}

@[inline] def Batch.rename (ps : Batch) (removed : Value → Bool) (norm : Value → Value) : Batch :=
  ⟨ps.1.filterMap (fun p => if removed p.value then none else some (p.rename norm)),by
    intro p member
    obtain ⟨q,found,eq⟩ := Array.mem_filterMap.mp member
    split at eq
    · contradiction
    · cases Option.some.inj eq; exact .renamed (ps.2 _ found)⟩

end Vive.Core.SSA.Parameter
