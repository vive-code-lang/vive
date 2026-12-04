-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR

/-! The SSA builder shares a predecessor list among a block's
    parameters. Its cached edge order and arity describe exactly the
    input rows stored when it creates each parameter. -/
namespace Vive.Core.SSA.Parameter

abbrev Rows (order : List Edge) := {rows : List (Edge × Value) // rows.map Prod.fst = order}

@[specialize] def gather [Monad m] {keys : List Edge → Prop} (read : Edge → m Value) (todo : List Edge)
    (seen : List (Edge × Value)) (order : keys (todo.reverse ++ seen.map Prod.fst)) :
    m {rs : List (Edge × Value) // keys (rs.map Prod.fst)} :=
  match todo with
  | [] => pure ⟨seen,order⟩
  | e :: rest => do
    let v ← read e
    gather read rest ((e,v) :: seen) (by simpa [List.reverse_cons,List.append_assoc] using order)

@[inline] def rows [Monad m] (read : Edge → m Value) (edges : List Edge) : m (Rows edges.reverse) :=
  gather (keys := (· = edges.reverse)) read edges [] (by simp)

inductive Built : Parameter → Prop where
  | fresh (key : Value) (rows : List (Edge × Value)) : Built (pack key (rows.map Prod.fst) rows.length rows)
  | renamed : Built p → Built (p.rename norm)

/-- Only the ordered parameter array is stored in the mutable reference. -/
abbrev Batch := {ps : Array Parameter // ∀ p ∈ ps, Built p}

def Batch.empty : Batch := ⟨#[],by simp⟩

@[inline] def Batch.push (ps : Batch) (key : Value) (plan : List Edge × Nat) (rows : List (Edge × Value))
    (exact_ : plan = (rows.map Prod.fst,rows.length)) : Batch :=
  ⟨ps.1.push (pack key plan.1 plan.2 rows),by
    intro p member
    rcases Array.mem_push.mp member with kept | rfl
    · exact ps.2 p kept
    · rw [exact_]; exact .fresh _ _⟩

@[inline] def Batch.rename (ps : Batch) (removed : Value → Bool) (norm : Value → Value) : Batch :=
  ⟨ps.1.filterMap (fun p => if removed p.value then none else some (p.rename norm)),by
    intro p member
    obtain ⟨q,found,eq⟩ := Array.mem_filterMap.mp member
    split at eq
    · contradiction
    · cases Option.some.inj eq; exact .renamed (ps.2 _ found)⟩

end Vive.Core.SSA.Parameter
