-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Bulk.Worker

namespace Vive.C.Objects.Bulk
open Machine (Code Block)
private abbrev Stmt := Group.Statement

private abbrev Table (α : Type) := List (String × α)

private inductive Row (w : Code) : Option Scalar.Tokens → Option Block → Option Stmt → Prop
  | absent : Row w none none none
  | present (hit : Group.ordinary w ts b = some op) : Row w (some ts) b (some op)

/-- Zip preserved tokens and compiled atoms. The preheader is interpreted
    separately. No jump in this profile targets a fault cleanup. -/
private def table (w : Code) (skip : Option String) :
    (raw : Table Scalar.Tokens) → (blocks : Table (Option Block)) →
    Option {xs : Table Stmt // ∀ l, (raw.lookup l).any (Group.negative w) = false ∧
      (skip ≠ some l → Row w (raw.lookup l) (blocks.lookup l).join (xs.lookup l))}
  | [],[] => some ⟨[],fun _ => ⟨rfl,fun _ => .absent⟩⟩
  | (key,ts)::rs,(other,b)::bs => do
    if ok : key = other ∧ Group.negative w ts = false then
      let tail ← table w skip rs bs
      if gate : skip = some key then
        return ⟨tail.val,by
          intro l
          by_cases eq : l = key
          · simp [eq,gate,List.lookup,ok.2]
          · simpa [List.lookup,← ok.1,beq_eq_false_iff_ne.mpr eq] using tail.property l⟩
      else
        match hit : Group.ordinary w ts b with
        | none => none
        | some stmt => return ⟨(key,stmt)::tail.val,by
            intro l
            by_cases eq : l = key
            · simp only [eq,List.lookup,← ok.1,beq_self_eq_true,Option.any_some,Option.join]
              exact ⟨ok.2,fun _ => .present hit⟩
            · simpa [List.lookup,← ok.1,beq_eq_false_iff_ne.mpr eq] using tail.property l⟩
    else none
  | _,_ => none

private def ordinary (w : Code) (skip : Option String) :
    Option {xs : Table Stmt // ∀ l, skip ≠ some l → Group.lookup w l = xs.lookup l} := do
  let t ← table w skip w.worker.blocks w.blocks
  return ⟨t.val,by
    have normal (l : String) : Group.aborts w l = false := by
      unfold Group.aborts
      change (w.signed && (w.worker.blocks.lookup l).any _) = false
      rw [(t.property l).1,Bool.and_false]
    intro l keep
    have row : Row w (w.worker.fetch l) (w.fetch l) (t.val.lookup l) := (t.property l).2 keep
    generalize a : w.worker.fetch l = raw at row
    generalize b : w.fetch l = atom at row
    generalize t.val.lookup l = stmt at row ⊢
    cases row with
    | absent => exact Group.lookup_missing a
    | present hit => exact Group.lookup_ordinary normal a (by rwa [b])⟩

private def site (l next : String) (hot cold : Option Stmt) : Option (PLift (Site l next hot cold)) := do
  if e : hot = cold then return ⟨e ▸ .same _⟩
  match hot with
  | some (.atom (.jump j)) =>
    if h : j = l ∧ cold = some (.atom (.jump next)) then return ⟨by rw [h.1,h.2]; exact .jump⟩ else none
  | some (.atom (.assign p e j)) =>
    if h : j = l ∧ cold = some (.atom (.assign p e next)) then
      return ⟨by rw [h.1,h.2]; exact .assign ..⟩
    else none
  | _ => none

private def pairs (label header : String) : (h c : Table Stmt) →
    Option (PLift (∀ l, Site label header (h.lookup l) (c.lookup l) ∧ Plain (c.lookup l)))
  | [],[] => some ⟨fun _ => ⟨.same _,trivial⟩⟩
  | (key,hot)::hs, (other,cold)::cs => do
    let inst : Decidable (Plain (some cold)) := by cases cold <;> unfold Plain <;> infer_instance
    if ok : key = other ∧ Plain (some cold) then
      let here ← site label header (some hot) (some cold)
      let tail ← pairs label header hs cs
      return ⟨by
        intro l
        simp only [List.lookup,← ok.1]
        cases l == key
        · exact tail.down l
        · exact ⟨here.down,ok.2⟩⟩
    else none
  | _,_ => none

abbrev Statements (c : Code) :=
  {rows : List (String × Group.Statement) // ∀ l, Group.lookup c l = rows.lookup l}

def sites (h c : Code) (label header : String) :
    Option { _rows : Statements c // (∀ l, l ≠ label → Site label header (Group.lookup h l) (Group.lookup c l)) ∧
      ∀ l, Plain (Group.lookup c l) } := do
  let hot ← ordinary h (some label)
  let cold ← ordinary c none
  let checked ← pairs label header hot.val cold.val
  return ⟨⟨cold.val,fun l => cold.property l (by simp)⟩,by
    constructor
    · intro l ne
      rw [hot.property l (by simp [Ne.symm ne]),cold.property l (by simp)]
      exact (checked.down l).1
    · intro l
      rw [cold.property l (by simp)]
      exact (checked.down l).2⟩

end Vive.C.Objects.Bulk
