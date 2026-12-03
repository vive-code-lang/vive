-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.State

/-! Symbolic records and references preserve their individual fields
    while an adapter borrows, projects, packs or unpacks them. -/
namespace Vive.Core.Reference.Library.Adapter
variable {W V : Type}

mutual
inductive Payload (W V : Type)
  | word (n : Number W)
  | atom (v : V)
  | ref (p : Payload W V)
  | record (fields : Fields W V)
  deriving DecidableEq

inductive Fields (W V : Type)
  | nil
  | cons (head : Payload W V) (tail : Fields W V)
  deriving DecidableEq
end

def Fields.ofList : List (Payload W V) → Fields W V
  | [] => .nil
  | p::ps => .cons p (.ofList ps)

def Fields.list : Fields W V → List (Payload W V)
  | .nil => []
  | .cons p ps => p::ps.list

def Payload.tuple (ps : List (Payload W V)) : Payload W V := .record (.ofList ps)

mutual
def Payload.value (e : Env W V) : Payload W V → Value
  | .atom v => e.object v
  | .word n => .word (e.number n)
  | .ref p => .reference (p.value e)
  | .record fs => .record (fs.values e)

def Fields.values (e : Env W V) : Fields W V → List Value
  | .nil => []
  | .cons x xs => x.value e :: xs.values e
end

mutual
def Payload.inert : Payload W V → Bool
  | .atom _ => false
  | .word _ | .ref _ => true
  | .record fs => fs.inert

def Fields.inert : Fields W V → Bool
  | .nil => true
  | .cons h t => h.inert && t.inert
end

mutual
theorem Payload.discard (e : Env W V) (p : Payload W V) (known : p.inert) : release (p.value e) m = m := by
  cases p with
  | atom _ => contradiction
  | word _ | ref _ => simp [Payload.value,release]
  | record fs => simp only [Payload.value,release,Fields.discard e fs known]

theorem Fields.discard (e : Env W V) (fs : Fields W V) (known : fs.inert) : (fs.values e).foldr release m = m := by
  cases fs with
  | nil => rfl
  | cons h t =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp known
    simp only [Fields.values,List.foldr_cons,Fields.discard e t right,Payload.discard e h left]
end

theorem Fields.mapped (e : Env W V) : (fs : Fields W V) → fs.values e = fs.list.map (Payload.value e)
  | .nil => rfl
  | .cons h t => congrArg (h.value e :: ·) (Fields.mapped e t)

theorem Payload.value_tuple (e : Env W V) (ps : List (Payload W V)) :
    (Payload.tuple ps).value e = Value.record (ps.map (Payload.value e)) := by
  have : (Fields.ofList ps).values e = ps.map (Payload.value e) := by
    induction ps with
    | nil => rfl
    | cons h t ih => exact congrArg (h.value e :: ·) ih
  exact congrArg Value.record this

abbrev Structured (W V : Type) := Template W (Payload W V)
def Env.structured (e : Env W V) : Env W (Payload W V) :=
  { scalar := e.scalar, object := Payload.value e, memory := e.memory, policy := e.policy, units := e.units, saved := e.saved }

def Payload.symbol : Payload W V → Symbol W (Payload W V)
  | .word n => .word n
  | p => .object p

@[simp] theorem Payload.render (e : Env W V) (p : Payload W V) :
    e.structured.value p.symbol = some (p.value e) := by
  cases p <;> rfl

def Structured.slot (s : Structured W V) (i : Nat) : Option (Payload W V) :=
  match s[i]? with
  | some (.word n) => some (.word n)
  | some (.object p) => some p
  | _ => none

theorem Structured.live {s : Structured W V} (e : Env W V) (got : s.slot i = some p) :
    liveAt (e.structured.slots s) i = .ok (p.value e) := by
  unfold slot at got
  split at got <;> try contradiction
  all_goals rename_i x hit; cases got; exact e.structured.live hit rfl

def Payload.deref : Payload W V → Option (Payload W V)
  | .ref val => some val
  | _ => none

private theorem root {indirect : Bool} (s : Structured W V) (e : Env W V)
    (got : (if indirect then (s.slot i).bind Payload.deref else s.slot i) = some p) :
    readPlace (e.structured.slots s) i ⟨indirect,[]⟩ = .ok (p.value e) := by
  cases indirect with
  | false =>
    have h := Structured.live e got
    unfold readPlace
    change ((do let v ← liveAt (e.structured.slots s) i; _) >>= _) = _
    simp [h,bind,Except.bind,pure,Except.pure]
    rfl
  | true =>
    obtain ⟨v,hit,h⟩ := Option.bind_eq_some.mp got
    cases v <;> try contradiction
    cases h
    have h := Structured.live e hit
    unfold readPlace
    change ((do let v ← liveAt (e.structured.slots s) i; _) >>= _) = _
    simp [h,Payload.value,bind,Except.bind,pure,Except.pure]
    rfl

def Payload.field (i : Nat) : Payload W V → Option (Payload W V)
  | .record fields => fields.list[i]?
  | _ => none

private theorem one (got : readPlace s i path = .ok (.record vs)) (hit : vs[j]? = some x) :
    readPlace s i (path.extend [j]) = .ok x := by
  rw [readPlace_extend,got]
  conv => lhs; whnf
  simp [hit,pure,Except.pure]

def Structured.place (s : Structured W V) (i : Nat) (path : PlacePath) : Option (Payload W V) :=
  let atRoot := if path.indirect then (s.slot i).bind Payload.deref else s.slot i
  path.fieldsRev.foldr (fun j p => p.bind (Payload.field j)) atRoot

theorem Structured.project (s : Structured W V) (e : Env W V) (got : s.place i path = some p) :
    readPlace (e.structured.slots s) i path = .ok (p.value e) := by
  obtain ⟨indirect,js⟩ := path
  induction js generalizing p with
  | nil => exact root s e got
  | cons j js ih =>
    change (s.place i ⟨indirect,js⟩).bind (Payload.field j) = some p at got
    obtain ⟨v,h,field⟩ := Option.bind_eq_some.mp got
    cases v <;> try contradiction
    rename_i fields
    have base := ih h
    have hit : (fields.values e)[j]? = some (p.value e) := by
      change fields.list[j]? = some p at field
      rw [Fields.mapped,List.getElem?_map,field]; rfl
    exact one base hit

end Vive.Core.Reference.Library.Adapter
