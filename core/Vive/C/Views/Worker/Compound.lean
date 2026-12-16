-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Fields
import Vive.C.Scalar.Worker.Calls
import Vive.C.Views.Worker.Variables

namespace Vive.C.Views
open Scalar (Fields Place Tokens)

inductive Compound where
  | move (fields : Fields) (variant : Bool)
  | copy (dst src : Place) (target : String)
  | clean (helper : String) (arg : Place) (target : String)
  deriving Repr, DecidableEq

def Field.cell : Field → Value
  | .word x => .word x
  | .fields xs => .aggregate xs

def readField (s : Slots) (i : Nat) : Option Field := match s[i]?.join with
  | some (.word n) => some (.word n)
  | some (.aggregate xs) => some (.fields xs)
  | _ => none

def field? (vars : Vars) (p : Place) :=
  (index? vars p).filter fun i =>
    !word32 vars i && vars[i]?.any (fun v => v.mode.kind matches .word | .flag | .aggregate)

namespace Compound

def readClean (ts : Tokens) : Option (Compound × Tokens) := do
  let .name f :: .symbol "(" :: _ := ts | none
  guard (f.startsWith "drop_" || f.startsWith "vv_drop_")
  let (name,[⟨p,true⟩],.symbol ";"::rest) ← Scalar.Parser.callHead ts | none
  let (dst,tail) ← Scalar.Parser.jump rest
  return (.clean name p dst,tail)

def tagUse : Compound → Option Place
  | .copy _ (.field p "tag") _ => some p
  | .move f _ => f.tag.map fun _ => f.base
  | _ => none

def specialize (tags : List Place) : Compound → Compound
  | .move f _ => .move f (tags.contains f.base)
  | u => u

def targets : Compound → List String
  | .move f _ => f.next :: f.miss.toList
  | .copy _ _ k | .clean _ _ k => [k]

def keys (vars : Vars) (r : Fields) := r.args.mapM (field? vars)

def writes (vars : Vars) : Compound → List Nat
  | .move r _ => if r.pack then (aggregate? vars r.base).toList else (keys vars r).getD []
  | .copy dst .. => (field? vars dst).toList
  | .clean .. => []

def scatter (s : Slots) (ids : List Nat) (values : List Field) :=
  (ids.zip values).foldl (fun next (i,v) => next.set! i (some v.cell)) s

def make (tag : Option Nat) (xs : List Field) :=
  match tag with | some k => Field.word k.toUInt64 :: xs | none => xs

def take_ (r : Fields) (variant : Bool) (s : Slots) (ids : List Nat) (xs : List Field) : Option (String × Slots) := do
  if r.tag.any (fun t => xs.head? != some (.word t.toUInt64)) then return (←r.miss,s)
  else
    let vs := xs.drop (if variant then 1 else r.first)
    guard (ids.length ≤ vs.length)
    return (r.next,scatter s ids vs)

/-- Assignments between the same C type copy its active value.
    A tag read selects only the discriminant of the named variant. -/
def source (vars : Vars) (s : Slots) (p : Place) : Option Field := do
  if let some i := field? vars p then return ← readField s i
  let .field base "tag" := p | none
  let i ← aggregate? vars base
  let .aggregate (.word k :: _) ← s[i]?.join | none
  return .word k

/-- Each member extends the path from a named aggregate slot. -/
def locate (vars : Vars) : Place → List Nat → Option (Nat × List Nat)
  | .field p key,ks => do locate vars p ((← memberIndex? key)::ks)
  | p,ks => (aggregate? vars p).map (·,ks)

theorem locate_slot (hit : aggregate? vars p = some i) : locate vars p ks = some (i,ks) := by
  cases p <;> first | contradiction | simp [locate,hit]

def descend (xs : List Field) : List Nat → Option (List Field)
  | [] => some xs
  | k::ks => do
    let .fields children ← xs[k]? | none
    descend children ks

def contents (vars : Vars) (s : Slots) (p : Place) : Option (List Field) := do
  let (i,ks) ← locate vars p []
  let .aggregate xs ← s[i]?.join | none
  descend xs ks

/-- A variant stores the discriminant and only its active payload.
    The reader checks which C member starts that payload. -/
def step (vars : Vars) (s : Slots) : Compound → Option (String × Slots)
  | .copy dst src k => do
    let i ← field? vars dst
    let v ← source vars s src
    return (k,s.set! i (some v.cell))
  | .clean _ _ k => some (k,s)
  | .move r variant => do
    let ids ← keys vars r
    if r.pack then
      let base ← aggregate? vars r.base
      let xs ← ids.mapM (readField s)
      return (r.next,s.set! base (some (.aggregate (make r.tag xs))))
    else
      take_ r variant s ids (← contents vars s r.base)

def Replaced (vars : Vars) (ids : List Nat) (s t : Slots) :=
  ∀ i, t[i]? = s[i]? ∨ i ∈ ids ∧ i < vars.length ∧
    ((∃ xs, t[i]? = some (some (.aggregate xs))) ∨ (∃ n, t[i]? = some (some (.word n)) ∧ word32 vars i = false))

namespace Replaced
variable {vars : Vars} {s t : Slots} {ids : List Nat}

theorem same : Replaced vars ids s s := fun _ => .inl rfl

theorem set (mem : i ∈ ids) (room : i < vars.length)
    (shape : (∃ xs, v = .aggregate xs) ∨ (∃ x, v = .word x ∧ word32 vars i = false)) :
    Replaced vars ids s (s.set! i (some v)) := by
  intro j
  by_cases eq : i = j
  · subst j
    by_cases inside : i < s.size
    · exact .inr ⟨mem,room,by simpa [inside] using shape⟩
    left
    simp [inside, Array.getElem?_eq_none (Nat.le_of_not_gt inside)]
  · simp [eq]

end Replaced

theorem room (position : index? vars p = some i) : i < vars.length := by
  have found := named_index position
  cases hit : vars[i]? with
  | none => simp [namedAt,hit] at found
  | some _ => exact (List.getElem?_eq_some_iff.mp hit).1

private theorem stored (mem : i ∈ ids) (slot : field? vars p = some i) (x : Field) :
    Replaced vars ids s (s.set! i (some x.cell)) := by
  obtain ⟨idx,full⟩ := Option.filter_eq_some.mp slot
  refine .set mem (room idx) ?_
  cases x with
  | fields xs => exact .inl ⟨xs,rfl⟩
  | word v => exact .inr ⟨v,rfl,by simpa using (Bool.and_eq_true_iff.mp full).1⟩

theorem scattered (keys_ : ∀ i ∈ ids, ∃ p, field? vars p = some i) :
    Replaced vars ids s (scatter s ids xs) := by
  induction ids generalizing s xs with
  | nil => exact .same
  | cons i ids ih =>
    cases xs with
    | nil => exact .same
    | cons x xs =>
      obtain ⟨p,hit⟩ := keys_ i (.head _)
      have first := stored (s := s) (List.Mem.head ids) hit x
      change Replaced vars (i::ids) s (scatter (s.set! i (some x.cell)) ids xs)
      intro j
      rcases ih (s := s.set! i (some x.cell)) (xs := xs) (fun k hit => keys_ k (.tail _ hit)) j with eq | ⟨mem,rest⟩
      · simp only [eq]; exact first j
      · exact .inr ⟨.tail _ mem,rest⟩

theorem outcome (ran : step vars s u = some (l,t)) :
    l ∈ u.targets ∧ Replaced vars (writes vars u) s t := by
  cases u with
  | copy =>
    obtain ⟨i,dst,more⟩ := Option.bind_eq_some.mp ran
    obtain ⟨v,_,eq⟩ := Option.bind_eq_some.mp more
    cases eq
    exact ⟨.head _,stored (by simp [writes,dst]) dst v⟩
  | clean => cases ran; exact ⟨by simp [targets],.same⟩
  | move r tag =>
    obtain ⟨ids,keys_,res⟩ := Option.bind_eq_some.mp ran
    split at res
    · rename_i pack
      obtain ⟨i,base,more⟩ := Option.bind_eq_some.mp res
      obtain ⟨xs,_,eq⟩ := Option.bind_eq_some.mp more
      cases eq
      exact ⟨.head _,.set (by simp [writes,pack,base]) (room (Option.filter_eq_some.mp base).1) (.inl ⟨_,rfl⟩)⟩
    · rename_i pack
      obtain ⟨xs,_,read⟩ := Option.bind_eq_some.mp res
      unfold take_ at read
      split at read
      · obtain ⟨key,hit,eq⟩ := Option.bind_eq_some.mp read
        cases eq
        exact ⟨by simp [targets,hit],.same⟩
      · obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp read
        cases eq
        simp only [writes,if_neg pack,keys_,Option.getD_some]
        exact ⟨.head _,scattered (placed keys_)⟩

def rename (label : String → String) : Compound → Compound
  | .move r variant => .move {r with next := label r.next, miss := r.miss.map label} variant
  | .copy dst src k => .copy dst src (label k)
  | .clean f p next => .clean f p (label next)

theorem renamed (label : String → String) (u : Compound) :
    step vars s (rename label u) = (step vars s u).map (fun x => (label x.1,x.2)) := by
  cases u with
  | clean => rfl
  | copy => simp [rename,step,Option.map_bind,Function.comp_def]
  | move r tag =>
    cases r with
    | mk pack base first args arm miss next =>
      cases pack <;> simp [rename,step,keys,take_,Option.map_bind,Function.comp_def]
      congr 1; funext ids; congr 1; funext xs
      split <;> simp [Option.bind_map,Option.map_bind,Function.comp_def]

end Compound
end Vive.C.Views
