-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Motion.Plan

namespace Vive.C.Objects.Motion
open Scalar.Motion (Need Memo)
open Machine (Vars)

inductive Matches (p : Plan) (vs : Vars) (l : String) : Block → Group.Statement → Prop where
  | same (idle : p = ordinary) : Matches p vs l (.plain b) b
  | finish : Matches p vs l (.plain (.atom (.ret flag))) (.atom (.ret flag))
  | jump (kept : (p.need l).covers (p.need dst)) :
      Matches p vs l (.plain (.atom (.jump dst))) (.atom (.jump (p.label dst)))
  | branch (kept : ∀ dst ∈ [y,n], (p.need l).covers (p.need dst)) :
      Matches p vs l (.plain (.atom (.branch e y n))) (.atom (.branch e (p.label y) (p.label n)))
  | call (refusal : (p.need l).covers (p.need site.refusal)) (kept : ∀ flag, Lends vs site (p.need l) (p.need (site.exit flag))) :
      Matches p vs l (.plain (.call site)) (.call (p.call site))
  | assign (kept : Assigns vs dst expr (p.need l) (p.need next)) :
      Matches p vs l (.plain (.atom (.assign dst expr next))) (.atom (.assign dst expr (p.label next)))
  | reuse (m : Memo) (have_ : m ∈ (p.need l).saved) (kept : Assigns vs dst m.expr (p.need l) (p.need next)) :
      Matches p vs l (.load dst m.key next) (.atom (.assign dst m.expr (p.label next)))

def project (p : Plan) (vs : Vars) (l : String) : (hot : Block) → Option {old // Matches p vs l hot old}
  | .plain (.atom (.ret _)) => some ⟨_,.finish⟩
  | .plain (.atom (.jump dst)) =>
    if h : (p.need l).covers (p.need dst) then some ⟨_,.jump h⟩ else none
  | .plain (.atom (.branch _ y n)) =>
    if h : ∀ dst ∈ [y,n], (p.need l).covers (p.need dst) then some ⟨_,.branch h⟩ else none
  | .plain (.call site false) =>
    if h : (p.need l).covers (p.need site.refusal) ∧ ∀ flag, Lends vs site (p.need l) (p.need (site.exit flag)) then
      some ⟨_,.call h.1 h.2⟩ else none
  | .plain (.atom (.assign dst e next)) =>
    if h : Assigns vs dst e (p.need l) (p.need next) then some ⟨_,.assign h⟩ else none
  | .load dst key next =>
    match found : (p.need l).saved.find? (·.key == key) with
    | none => none
    | some m =>
      if h : Assigns vs dst m.expr (p.need l) (p.need next) then
        have id : m.key = key := by simpa using List.find?_some found
        some ⟨.atom (.assign dst m.expr (p.label next)),id ▸ Matches.reuse m (List.mem_of_find?_eq_some found) h⟩
      else none
  | _ => none

private def checkMatch (p : Plan) (vs : Vars) (l : String) (hot : Block) (cold : Group.Statement) : Option (PLift (Matches p vs l hot cold)) := do
  let ⟨out,ok⟩ ← project p vs l hot
  if h : out = cold then return ⟨h ▸ ok⟩
  none

inductive Prior (p : Plan) (l : String) : Block → String → Prop where
  | skip (cover : (p.need l).covers (p.need next)) : Prior p l (.plain (.atom (.jump next))) next
  | capture (m : Memo) (known : Remembers m (p.need l) (p.need next)) : Prior p l (.save m.key m.expr next) next

private def advance (p : Plan) (l : String) : (b : Block) → Option {next // Prior p l b next}
  | .plain (.atom (.jump next)) =>
    if h : (p.need l).covers (p.need next) then some ⟨next,.skip h⟩ else none
  | .save key expr next => do
    let m : Memo := ⟨key,expr,(← Scalar.Motion.Formula.read expr).down⟩
    if h : Remembers m (p.need l) (p.need next) then return ⟨next,.capture m h⟩
    none
  | _ => none

inductive Point (p : Plan) (h : Body) (l : String) : Option Block → Option Group.Statement → Prop where
  | absent : Point p h l none none
  | direct (ok : Matches p h.code.worker.vars l b c) : Point p h l (some b) (some c)
  | prepare (prior : Prior p l b next) (same : p.label next = p.label l)
      (follow : h.fetch next = some raw) (ok : Matches p h.code.worker.vars next raw c) :
      Point p h l (some b) (some c)

def checkPoint (p : Plan) (h : Body) (l : String) (b : Block) (c : Group.Statement) :
    Option (PLift (Point p h l (some b) (some c))) := do
  if let some ok := checkMatch p h.code.worker.vars l b c then return ⟨.direct ok.down⟩
  let ⟨next,prior⟩ ← advance p l b
  if eq : p.label next = p.label l then
    match hit : h.fetch next with
    | some raw => return ⟨.prepare prior eq hit (← checkMatch p h.code.worker.vars next raw c).down⟩
    | none => none
  else none

end Vive.C.Objects.Motion
