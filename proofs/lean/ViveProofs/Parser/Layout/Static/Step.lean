-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Copies

/-! Expose the successful step at a cursor separately from the
    remainder of the walk. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical.Static (walk scope Directive Region Level area choose)

open Vive.Surface.Frame.Logical.Static (Expanded expand expandWithQueries walkWithQueries enclose)
open Vive.Surface.Frame (rowTemplate bindRow)

theorem start (codes path ts) :
    expand codes path ts = if ts.any (·.text == "static") then walk codes path ts 0 [] #[] else .ok ts := by
  unfold expand
  rw [Vive.Surface.Frame.Logical.Static.expandWithQueries.eq_1]
  split <;> rfl

private def record (codes : Frame.Family.Scope) (path : String) (p : Pattern) (acc : Expanded) (row : Array String × Nat) :
    Except String Expanded := do
  let bound := bindRow p.names row.1 p.shift (rowTemplate p.source)
  let nested ← expandWithQueries (codes.withRow p.names row.1) path (bound.push p.marker)
  let tokens := enclose acc.tokens p.anchor p.splice nested.tokens (p.outer codes) row.2
  return ({acc with tokens} : Expanded).merge nested.queries

private theorem record_tokens (codes path p acc row) :
    Expanded.tokens <$> record codes path p acc row = copy codes path p acc.tokens row := by
  unfold copy expand record
  dsimp only
  cases expandWithQueries (codes.withRow p.names row.1) path ((bindRow p.names row.1 p.shift (rowTemplate p.source)).push p.marker) <;> rfl

private theorem many (codes path p) (rows : List (Array String × Nat)) (acc : Expanded) :
    Expanded.tokens <$> rows.foldlM (record codes path p) acc = rows.foldlM (copy codes path p) acc.tokens := by
  induction rows generalizing acc with
  | nil => rfl
  | cons row rest ih =>
    rw [List.foldlM_cons,List.foldlM_cons,←record_tokens]
    cases record codes path p acc row with
    | ok w => exact ih w
    | error _ => rfl

private theorem rows (codes path p) (xs : Array (Array String × Nat)) (acc : Expanded) :
    Expanded.tokens <$> xs.foldlM (record codes path p) acc = xs.foldlM (copy codes path p) acc.tokens := by
  simpa only [←Array.foldlM_toList] using many codes path p xs.toList acc

private theorem follow (steps : Except String Expanded) (k : Array Token → Except String Expanded) :
    Expanded.tokens <$> (do
      let w ← steps
      if w.queries.isEmpty then k w.tokens else do
        let body ← k w.tokens
        return body.merge w.queries) =
    ((Expanded.tokens <$> steps) >>= fun ts => Expanded.tokens <$> k ts) := by
  cases steps with
  | error _ => rfl
  | ok x =>
    change Expanded.tokens <$> (if x.queries.isEmpty then k x.tokens else k x.tokens >>= fun r => pure (r.merge x.queries)) = Expanded.tokens <$> k x.tokens
    split <;> cases k x.tokens <;> rfl

private theorem project_bind (x : Except String α) (k : α → Except String Expanded) :
    Expanded.tokens <$> (x >>= k) = (x >>= fun a => Expanded.tokens <$> k a) := by
  cases x <;> rfl

theorem choose_iff : choose path head i levels test = .ok b ↔ Choice head i levels test b := by
  cases test <;> simp [choose,Choice,otherwise_iff,Option.bind_eq_some]

def resume (codes : Frame.Family.Scope) (path : String) (ts : Array Token) (i : Nat) (levels : List Level)
    (acc : Array Token) (first : Nat) (body : Region) : Directive → Except String (Array Token)
  | .condition test => do
    let enabled ← choose path ts[i]! i levels test
    walk codes path ts (if enabled then first else body.stop) (child ts i levels body test) acc
  | .family f => do
    let next ← f.rows.zipIdx.foldlM (copy codes path (pattern ts i levels f first body)) acc
    walk codes path ts body.stop (scope i levels) next

private def ordinary (ts : Array Token) (i : Nat) :=
  ts[i]!.text != "static" || !(["for","expand","if","let"].contains (Frame.FamilyDirective.operation ts i) || Frame.Logical.Static.alternative ts i)

private theorem ordinary_iff : ordinary ts i ↔ ¬At ts i := by
  by_cases key : ts[i]!.text = "static" <;>
    simp [ordinary,Frame.Logical.Static.alternative,At,key,and_assoc,-Bool.not_and]

private theorem unpack (codes path ts i levels acc) :
    walk codes path ts i levels acc =
      if ts.size ≤ i+1 then .ok (acc.push ts.back!)
      else if ordinary ts i then (do
        let row ← Frame.Logical.Static.Elements.row codes path (copiedRow ts i levels)
        walk codes path ts (rowEnd ts i) (scope i levels) (acc ++ row.tokens))
      else (do
        let (kind,first) ← Frame.Logical.Static.read codes path ts i
        let body ← area path ts i first
        resume codes path ts i levels acc first body kind) := by
  unfold walk ordinary
  rw [Vive.Surface.Frame.Logical.Static.walkWithQueries.eq_1]
  simp only [pure_bind]
  split <;> try rfl
  split
  · rw [project_bind]
    congr 1
    funext row
    exact follow (.ok row) (fun part => walkWithQueries codes path ts (rowEnd ts i) (scope i levels) (acc ++ part))
  rw [project_bind]
  congr 1
  funext pair
  rcases pair with ⟨kind,first⟩
  rw [project_bind]
  congr 1
  funext body
  cases kind with
  | condition test =>
    rw [project_bind]
    congr 1
    funext enabled
    exact follow (.ok ⟨acc,Frame.Logical.Static.observations codes.codes ts i first⟩)
      (walkWithQueries codes path ts (if enabled then first else body.stop) (child ts i levels body test))
  | family f =>
    let p := pattern ts i levels f first body
    let init : Expanded := ⟨acc,Frame.Logical.Static.observations codes.codes ts i first⟩
    let k := walkWithQueries codes path ts body.stop (scope i levels)
    change Expanded.tokens <$> (do
      let w ← f.rows.zipIdx.foldlM (record codes path p) init
      if w.queries.isEmpty then k w.tokens else do
        let result ← k w.tokens
        return result.merge w.queries) = (f.rows.zipIdx.foldlM (copy codes path p) acc >>= fun a => Expanded.tokens <$> k a)
    rw [follow,rows]

theorem finish (stop : ts.size ≤ i+1) :
    walk codes path ts i levels acc = .ok (acc.push ts.back!) := by rw [unpack,if_pos stop]

theorem plain (live : i+1 < ts.size) (no : ¬At ts i) :
    walk codes path ts i levels acc = (do
      let row ← Frame.Logical.Static.Elements.row codes path (copiedRow ts i levels)
      walk codes path ts (rowEnd ts i) (scope i levels) (acc ++ row.tokens)) := by
  rw [unpack,if_neg (Nat.not_le.mpr live),if_pos (ordinary_iff.mpr no)]

theorem command (live : i+1 < ts.size) (at_ : At ts i) :
    walk codes path ts i levels acc = (do
      let (kind,first) ← Frame.Logical.Static.read codes path ts i
      let body ← area path ts i first
      resume codes path ts i levels acc first body kind) := by
  have cmd : ¬ordinary ts i := fun yes => ordinary_iff.mp yes at_
  rw [unpack,if_neg (Nat.not_le.mpr live),if_neg cmd]

theorem perform (live : i+1 < ts.size) (at_ : At ts i) :
    walk codes path ts i levels acc = .ok out ↔
      ∃ kind first body, Selected codes path ts i kind first body ∧ resume codes path ts i levels acc first body kind = .ok out := by
  rw [command live at_,bind_result]
  constructor
  · rintro ⟨⟨kind,first⟩,head,tail⟩
    obtain ⟨body,area,more⟩ := (bind_result _ _).mp tail
    exact ⟨_,_,_,⟨live,at_,header_iff.mp head,area_iff.mp area⟩,more⟩
  · rintro ⟨kind,first,body,s,more⟩
    exact ⟨(kind,first),header_iff.mpr s.header,(bind_result _ _).mpr ⟨body,area_iff.mpr s.interval,more⟩⟩

theorem Selected.resume (h : Selected codes path ts i kind first body)
    (start : resume codes path ts i levels acc first body kind = .ok out) :
    walk codes path ts i levels acc = .ok out :=
  (perform h.live h.directive).mpr ⟨kind,first,body,h,start⟩

end ViveProofs.Parser.Layout.Static
