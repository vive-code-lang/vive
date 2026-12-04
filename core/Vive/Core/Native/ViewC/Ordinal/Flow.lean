-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Ordinal.Formula

/-! Check each edge in a single physical copy against the selected
    source instruction. The head marks the next lap. An internal
    edge can prove that its lap precedes the final failing test. -/
namespace Vive.Core.Native.ViewC.Ordinal

open Optimizer.Elision (Form Variable)

structure Mark where
  fields : Frame := []
  active : Bool := false
  deriving BEq, Repr, Inhabited

def Mark.passes (row : Mark) (l : Schedule) (e : Edge) :=
  row.active || e.applies l row.fields

def Mark.after (row : Mark) (l : Schedule) (e : Edge) (back : Bool) (out : Mark) :=
  (if back then row.passes l e && !out.active else !out.active || row.passes l e) &&
    out.fields.all fun (v,x) => e.result row.fields v == some (if back then x.next else x)

abbrev Marks := Std.HashMap Nat Mark

def closed (q : CheckedProc) (head : Nat) (members : List Nat) (l : Schedule) (rows : Marks) :=
  let first := rows.getD head {}
  (!first.active && first.fields.all (fun (v,x) => x.first == .term v)) &&
    members.all fun pc => q.code[pc]?.any fun i => (edges q.decl.slots.length i).all fun (dst,e) =>
      !members.contains dst || (rows.getD pc {}).after l e (dst == head) (rows.getD dst {})

structure Audit (q : CheckedProc) (head : Nat) (members : List Nat) (l : Schedule) where
  rows : Marks
  valid : closed q head members l rows

def Window.displacement (w : Window) (position : Lane) := (position.first.offset - w.position.first.offset).toNat

def Window.includes (w : Window) (width : Nat) (position : Lane) :=
  let displacement := w.displacement position
  displacement + width ≤ w.span.width && position == w.position.add (.constant displacement)

def matches_ (f : Frame) (a : Optimizer.Access) (w : Window) :=
  f.lookup (.size a.owner) == some ⟨w.extent,0⟩ && (read f a.index).any (w.includes a.width)

def Audit.covers {l : Schedule} (check : Audit q head members l) (pc : Nat) (a : Optimizer.Access) :=
  let row := check.rows.getD pc {}
  (row.active || l.trip.postTest) && l.windows.any (matches_ row.fields a)

private def seeds (l : Schedule) (extra : List Lane) : Frame := Id.run do
  let mut fields := []
  let put := fun (row : Frame) (f : Form) (step : Int) => match f.terms with
    | [(v,1)] => if (row.lookup v).isSome then row else (v,⟨.term v,step⟩)::row
    | _ => row
  fields := put fields l.start l.trip.step
  fields := put fields l.stop 0
  for w in l.windows do
    fields := put (put fields w.extent 0) w.base (w.span.step / w.span.scale)
  for x in extra do
    if let [(v,k)] := x.first.terms then fields := put fields (.term v) (x.step / k)
  return fields

private def change (m : Mark) (l : Schedule) (e : Edge) : Mark :=
  let vars := m.fields.map Prod.fst
  let vars := match e.assign with
    | some (dst,_) => if vars.contains (.word dst) then vars else .word dst :: vars
    | none => vars
  ⟨vars.filterMap (fun v => (e.result m.fields v).map (v,·)),m.passes l e⟩

private def meet (a b : Mark) : Mark :=
  ⟨a.fields.filter fun (v,x) => b.fields.lookup v == some x,a.active && b.active⟩

private def infer (q : CheckedProc) (head : Nat) (members : List Nat) (l : Schedule) (extra : List Lane) : Marks := Id.run do
  let mut rows := ({} : Marks).insert head ⟨seeds l extra,false⟩
  let mut queue := [head]
  while true do
    let pc::rest := queue | break
    queue := rest
    let before := rows.getD pc {}
    let some ins := q.code[pc]? | continue
    for (dst,e) in edges q.decl.slots.length ins do
      if dst == head || !members.contains dst then continue
      let incoming := change before l e
      let next := (rows[dst]?).elim incoming (meet · incoming)
      if rows[dst]? == some next then continue
      rows := rows.insert dst next
      queue := dst::queue
  return rows

def inspect? (q : CheckedProc) (head : Nat) (members : List Nat) (l : Schedule) (extra : List Lane := []) : Option (Audit q head members l) :=
  let rows := infer q head members l extra
  if ok : closed q head members l rows then some ⟨rows,ok⟩ else none

end Vive.Core.Native.ViewC.Ordinal
