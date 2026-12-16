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

def starts (l : Schedule) (v : Variable) (x : Lane) :=
  x.first == .term v || l.pins.any fun (key,w) => key == v && x.first == .literal w.toNat

/-- A folded selection can leave a dead jump among the physical labels.
    Require a mark at entry and at every in-region successor of a marked row. -/
def closed (q : CheckedProc) (head : Nat) (members : List Nat) (l : Schedule) (rows : Marks) :=
  (rows[head]?.any fun first => !first.active && first.fields.all (fun (v,x) => starts l v x)) &&
    members.all fun pc => rows[pc]?.all fun row =>
      q.code[pc]?.any fun i => (edges q.decl.slots.length i).all fun (dst,e) =>
        !members.contains dst || rows[dst]?.any (row.after l e (dst == head))

structure Audit (q : CheckedProc) (head : Nat) (members : List Nat) (l : Schedule) where
  rows : Marks
  valid : closed q head members l rows

/-- Compare private word expressions modulo 2⁶⁴.
    Window bounds still use the guard's mathematical position. -/
def Lane.wrapped (x : Lane) : Lane :=
  let terms := x.first.terms.map fun (v,k) => (v,k % 2^64)
  ⟨⟨x.first.offset % 2^64,terms⟩,x.step % 2^64⟩

def Window.displacement (w : Window) (position : Lane) :=
  ((position.first.offset - w.position.first.offset) % 2^64).toNat

def Window.includes (w : Window) (width : Nat) (position : Lane) :=
  let displacement := w.displacement position
  displacement + width ≤ w.span.width && position.wrapped == (w.position.add (.constant displacement)).wrapped

/-- A packed input may reuse the guard for a wider cell of the same
    view. The strides suggest a ratio. Check the entire affine identity,
    including the offsets and all entry values. -/
def Window.boundsOffset (w : Window) (z : Lane) :=
  let p := w.position
  let a : Int := z.step.natAbs
  let b : Int := p.step.natAbs
  p == z || (0 < a && a < b && p.scale a == z.scale b)

def matches_ (f : Frame) (a : Optimizer.Access) (w : Window) (earlier := false) :=
  f.lookup (.size a.owner) == some ⟨w.extent,0⟩ && (read f a.index).any fun z =>
    w.includes a.width z || (earlier && a.width ≤ w.span.width && w.boundsOffset z)

def Audit.covers {l : Schedule} (check : Audit q head members l) (pc : Nat) (a : Optimizer.Access) (earlier := false) :=
  let row := check.rows.getD pc {}
  (row.active || l.trip.postTest) && l.windows.any (matches_ row.fields a · earlier)

private def seeds (l : Schedule) (extra : List Lane) : Frame := Id.run do
  -- Keep an invariant named if a cached expression refers to its entry value.
  let mut fields := l.pins.map fun (v,w) =>
    let named := extra.any fun x => x.step == 0 && x.first.terms.any (·.1 == v)
    (v, if named then ⟨.term v,0⟩ else Lane.constant w.toNat)
  let put := fun (row : Frame) (f : Form) (step : Int) => match f.terms with
    | [(v,1)] => if (row.lookup v).isSome then row else (v,⟨.term v,step⟩)::row
    | _ => row
  fields := put fields l.start l.trip.step
  fields := put fields l.stop 0
  for w in l.windows do
    fields := put (put fields w.extent 0) w.base (w.span.step / w.span.scale)
  for x in extra do
    if let [(v,k)] := x.first.terms then fields := put fields (.term v) (x.step / k)
  for x in extra do
    for (v,_) in x.first.terms do fields := put fields (.term v) 0
  return fields

private def change (m : Mark) (l : Schedule) (e : Edge) : Mark :=
  let vars := m.fields.map Prod.fst
  let vars := match e.assign with
    | some (dst,_) => if vars.contains (.word dst) then vars else .word dst :: vars
    | none => vars
  ⟨vars.filterMap (fun v => (e.result m.fields v).map (v,·)),m.passes l e⟩

private def meet (a b : Mark) : Mark :=
  ⟨a.fields.filter fun (v,x) => b.fields.lookup v == some x,a.active && b.active⟩

private def infer (q : CheckedProc) (head : Nat) (members : List Nat) (l : Schedule) (fields : Frame) : Marks := Id.run do
  let mut rows := ({} : Marks).insert head ⟨fields,false⟩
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

private def inputs (l : Schedule) (extra : List Lane) :=
  let terms := [l.start,l.stop] ++ l.windows.flatMap (fun w => [w.extent,w.base]) ++ extra.map Lane.first
  (terms.flatMap (fun f => f.terms.map Prod.fst)).eraseDups

private def backs (q : CheckedProc) (head : Nat) (members : List Nat) :=
  members.flatMap fun pc =>
    (q.code[pc]?).toList.flatMap fun ins =>
      (edges q.decl.slots.length ins).filterMap fun (dst,e) => if dst = head then some (pc,e) else none

/-- Use the source update on a return edge to propose the signed
    change of a captured input over a complete lap. All return
    edges must reproduce the proposed value in the final audit. -/
private def increments (fields : List Variable) (back : Nat × Edge) (first : Marks) : Frame :=
  let row := first.getD back.1 {}
  fields.filterMap fun v => do
    let f ← back.2.result row.fields v
    guard (f.first.terms == [(v,1)])
    return (v,⟨.term v,f.first.offset⟩)

private def genuine (back : List (Nat × Edge)) (rows : Marks) (field : Variable × Lane) :=
  back.all fun (pc,e) => e.result (rows.getD pc {}).fields field.1 == some field.2.next

private def recover (q : CheckedProc) (head : Nat) (members : List Nat) (l : Schedule) (extra : List Lane) : Option (Audit q head members l) := do
  let back := backs q head members
  let edge ← back.head?
  let vars := inputs l extra
  let init := infer q head members l (vars.map fun v => (v,⟨.term v,0⟩))
  let mut fields := increments vars edge init
  while true do
    let rows := infer q head members l fields
    let valid := fields.filter (genuine back rows)
    if valid.length = fields.length then
      if h : closed q head members l rows then return ⟨rows,h⟩
      break
    fields := valid
  none

def inspect? (q : CheckedProc) (head : Nat) (members : List Nat) (l : Schedule) (extra : List Lane := []) : Option (Audit q head members l) :=
  let rows := infer q head members l (seeds l extra)
  if ok : closed q head members l rows then some ⟨rows,ok⟩ else recover q head members l extra

end Vive.Core.Native.ViewC.Ordinal
