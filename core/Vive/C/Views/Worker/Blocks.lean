-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Syntax
import Vive.Identifier
import Vive.Core.RowWindows
import Vive.C.Views.Comparison
import Vive.C.Views.Hoisted.Model
import Vive.C.Views.Iteration.Cells
import Vive.C.Views.Lanes.Syntax
import Vive.C.Views.Mapping.Syntax
import Vive.C.Views.Packed.Memory
import Vive.C.Views.Paint.Syntax
import Vive.C.Views.Prefix.Syntax
import Vive.C.Views.Rectangle.Syntax
import Vive.C.Views.Relocate.Projection
import Vive.C.Views.Scan.Path
import Vive.C.Views.Seeking.Syntax
import Vive.C.Views.SpanCopy.Syntax
import Vive.C.Views.Tiling.Syntax
import Vive.C.Views.Worker.Calculation
import Vive.C.Views.Worker.Capacity
import Vive.C.Views.Worker.Product
import Vive.C.Views.Worker.Compound

/-! A mixed C worker contains word computations, byte transfers and
    specialized traversal blocks. `proposals` assigns staged slots and
    exposes loop labels. `step` interprets primitive blocks against the
    slots and heap. `Worker.Parser` reads emitted definitions. -/
namespace Vive.C.Views
open Scalar (Expr Place)

inductive Block where
  | seeking (p : Seeking.Plan)
  | spanCopy (p : SpanCopy.Plan)
  | lanes (p : Lanes.Plan)
  | scan (p : Scan.Plan)
  | mapping (p : Mapping.Plan)
  | affine (p : Affine.Loop)
  | rectangle (p : Rectangle.Plan)
  | fill (p : Paint.Plan)
  | counted (t : Counted.Loop)
  | tiled (s : Tiling.Strip)
  | mark (t : Hoisted.Set)
  | opening (o : Iteration.Opening)
  | increment (i : Iteration.Increment)
  | preheader (p : Preheader.Dispatch)
  | relocate (p : Relocate.Plan)
  | memmove (p : Relocate.Whole)
  | calculation (d : Calculation)
  | product (p : Product)
  | compound (t : Compound)
  | call (site : Call.Site)
  | jump (target : String)
  | borrow (dst src : Place) (target : String)
  | assign (dst : Place) (value : Expr) (target : String)
  | branch (test : Expr) (yes no : String)
  | packed (t : Packed)
  | byte (guard : Option Expr) (transfer : Transfer)
  | ret (success : Bool)
  | equal (dst left right : Place) (target : String)
  | window (w : Call.ByteWindow) (yes no : String)
  | prefixScan (p : Prefix.Plan)
  deriving DecidableEq, Repr

abbrev Worker := Scalar.Worker Block Variable

def Counted.Statement.block : Counted.Statement → Block
  | .jump l => .jump l
  | .assign p x l => .assign p x l
  | .branch c y n => .branch c y n
  | .byte cond_ t => .byte cond_ t
  | .packed t => .packed t

def Counted.Loop.proposal (t : Counted.Loop) (l : String) (b : Counted.Statement) :=
  (t.project l b).block

def uniqueLabels (w : Worker) : Bool :=
  let scope := w.blocks.flatMap fun (_,b) => match b with
    | .tiled s => s.labels
    | .counted t => (t.next :: t.rows.map Prod.fst).map (·.drop 1)
    | _ => []
  scope.isEmpty || allDistinct (scope ++ w.blocks.map Prod.fst)

def Counted.Loop.entries (t : Counted.Loop) := t.rows.map fun (l,b) => (l,t.proposal l b)

private def candidate : Block → Option Counted.Statement
  | .jump l => some (.jump l)
  | .byte g t => some (.byte g t)
  | .branch e y n => some (.branch e y n)
  | .assign d v l => some (.assign d v l)
  | _ => none

def Scan.hint (w : Worker) (p : Scan.Plan) := Scan.infer? (fun l => (w.fetch l).bind candidate) p.body

def Scan.stages (p : Scan.Plan) :=
  let steps := p.path?.elim [] fun c => (c.entries p).map (fun (l,b) => (l,b.block))
  (p.direct,p.plain.block) :: steps

/-- Reserve unnamed positions between surviving numbered locals. No
    C expression can resolve an unnamed position. Each gap accounts for
    at least one destination omitted from a parsed division. -/
def vacantHome : Variable := {name := "",mode := ⟨.word,false⟩}

def positioned (start skipped : Nat) : Vars → Option Vars
  | [] => some []
  | x::xs => do
    guard (x.name.startsWith "s")
    let index ← (x.name.drop 1).toNat?
    let gap := index - start
    guard (start ≤ index && gap ≤ skipped)
    let rest ← positioned (index+1) (skipped-gap) xs
    return List.replicate gap vacantHome ++ x::rest

def omissions (w : Worker) := w.blocks.foldl (fun n (_,b) =>
  match b with
  | .calculation (.division t) => n + t.quotient.isNone.toNat + t.remainder.isNone.toNat
  | _ => n) 0

def arrange (w : Worker) :=
  let budget := omissions w
  let locals := if budget = 0 then w.locals else (positioned w.params.length budget w.locals).getD w.locals
  {w with locals}

private def names (w : Worker) := w.blocks.filterMap fun
  | (_,Block.mark p) => some p.name
  | _ => none

abbrev declared (w : Worker) (flags : List String) :=
  flags.Nodup ∧ (∀ f ∈ flags, f ∉ w.vars.map Variable.name) ∧ names w ⊆ flags

private def bindFlag (flags : List String) : Block → Block
  | .mark p => .mark {p with slot := flags.idxOf p.name}
  | .byte check t => .byte (check.map (Hoisted.bind flags)) t
  | .packed t => .packed {t with refusal := t.refusal.map (fun (e,l) => (Hoisted.bind flags e,l))}
  | b => b

private def bindFlags (w : Worker) :=
  let xs := names w
  let blocks := if xs.isEmpty then w.blocks else w.blocks.map fun (l,b) => (l,bindFlag xs b)
  {w with blocks}

def proposals (w : Worker) : Worker :=
  let w := bindFlags (arrange w)
  let tags := Thunk.mk fun _ => w.blocks.filterMap fun (_,b) =>
    match b with | .compound t => t.tagUse | _ => none
  let base := w.blocks.map fun (l,b) => match b with
    | .compound t => (l,Block.compound (t.specialize tags.get))
    | .seeking p => (l,Block.seeking {p with head := l})
    | .scan p => (l,Block.scan {p with head := l, path? := Scan.hint w p})
    | .memmove p => (l,Block.memmove (if p.labeledFallback then p else {p with fallback := l}))
    | b => (l,b)
  let extra := base.flatMap fun (_,b) => match b with
    | .seeking p => match p.fallback with
      | .branch cond yes no => [(p.direct,Block.branch cond yes no)]
      | .jump _ => []
    | .scan p => Scan.stages p
    | .memmove p => (p.entries (fun l => (w.fetch l).bind candidate) w.blocks.length).map (fun (l,b) => (l,b.block))
    | .counted t => t.entries
    | .tiled s => s.loop.entries
    | _ => []
  {w with blocks := base ++ extra}

structure Frame where
  label : String
  slots : Slots
  heap : Heap

inductive Status where
  | running (f : Frame)
  | returned (ok : Bool) (slots : Slots) (heap : Heap)
  | undefined

def enabled (get : Scalar.Lookup) (guard : Option Expr) := match guard with
  | none => some true
  | some e => test get e

def access (vars : Vars) (guard : Option Expr) (t : Transfer) (s : Slots) (m : Heap) : Option Frame := do
  let get := lookup vars s
  unless ← enabled get guard do return ⟨← t.failure,s,m⟩
  let i ← value get t.index
  match t.action with
  | .load dst =>
    let view ← getView vars s t.view
    let b ← view.load? m i
    return ⟨t.success,← putWord vars s dst b.toUInt64,m⟩
  | .store val =>
    let view ← getView vars s t.view true
    let byte := (← value get val).toUInt8
    return ⟨t.success,s,← view.store? m i byte⟩

def Packed.apply (t : Packed) (profile : ByteIO.Host) (vars : Vars) (s : Slots) (m : Heap)
    (offset : UInt64) (arg : Option UInt64) : Option Frame := do
  match t.action with
  | .load dst =>
    let view ← getView vars s t.view
    let n ← Packed.load profile view m offset t.displacement t.layout
    return ⟨t.success,← putWord vars s dst (n <<< t.shift.toUInt64),m⟩
  | .store _ =>
    let view ← getView vars s t.view true
    return ⟨t.success,s,← Packed.store profile view m offset t.displacement t.layout (← arg)⟩

def packed (profile : ByteIO.Host) (vars : Vars) (s : Slots) (m : Heap) (t : Packed) : Option Frame := do
  let get := lookup vars s
  let offset ← value get t.index
  let arg ← t.arg get offset
  match ← Packed.failure t.refusal (Packed.locals get offset arg) with
  | some label => return ⟨label,s,m⟩
  | none => t.apply profile vars s m offset arg

def Call.Cut.offset? (w : Call.Cut) (get : Scalar.Lookup) (len count : UInt64) : Option (Option UInt64) := do
  if let some g := w.series? then
    return Core.ByteRanges.RowWindows.offset? len (← value get w.origin) count
      (← value get g.pitch) (← value get g.rows) (← value get g.index)
  if count > len then return none
  let first ← value get w.origin
  return if first > len - count then none else some first

def Call.ByteWindow.child? (w : Call.ByteWindow) (vars : Vars) (s : Slots) (m : Heap) : Option (Option Descriptor) := do
  let d ← getView vars s w.parent
  let some cut := w.bounds? | return some d
  let count ← value (lookup vars s) cut.count
  let some offset ← cut.offset? (lookup vars s) d.len count | return none
  return some (← d.child? m offset count)

def Numeric.form : Block → Option Floating.Fragment
  | .assign dst e next => some ⟨none,dst,.integer e,next⟩
  | .calculation (.guarded g) => some ⟨some (g.condition,g.refusal),g.dst,.integer g.expr,g.finish⟩
  | .calculation (.numeric f) => some f
  | _ => none

def Block.eval (vars : Vars) (s : Slots) (m : Heap) (b : Block) (host : ByteIO.Host := Packed.portable) : Option Status := do
  match b with
  | .seeking _ | .prefixScan _ | .spanCopy _ | .lanes _ | .scan _ | .mapping _ | .affine _ | .rectangle _ | .fill _ | .preheader _ | .opening _ | .mark _ | .increment _ | .relocate _ | .memmove _ | .call _ | .tiled _ | .counted _ | .product _ | .calculation _ => none
  | .ret ok => return .returned ok s m
  | .jump l => return .running ⟨l,s,m⟩
  | .compound t =>
    let (loc,next) ← t.step vars s
    return .running ⟨loc,next,m⟩
  | .borrow dst src l => return .running ⟨l,← capture vars s dst src,m⟩
  | .window w yes no =>
    match ← w.child? vars s m with
    | none => return .running ⟨no,s,m⟩
    | some child =>
      let i ← view? vars w.dst
      return .running ⟨yes,s.set! i (some (.view child)),m⟩
  | .equal p left right l =>
    let same ← equalBytes m (← getView vars s left) (← getView vars s right)
    return .running ⟨l,← putWord vars s p (if same then 1 else 0),m⟩
  | .assign p e l =>
    let n ← value (lookup vars s) e
    return .running ⟨l,← putWord vars s p n,m⟩
  | .branch e y n =>
    let ok ← test (lookup vars s) e
    return .running ⟨if ok then y else n,s,m⟩
  | .packed t => return .running (← Views.packed host vars s m t)
  | .byte guard t => return .running (← access vars guard t s m)

def step (w : Worker) (current : Frame) (host : ByteIO.Host := Packed.portable) : Status :=
  ((w.fetch current.label).bind (fun b => Block.eval w.vars current.slots current.heap b host)).getD .undefined

def run (w : Worker) (fuel : Nat) (f : Frame) : Status := match fuel with
  | 0 => .running f
  | n+1 => match step w f with
    | .running next => run w n next
    | result => result

def initial (w : Worker) (args : Slots) (heap : Heap) : Frame :=
  ⟨w.entry,inherit args ++ Array.replicate w.locals.length none,heap⟩

end Vive.C.Views
