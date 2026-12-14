-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.ObjectWorkers
import Vive.C.Objects.Public.Invoke
import Vive.Core.Native.ObjectC.Machine.Packing

namespace Vive.Compiler.Rendered.ObjectExports
open Core Native.ObjectC
open C.Objects.Public (Wrapper Shape Position destinations)
open C.Objects.Declarations (Registry registry)

private def element (ty : Ty) : Option (Bool × Ty) := match ty.byteCarrier with
  | .bytes => some (false,.octet)
  | .mutbytes => some (true,.octet)
  | .slice ty => some (false,ty)
  | .view edit ty => some (edit,ty)
  | _ => none

/-- The public C element type denotes the declared Core shape at the
    certified stride and alignment. Results use their host carrier. -/
inductive Declared (reg : Registry) (rs : List Record) (s : Slot) : Shape → Prop where
  | input (value : s.live && !s.hostEdit) (decl : stage (.scalar s.ty) = some t) : Declared reg rs s (.number t)
  | output (empty : s.live = false) (decl : stage (.scalar s.ty.hostResultCarrier) = some t) : Declared reg rs s (.result t)
  | span (occupied : s.live) (view : element s.ty = some (edit,t))
      (logical : ObjectShape.ofType rs t = .ok shape) (actual : ABI.Physical reg ty shape) :
      Declared reg rs s (.span edit ty shape.layout.size shape.layout.alignment)

private def declare (reg : Registry) (rs : List Record) (s : Slot) : (p : Shape) → Option (PLift (Declared reg rs s p))
  | .number t =>
    if h : (s.live && !s.hostEdit) ∧ stage (.scalar s.ty) = some t then some ⟨.input h.1 h.2⟩ else none
  | .result t =>
    if h : s.live = false ∧ stage (.scalar s.ty.hostResultCarrier) = some t then some ⟨.output h.1 h.2⟩ else none
  | .span edit name width alignment =>
    match h : element s.ty with
    | some (mode,ty) =>
      match shape_ : ObjectShape.ofType rs ty with
      | .ok shape => do
        if ok : s.live ∧ edit = mode ∧ width = shape.layout.size ∧ alignment = shape.layout.alignment then
          let active ← ABI.physical reg name shape
          return ⟨by rw [ok.2.1,ok.2.2.1,ok.2.2.2]; exact .span ok.1 h shape_ active.down⟩
        else none
      | _ => none
    | _ => none

def Matches (reg : Registry) (rs : List Record) (d : Proc) (ps : List Shape) :=
  d.args.length = ps.length ∧ ∀ pair ∈ d.args.zip ps, Declared reg rs pair.1 pair.2

private def matchDecl (reg : Registry) (rs : List Record) (d : Proc) (ps : List Shape) :
    Option (PLift (Matches reg rs d ps)) := do
  if size : d.args.length = ps.length then
    let check (item : Slot × Shape) : Certification.Result (PLift (Declared reg rs item.1 item.2)) :=
      match declare reg rs item.1 item.2 with
      | some ok => .ok ok
      | none => .error ⟨d.name,none,"parameter type differs"⟩
    let all ← (Certification.all check (d.args.zip ps)).toOption
    return ⟨⟨size,all.down⟩⟩
  else none

def returns (q : Proc) (ctx : Native.ObjectC.Machine.Scope) (w : Wrapper) (d : Position) :=
  (q.args[d.1]?).any (q.liveOnExit true) ∧
    ctx.kind d.1 = .number (if w.flags.contains d.1 then .flag else d.2)

instance : Decidable (returns q ctx w d) := by unfold returns; infer_instance

abbrev context (c : ObjectWorkers.Certificate p l root u) :=
  c.link.image.scope

structure Entry (c : ObjectWorkers.Certificate p l root u) (symbol : String) where
  header : Wrapper
  parsed : C.Objects.Public.wrapper u symbol = some header
  invokes : header.target = l.toModule.symbol root
  modes : header.pointers = c.link.image.worker.worker.params.map C.Objects.Variable.pointer
  slices : header.slices = Machine.borrowed c.link.image.proc
  signature : Matches (registry u.declarations) p.records c.link.original.decl header.parameters
  reports : c.link.image.worker.signed → header.status = .one
  guards : C.Objects.Public.Covers header (inputBounds c.link.original.decl)
  results : ∀ d ∈ destinations header.parameters, returns c.link.image.proc.decl (context c) header d

def readEntry (c : ObjectWorkers.Certificate p l root u) (symbol : String) : Result (Entry c symbol) := do
  match parsed : C.Objects.Public.wrapper u symbol with
  | none => throw "unrecognized public object wrapper"
  | some w =>
    let some sig := matchDecl (registry u.declarations) p.records c.link.original.decl w.parameters
      | throw "public pointer type or argument position differs from the source"
    if h : w.target = l.toModule.symbol root ∧ w.pointers = c.link.image.worker.worker.params.map C.Objects.Variable.pointer ∧
        w.slices = Machine.borrowed c.link.image.proc then
      if ranges : C.Objects.Public.Covers w (inputBounds c.link.original.decl) ∧ (c.link.image.worker.signed → w.status = .one) then
        if out : ∀ d ∈ destinations w.parameters, returns c.link.image.proc.decl (context c) w d then
          return ⟨w,parsed,h.1,h.2.1,h.2.2,sig.down,ranges.2,ranges.1,out⟩
        else throw "worker result is unavailable or has the wrong staging type"
      else throw "public guards differ from the declared interval policy"
    else throw "public wrapper calls a different worker or passes different arguments"

structure Artifact (p : Checked) (l : Native.Lowering) (root symbol : String) (action : Result C.Export) where
  unit : C.Export
  emitted : action = .ok unit
  worker : ObjectWorkers.Certificate p l root unit.unit
  wrapper : Entry worker symbol

def readArtifact (p : Checked) (l : Native.Lowering) (root symbol : String) (action : Result C.Export) :
    Result (Artifact p l root symbol action) := do
  match action with
  | .error why => throw why
  | .ok out =>
    let worker ← ObjectWorkers.inspect p l root out.unit
    return ⟨out,rfl,worker,← readEntry worker symbol⟩

structure Issued (req : Request) (p : Checked) (root : String) where
  source : Checked
  selected : Objects.specialize req p root = .ok source
  callable : Native.Callable
  prepared : req.prepare source root = .ok callable
  artifact : Artifact source callable.lowering root req.symbol (req.emit p root)

def verify (req : Request) (input : Checked) (name : String) : Result (Issued req input name) :=
  match sel : Objects.specialize req input name with
  | .error why => .error why
  | .ok g =>
    match prepare : req.prepare g name with
    | .error why => .error why
    | .ok v => do return ⟨g,sel,v,prepare,← readArtifact g v.lowering name req.symbol (req.emit input name)⟩

open C.Objects.Public (Binding Pointer Arguments)
open Native.ObjectC.Machine (physical arguments)

private def binding (dst : Pointer) : Option C.Objects.Machine.Datum → Binding
  | some (.number bits) => .number bits
  | some (.descriptor d) => .input ⟨d.region,d.start⟩ d.length
  | _ => .result dst

/-- Bind live values as C inputs, split descriptors into pointer
    and count, and attach a destination to each vacant result. -/
def prepare (s : Reference.Slots) (dst : Nat → Pointer) : Arguments :=
  s.mapIdx fun i x => binding (dst i) (x.bind (physical i))

theorem invoke_prepared (s : Reference.Slots) (dst : Nat → Pointer) :
    C.Objects.Public.worker (prepare s dst) = arguments s := by
  apply Array.ext
  · simp [C.Objects.Public.worker,prepare,arguments]
  · intro i _ ok
    have : i < s.size := by simpa [arguments] using ok
    simp only [C.Objects.Public.worker,prepare,arguments,Array.getElem_map,Array.getElem_mapIdx]
    cases s[i] with
    | none => rfl
    | some x =>
      cases x <;> try rfl
      case byteView v => cases v with | mk r _ _ => cases r <;> rfl

theorem result_location {i : Nat} (hit : (prepare s dst)[i]? = some (.result ptr)) : ptr = dst i := by
  rw [prepare,Array.getElem?_mapIdx] at hit
  obtain ⟨v,_,eq⟩ := Option.map_eq_some'.mp hit
  unfold binding at eq
  split at eq <;> cases eq
  rfl

end Vive.Compiler.Rendered.ObjectExports
