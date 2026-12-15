-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.ObjectWorkers
import Vive.C.Objects.Public.Invoke
import Vive.Core.Native.ObjectC.Machine.Packing

namespace Vive.Compiler.Rendered.ObjectExports
open Core Native.ObjectC
open C.Objects.Public (Wrapper Shape Position destinations)
open C.Objects.Declarations (Registry registry)

private def slices (q : CheckedProc) :=
  q.decl.args.zipIdx.filterMap fun (slot,i) => if slot.ty matches .slice .. then some i else none

private def element (ty : Ty) : Option (Bool × Ty) := match ty.byteCarrier with
  | .bytes => some (false,.octet)
  | .mutbytes => some (true,.octet)
  | .slice ty | .ref ty => some (false,ty)
  | .view edit ty => some (edit,ty)
  | _ => none

private def region (input : Ty) (edit : Bool) (name : String) (shape : ObjectShape) : Shape :=
  if input matches .ref .. then .reference name shape.layout.size shape.layout.alignment
  else .span edit name shape.layout.size shape.layout.alignment

/-- The public C element type denotes the declared Core shape at the
    certified stride and alignment. Results use their host carrier. -/
inductive Declared (reg : Registry) (rs : List Record) (s : Slot) : Shape → Prop where
  | input (value : s.live && !s.hostEdit) (decl : stage (.scalar s.ty) = some t) : Declared reg rs s (.number t)
  | output (empty : s.live = false) (decl : stage (.scalar s.ty.hostResultCarrier) = some t) : Declared reg rs s (.result t)
  | area (occupied : s.live) (view : element s.ty = some (edit,t))
      (logical : ObjectShape.ofType rs t = .ok shape) (actual : ABI.Physical reg ty shape) :
      Declared reg rs s (region s.ty edit ty shape)

private def area (reg : Registry) (rs : List Record) (s : Slot) (raw : Shape) (name : String) :
    Option (PLift (Declared reg rs s raw)) :=
  match h : element s.ty with
  | some (mode,ty) =>
    match shape_ : ObjectShape.ofType rs ty with
    | .ok shape => do
      if ok : s.live ∧ raw = region s.ty mode name shape then
        let active ← ABI.physical reg name shape
        return ⟨ok.2.symm ▸ Declared.area ok.1 h shape_ active.down⟩
      else none
    | _ => none
  | _ => none

private def declare (reg : Registry) (rs : List Record) (s : Slot) : (p : Shape) → Option (PLift (Declared reg rs s p))
  | .number t =>
    if h : (s.live && !s.hostEdit) ∧ stage (.scalar s.ty) = some t then some ⟨.input h.1 h.2⟩ else none
  | .result t =>
    if h : s.live = false ∧ stage (.scalar s.ty.hostResultCarrier) = some t then some ⟨.output h.1 h.2⟩ else none
  | .span edit name w a => area reg rs s (.span edit name w a) name
  | .reference name w a => area reg rs s (.reference name w a) name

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
  slices : header.slices = ObjectExports.slices c.link.image.proc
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
        w.slices = ObjectExports.slices c.link.image.proc then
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

abbrev Issued req p root := Objects.IssuedCallable Artifact req p root

def verify := Objects.verifyCallable readArtifact

open C.Objects.Public (Binding Pointer Arguments)
open Native.ObjectC.Machine (physical arguments)

private def binding (dst : Pointer) (i : Nat) : Option Reference.Value → Binding
  | some (.record xs) => (xs.mapM Reference.ObjectCodec.raw?).elim (.result dst) .words
  | x => match x.bind (physical i) with
    | some (.number bits) => .number bits
    | some (.descriptor d) => .input ⟨d.region,d.start⟩ d.length
    | _ => .result dst

/-- Bind live values as C inputs, split descriptors into pointer
    and count, and attach a destination to each vacant result. -/
def prepare (s : Reference.Slots) (dst : Nat → Pointer) : Arguments :=
  s.mapIdx fun i x => binding (dst i) i x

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
      case record xs =>
        simp only [binding,Option.some_bind,physical]
        cases xs.mapM Reference.ObjectCodec.raw? <;> rfl

open C.Objects.Public in
/-- An immutable reference has no count parameter. Its geometry check
    is precisely the C alignment test, and its extent is one object. -/
theorem referenceGate (slot : s[i]? = some (some (.reference v))) (at_ : param ps i = .reference ty width align)
    (size : 0 < width) (fits : width < 2^64) (positive : 0 < align) :
    amount ps (prepare s dst) i = width ∧
      (checked ps (prepare s dst) base i ↔ (base i).toNat % align = 0) := by
  have item : (prepare s dst)[i]? = some (.input ⟨i,0⟩ 1) := by simp [prepare,slot,binding,physical]
  have value : (prepare s dst)[i]! = .input ⟨i,0⟩ 1 := by rw [getElem!_def,item]
  have eligible_ : eligible ps i := by simp [eligible,at_,Shape.input,Shape.stride,Shape.align,size,positive]
  rw [checked_iff eligible_]
  simp [safe,amount,at_,Shape.input,Shape.stride,Shape.align,fits,address,value,Binding.count,Binding.pointer,Pointer.address]

theorem result_location {i : Nat} (hit : (prepare s dst)[i]? = some (.result ptr)) : ptr = dst i := by
  rw [prepare,Array.getElem?_mapIdx] at hit
  obtain ⟨v,_,eq⟩ := Option.map_eq_some'.mp hit
  unfold binding at eq
  split at eq
  · unfold Option.elim at eq
    split at eq <;> cases eq
    rfl
  · split at eq <;> cases eq
    rfl

end Vive.Compiler.Rendered.ObjectExports
