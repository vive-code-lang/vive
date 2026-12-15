-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Tables
import Vive.Identifier.Distinct
import Vive.C.Mapped.Worker.Products
import Vive.C.Objects.Machine.Extents
import Vive.C.Objects.Group.Exits
import Vive.C.Objects.Locals.Execution

namespace Vive.C.Objects.Group
open Machine (Code Slots Vars index)
open Views.Call (Operand)

def direct (s : Scalar.Invocation) : Invocation := ⟨⟨s.symbol,s.args.map Operand.actual,s.yes,s.no⟩,none⟩

inductive Statement where
  | atom (block : Machine.Block)
  | local_ (block : Locals.Block)
  | call (site : Invocation) (handles : Bool := false)
  | product (move : Mapped.Body.ProductMove) (next : String)
  | fault
  deriving DecidableEq, Repr

abbrev Ending (c : Code) (label : String) :=
  ∃ raw, c.worker.fetch label = some raw ∧ c.signed ∧ (actions c raw).2 = minus ∧ Released c raw

def Exits (c : Code) (pc : String) : Statement → Prop
  | .fault => ∃ dst, (pc = dst ∨ c.fetch pc = some (.jump dst)) ∧ Ending c dst
  | .call site true => ∃ raw dst, c.worker.fetch pc = some raw ∧ signedCall c raw = some (site,dst) ∧ Ending c dst
  | _ => True

private def members (c : Code) (b : Machine.Block) : Option (Mapped.Body.ProductMove × String) := do
  let f ← match b with
    | .fragment f => some f
    | .assign p@(.field ..) x next | .assign p x@(.load (.outer (.field ..))) next =>
      some ⟨[],[.assign (.outer p) x],next⟩
    | _ => none
  return (← Mapped.Body.transferWith (index c.worker.vars) f,f.next)

private def decoded (c : Code) (b : Machine.Block) : Statement :=
  if let some op := Locals.Parser.integer? c b then .local_ op
  else if let some (move,next) := members c b then .product move next
  else .atom b

@[simp] private theorem decoded_jump : decoded c (.jump l) = .atom (.jump l) := rfl

private def inspect (c : Code) (pc : String) : Option {s // Exits c pc s} := do
  match read : c.worker.fetch pc with
  | none => none
  | some raw =>
    if let some op := Locals.Parser.parse c raw then return ⟨.local_ op,trivial⟩
    match hit : c.fetch pc with
    | some (.jump next) =>
      if starts : aborts c next then return ⟨.fault,next,.inr hit,abort_path starts⟩
      return ⟨.atom (.jump next),trivial⟩
    | some b => return ⟨decoded c b,by unfold decoded; split <;> first | trivial | (split <;> trivial)⟩
    | none =>
      if end_ : negative c raw then return ⟨.fault,pc,.inl rfl,raw,read,negative_path end_⟩
      match parsed : guarded c raw with
      | some site =>
        return ⟨.call site true,by
          obtain ⟨bad,exit_,guarded_,path⟩ := handler parsed
          exact ⟨raw,bad,read,guarded_,exit_,path⟩⟩
      | none =>
        if let some next := dispose c raw then return ⟨.atom (.jump next),trivial⟩
        let (site,[]) ← Views.Call.Parser.call raw | none
        return ⟨.call site,trivial⟩

def lookup (c : Code) (pc : String) := (inspect c pc).map Subtype.val

/-- Read a call-free, nonfaulting row in the same order as the group interpreter. -/
def ordinary (w : Code) (ts : Scalar.Tokens) (b : Option Machine.Block) : Option Statement :=
  match Locals.Parser.parse w ts with
  | some op => some (.local_ op)
  | none => b.map (decoded w)

theorem lookup_ordinary {w : Code} (normal : ∀ l, aborts w l = false)
    (raw : w.worker.fetch l = some ts) (hit : ordinary w ts (w.fetch l) = some op) :
    lookup w l = some op := by
  unfold lookup inspect
  split
  · simp_all
  · rename_i tokens found
    have := Option.some.inj (found.symm.trans raw)
    subst tokens
    unfold ordinary at hit
    cases local_ : Locals.Parser.parse w ts with
    | some cmd => simpa [local_] using hit
    | none =>
      simp only [local_] at hit ⊢
      split <;> simp_all

theorem lookup_missing {w : Code} (raw : w.worker.fetch l = none) : lookup w l = none := by
  unfold lookup inspect
  split <;> simp_all

/-- The actual negative branch in a signed call and the final
    return statement are both present in the parsed worker. All
    cleanup on that path terminates with the same heap. -/
theorem exits (found : lookup c pc = some stmt) : Exits c pc stmt := by
  obtain ⟨s,_,rfl⟩ := Option.map_eq_some'.mp found
  exact s.property

structure Route where
  slot : Nat
  pointer : Bool
  window : Option Views.Call.Window := none
  deriving DecidableEq, Repr

/-- Location in the original frame. A pointer to a compound
    literal refers to a distinct temporary for this invocation. -/
def parent : Operand → Scalar.Actual
  | .actual a => a
  | .copy _ p | .borrow _ p => ⟨p,false⟩
  | .child _ _ w => ⟨w.parent,false⟩

private def compatible (actual formal : Variable) : Operand → Bool
  | .actual arg => arg.pointer == formal.pointer && actual.ty == formal.ty &&
      (!arg.pointer || formal.constant || !actual.constant)
  | .copy ty _ => formal.pointer && actual.ty == formal.ty && Scalar.CType.parse? formal.ty == some ty
  | .borrow pointer _ => pointer == formal.pointer && formal.ty == "vv_bytes" && actual.ty == "vv_mutbytes"
  | .child ptr edit _ => ptr == formal.pointer &&
      (if edit then formal.ty == "vv_mutbytes" && actual.ty == "vv_mutbytes"
       else formal.ty == "vv_bytes" && (actual.ty == "vv_bytes" || actual.ty == "vv_mutbytes"))

def child : Operand → Option Views.Call.Window
  | .child _ _ w => some w
  | _ => none

/-- Passing a const `vv_bytes` or `vv_slice` preserves the caller cell. -/
def restores (v : Variable) := !(v.constant && (v.ty == "vv_slice" || v.ty == "vv_bytes"))

def bindActual (vs : Vars) (arg : Operand) (formal : Variable) : Option Route := do
  let i ← index vs (parent arg).place
  guard (compatible (← vs[i]?) formal arg)
  return ⟨i,(parent arg).pointer && restores formal,child arg⟩

theorem boundWindow {vs : Vars} (h : bindActual vs a v = some r) : r.window = child a := by
  simp [bindActual,guard,Option.bind_eq_some] at h
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  rfl

theorem bound {vs : Vars} (h : bindActual vs a v = some r) :
    ((parent a).pointer && restores v) = r.pointer ∧ index vs (parent a).place = some r.slot := by
  simp [bindActual,guard,Option.bind_eq_some] at h
  obtain ⟨i,loc,_,_,_,rfl⟩ := h
  exact ⟨rfl,loc⟩

/-- Direct references passed to a const descriptor parameter. A
    compound literal has its own cell and a value has no address. -/
def readOnly (site : Invocation) (rs : List Route) :=
  (site.args.zip rs).filterMap fun (a,r) =>
    if (parent a).pointer && !r.pointer then some r.slot else none

def writes (rs : List Route) := (rs.filter Route.pointer).map Route.slot

/-- A returned cell can be addressed only once. Read-only
    arguments may refer to the same descriptor. -/
def routes (vs formals : Vars) (site : Invocation) : Option (List Route) := do
  guard (site.args.length == formals.length)
  let rs ← (site.args.zip formals).mapM fun (a,v) => bindActual vs a v
  let dest := writes rs
  let edited := Std.HashSet.ofList dest
  guard (allDistinct dest && (readOnly site rs).all fun i => !edited.contains i)
  return rs

/-- Resolve each actual using the first declaration of its complete place.
    The separation check uses the same declarations. -/
private def prepared (vs formals : Vars) (site : Invocation) :
    {rs // rs = routes vs formals site} := by
  let slots := Analysis.Indexed.ordinals vs
  let places := Analysis.Indexed.firstPositions vs Variable.place
  have locate (p : Scalar.Place) : index vs p = places[p]? := by
    simp only [places,Analysis.Indexed.firstPositions_eq,index,Scalar.Place.index?_eq,
      List.idxOf?,List.findIdx?_map,Function.comp_def,Variable.place]
  unfold routes bindActual
  simp only [locate,slots.property]
  exact ⟨_,rfl⟩

private def readRoutes (vs formals : Vars) (site : Invocation) := (prepared vs formals site).val

@[csimp] private theorem routes_eq : routes = readRoutes := by
  funext vs formals site
  exact (prepared vs formals site).property.symm

/-- Execute both fields of the parsed literal. A zero count leaves
    the pointer at its parent, even at the upper window bound. -/
def childView (d : View) (i n : UInt64) (stride : Nat) : View :=
  ⟨d.region,if n == 0 then d.start else d.start + (i.toNat * stride).toUInt64,n⟩

def Route.pass (vs : Vars) (s : Slots) (r : Route) : Option (Option Machine.Datum) :=
  match r.window with
  | none => if r.pointer then s[r.slot]? else s[r.slot]?.join.map some
  | some w => do
    let d ← Machine.descriptor vs s w.parent
    let env := Machine.env vs s (fun _ => 0)
    let i ← env.word w.start
    let n ← env.word w.count
    return some (.descriptor (childView d i n w.stride))

def gather (vs : Vars) (s : Slots) (rs : List Route) :=
  (rs.mapM (Route.pass vs s)).map List.toArray

/-- An updated pointed-to parameter is visible again at its
    caller's physical home on either return flag. -/
def restore (s child : Slots) (rs : List Route) : Slots :=
  Array.ofFn fun i : Fin s.size =>
    match rs.zipIdx.find? (fun (r,_) => r.slot == i.val && r.pointer) with
    | some (_,j) => child[j]!.map Machine.lower
    | none => s[i]

/-- The C literal with the source pointer and count takes the
    same descriptor value through a temporary, by value or address.
    Its parameter has no writeback route to the mutable parent. -/
theorem reborrow {vs : Vars} (h : bindActual vs (.borrow pointer p) v = some r)
    (read : Machine.get vs s p = some (.descriptor d)) :
    r.pass vs s = some (some (.descriptor d)) ∧ r.pointer = false := by
  obtain ⟨ptr,idx⟩ := bound h
  change false = r.pointer at ptr
  change index vs p = some r.slot at idx
  have slot : s[r.slot]?.join = some (.descriptor d) := by simpa [Machine.get,idx] using read
  exact ⟨by simp only [Route.pass,boundWindow h,child,←ptr,Bool.false_eq_true,↓reduceIte,slot,Option.map_some'],ptr.symm⟩

end Vive.C.Objects.Group
