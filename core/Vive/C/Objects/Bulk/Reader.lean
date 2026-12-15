-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Bulk.Tables

namespace Vive.C.Objects.Bulk
open Machine (Code Block)
open Scalar (Place Expr)
open Core.Native

private def seek (rows : Statements c) (l : String) : Nat → Option {b // Reaches c b l}
  | 0 => none
  | fuel+1 => match hit : rows.val.lookup l with
    | none => none
    | some (.atom (.jump next)) => do
      let b ← seek rows next fuel
      return ⟨b.val, .jump ((rows.property l).trans hit) b.property⟩
    | some b => some ⟨b, .here ((rows.property l).trans hit)⟩

private def expect (b : {x // Reaches c x l}) (wanted : Group.Statement) :
    Option (PLift (Reaches c wanted l)) :=
  if eq : b.val = wanted then some ⟨eq ▸ b.property⟩ else none

private def follow (rows : Statements c) (l : String) (wanted : Group.Statement) :=
  (seek rows l c.blocks.length).bind (expect · wanted)

private abbrev direct (p : Place) := ¬ (p matches .field ..)

private def readLimit (vars : Machine.Vars) : (e : Expr) → Option {b // Limit vars e b}
  | .literal .u64 n =>
    if same : (n.toNat.toUInt64.toNat : Int) = n then
      some ⟨.lit n.toNat.toUInt64,by simpa only [same] using Limit.literal (vars := vars) n.toNat.toUInt64⟩
    else none
  | .load (.outer p) =>
    match home : Machine.index vars p with
    | none => none
    | some i => if h : direct p ∧ Machine.numeric vars p = some .u64 then some ⟨.reg i,.named h.1 home h.2⟩ else none
  | _ => none

/-- The different element sources share the same ordered store and backedge. -/
private def certify (rows : Statements c) (g : Gate) (shape : Core.ObjectShape) (tmp : Place)
    (start store inc back failWrite : String) (cursor temp src dst : Nat)
    (write : {b // Reaches c b store}) (increment : {b // Reaches c b inc}) : Option (Counter c g) := do
  let wrote ← expect write (.atom (.object (.write tmp ⟨⟨g.dst,load g.index⟩,failWrite⟩
    g.width (ObjectC.stage shape) (ObjectC.block shape).moves inc)))
  let advanced ← expect increment (.atom (.assign g.index (.binary .add (load g.index) (.literal .u64 1)) back))
  let again ← follow rows back (.atom (g.branch start))
  let vs := c.worker.vars
  let ⟨bound,limit⟩ ← readLimit vs g.limit
  if valid : (ObjectC.Printable shape ∧ shape.bytePlain ∧ shape.layout.size = g.width) ∧
      (0 < g.width ∧ Machine.index vs g.index = some cursor) ∧
      (Machine.index vs tmp = some temp ∧ Machine.index vs g.src = some src ∧ Machine.index vs g.dst = some dst) ∧
      (direct g.index ∧ direct tmp) ∧
      Machine.numeric vs g.index = some .u64 ∧
      (Machine.numeric vs tmp = (ObjectC.stage shape).map Machine.ctype ∧
        (cursor ≠ temp ∧ bound ≠ .reg cursor ∧ cursor ≠ src ∧ cursor ≠ dst ∧ temp ≠ dst)) ∧
      rows.val.lookup g.header = some (.atom (g.branch start)) then
    return by
      rcases valid with ⟨⟨printable,plain,width⟩,⟨positive,iHome⟩,⟨tHome,sHome,dHome⟩,
        ⟨indexDirect,tempDirect⟩,iWord,⟨tKind,fresh⟩,first⟩
      exact {
        limit,tmp,cursor,bound,temp,src,dst,start,store,inc,back,failWrite,
        shape,printable,plain,width,positive,indexDirect,tempDirect,
        iHome,tHome,sHome,dHome,iWord,tKind,fresh,first := (rows.property _).trans first,
        write := wrote.down,advance := advanced.down,again := again.down}
  else none

private def snapshot (p : Counter c g) (ty : String) (row : {b // Reaches c b p.start}) :
    Option (PLift (p.snapshot ty)) :=
  match kind : ObjectC.stage p.shape with
  | none => do
    let hit ← expect row (.local_ (.copy p.temp ⟨p.src,false,0,ty⟩ g.width none p.store))
    return ⟨by simpa [Counter.snapshot,kind] using hit.down⟩
  | some k => do
    let .atom (.assign _ expr _) := row.val | none
    let hit ← expect row (.atom (.assign p.tmp expr p.store))
    if src : scalarSource (Machine.ctype k) expr = some g.src then
      return ⟨by simp only [Counter.snapshot,kind]; exact ⟨expr,src,hit.down⟩⟩
    else none

private def source (rows : Statements c) (p : Counter c g) : Option (Loop c g) := do
  let row ← seek rows p.start c.blocks.length
  let staged := if h : p.Staged then some (PLift.up h) else none
  match g.action with
  | .paint paint =>
    match paint.seed with
    | .literal kind seed =>
      let ready ← staged
      let .atom (.assign _ expr _) := row.val | none
      let hit ← expect row (.atom (.assign p.tmp expr p.store))
      let value ← initializer expr
      if h : g.action = .paint (p.paint (.literal kind seed)) ∧
          (Machine.ctype kind).convert value.val = (Machine.ctype kind).convert seed.val ∧ ObjectC.stage p.shape = some kind ∧
          initializer expr = some value ∧ (storedBytes kind seed).size = g.width then
        let ⟨fill,cell,shape,exprOk,size⟩ := h
        return .fixed ⟨p,ready.down,kind,seed,value,expr,fill,hit.down,shape,exprOk,cell,size⟩
      none
    | .slot ty =>
      if hit : g.action = .paint (p.paint (.slot ty)) ∧ Storage.named ty = ObjectC.stage p.shape ∧
          (ObjectC.stage p.shape = none ∨ direct g.src ∧
            Machine.numeric c.worker.vars g.src = (ObjectC.stage p.shape).map Machine.ctype) then
        let ⟨fill,valid⟩ := hit
        if same : p.temp = p.src ∧ p.start = p.store then
          return .fill ⟨p,ty,fill,valid.1,valid.2,.inl same⟩
        let ready ← staged
        let copy ← snapshot p ty row
        return .fill ⟨p,ty,fill,valid.1,valid.2,.inr ⟨ready.down,copy.down⟩⟩
      else none
  | .copy _ _ =>
    let ready ← staged
    if let .local_ (.sequence (.item ref e _ next (some no))) := row.val then
      let ty := e.element
      if valid : g.action = .copy p.tmp (some ref) ∧ Storage.named ty = ObjectC.stage p.shape ∧
          ref ≠ p.cursor ∧ p.bound ≠ .reg ref ∧ ref ≠ p.dst ∧ ref ≠ p.src ∧ ref ≠ p.temp then
        let hit ← expect row (.local_ (.sequence (.item ref ⟨⟨p.src,false,0,"vv_slice"⟩,none,g.width,ty⟩
          (load g.index) next no)))
        let copied ← follow rows next (.local_ (.copy p.temp ⟨ref,true,0,ty⟩ g.width (ObjectC.stage p.shape) p.store))
        return .slice ⟨p,ready.down,ty,ref,valid.1,next,no,valid.2.1,valid.2.2,hit.down,copied.down⟩
      else none
    let copiedValue ← if h : g.action = .copy p.tmp none then some (PLift.up h) else none
    let .atom (.object (.read _ a _ loads ..)) := row.val | none
    (ObjectC.loadModes loads).findSome? fun mode => do
      let hit ← expect row (.atom (.object (.read p.tmp ⟨⟨g.src,load g.index⟩,a.failure⟩
        g.width (ObjectC.copies mode p.shape) (ObjectC.block p.shape).checks p.store)))
      return .copy ⟨p,ready.down,copiedValue.down,a.failure,mode,hit.down⟩

private def readCycle (rows : Statements c) (g : Gate) (given : Nat → Option Core.ObjectShape) : Option (Loop c g) := do
  let some (.atom (.branch _ start _)) := rows.val.lookup g.header | none
  let read ← seek rows start c.blocks.length
  let value ← match read.val with
    | .local_ (.sequence (.item _ _ _ next _)) => (seek rows next c.blocks.length).map Subtype.val
    | value => some value
  let store ← match value with
    | .atom (.object (.write ..)) => some start
    | .atom (.assign _ _ next) | .atom (.object (.read _ _ _ _ _ next)) | .local_ (.copy _ _ _ _ next) => some next
    | _ => none
  let write ← seek rows store c.blocks.length
  let .atom (.object (.write tmp b _ ty _ inc)) := write.val | none
  let temp ← Machine.index c.worker.vars tmp
  let src ← Machine.index c.worker.vars g.src
  let element := if g.action matches .copy _ (some _) then given src else none
  let shape ← element <|> match ty with
    | some (.integer r) => some (Core.ObjectShape.scalar (.integer (.structural (.full r))))
    | _ => given temp
  let increment ← seek rows inc c.blocks.length
  let .atom (.assign _ _ back) := increment.val | none
  let counter ← certify rows g shape tmp start store inc back b.failure
    (← Machine.index c.worker.vars g.index)
    temp src
    (← Machine.index c.worker.vars g.dst) write increment
  source rows counter

def inspect (h c : Code) (shape : Nat → Option Core.ObjectShape := fun _ => none) : Except String (Transfer h c) := do
  match parsed : readGate h with
  | none => throw "expected a single transfer preheader"
  | some (label,gate) =>
    if frame : h.signed = c.signed ∧ h.worker.params = c.worker.params ∧ h.worker.locals = c.worker.locals ∧
        h.worker.entry = c.worker.entry ∧ Group.lookup c label = none then
      let some points := sites h c label gate.header | throw "mismatched transfer workers"
      let some cycle := readCycle points.val gate shape | throw "unrecognized element transfer"
      let ⟨signed,params,locals,entry,cold⟩ := frame
      let pair : Pair h c := ⟨label,gate,parsed,signed,params,locals,entry,cold,points.property.1,points.property.2⟩
      return ⟨pair,cycle⟩
    else throw "incompatible transfer frames"

end Vive.C.Objects.Bulk
