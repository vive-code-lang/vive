-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Bulk.Worker

namespace Vive.C.Objects.Bulk
open Machine (Code Block)
open Scalar (Place Expr)
open Core.Native

private def seek (c : Code) (l : String) : Nat → Option {b // Reaches c b l}
  | 0 => none
  | fuel+1 => match hit : c.fetch l with
    | none => none
    | some (.jump next) => do
      let b ← seek c next fuel
      return ⟨b.val, .jump hit b.property⟩
    | some b => some ⟨b, .here hit⟩

private def expect (b : {x // Reaches c x l}) (wanted : Block) :
    Option (PLift (Reaches c wanted l)) :=
  if eq : b.val = wanted then some ⟨eq ▸ b.property⟩ else none

private def follow (c : Code) (l : String) (wanted : Block) :=
  (seek c l c.blocks.length).bind (expect · wanted)

private abbrev direct (p : Place) := ¬ (p matches .field ..)

/-- Check the actual C read, write and increment found by following jumps.
    The storage and non-aliasing conditions use the indices of actual frame slots. -/
private def certify (c : Code) (g : Gate) (shape : Core.ObjectShape) (limit tmp : Place)
    (start store inc back failRead failWrite : String) (cursor bound temp src dst : Nat)
    (read : {b // Reaches c b start}) (write : {b // Reaches c b store})
    (increment : {b // Reaches c b inc}) : Option (Cycle c g) := do
  let wrote ← expect write (.object (.write tmp ⟨⟨g.dst,load g.index⟩,failWrite⟩
    g.width (ObjectC.stage shape) (ObjectC.block shape).moves inc))
  let advanced ← expect increment (.assign g.index (.binary .add (load g.index) (.literal .u64 1)) back)
  let again ← follow c back (g.branch start)
  let done ← follow c g.finish (.ret true)
  [ObjectC.LoadMode.whole,.fields,.scalars].findSome? fun mode => do
    let loaded ← expect read (.object (.read tmp ⟨⟨g.src,load g.index⟩,failRead⟩
      g.width (ObjectC.copies mode shape) (ObjectC.block shape).checks store))
    let vs := c.worker.vars
    if valid : (ObjectC.Printable shape ∧ shape.bytePlain ∧ shape.layout.size = g.width) ∧
        (0 < g.width ∧ Machine.index vs g.index = some cursor ∧ Machine.index vs limit = some bound) ∧
        (Machine.index vs tmp = some temp ∧ Machine.index vs g.src = some src ∧ Machine.index vs g.dst = some dst) ∧
        (direct g.index ∧ direct limit ∧ direct tmp) ∧
        (g.limit = load limit ∧ Machine.numeric vs g.index = some .u64 ∧ Machine.numeric vs limit = some .u64) ∧
        (Machine.numeric vs tmp = (ObjectC.stage shape).map Machine.ctype ∧
          (cursor ≠ temp ∧ cursor ≠ bound ∧ cursor ≠ src ∧ cursor ≠ dst ∧
           temp ≠ bound ∧ temp ≠ src ∧ temp ≠ dst) ∧ c.worker.params.length ≤ temp) ∧
        c.fetch g.header = some (g.branch start) then
      return by
        rcases valid with ⟨⟨printable,plain,width⟩,⟨positive,iHome,lHome⟩,⟨tHome,sHome,dHome⟩,
          ⟨indexDirect,limitDirect,tempDirect⟩,⟨limitEq,iWord,lWord⟩,⟨tKind,fresh,privateTmp⟩,first⟩
        exact {
          limit,tmp,cursor,bound,temp,src,dst,start,store,inc,back,failRead,failWrite,
          shape,mode,printable,plain,width,positive,indexDirect,limitDirect,tempDirect,limitEq,
          iHome,lHome,tHome,sHome,dHome,iWord,lWord,tKind,fresh,privateTmp,first,
          read := loaded.down,write := wrote.down,advance := advanced.down,again := again.down,done := done.down}
    else none

def readCycle (c : Code) (g : Gate) (given : Nat → Option Core.ObjectShape) : Option (Cycle c g) := do
  let .load (.outer limit) := g.limit | none
  let some (.branch _ start _) := c.fetch g.header | none
  let read ← seek c start c.blocks.length
  let .object (.read tmp a _ _ _ store) := read.val | none
  let write ← seek c store c.blocks.length
  let .object (.write _ b _ ty _ inc) := write.val | none
  let temp ← Machine.index c.worker.vars tmp
  let shape ← match ty with
    | some (.integer r) => some (Core.ObjectShape.scalar (.integer (.full r)))
    | _ => given temp
  let increment ← seek c inc c.blocks.length
  let .assign _ _ back := increment.val | none
  certify c g shape limit tmp start store inc back a.failure b.failure
    (← Machine.index c.worker.vars g.index) (← Machine.index c.worker.vars limit)
    temp (← Machine.index c.worker.vars g.src)
    (← Machine.index c.worker.vars g.dst) read write increment

private def site (l next : String) (hot cold : Option Block) : Option (PLift (Site l next hot cold)) := do
  if e : hot = cold then return ⟨e ▸ .same _⟩
  match hot with
  | some (.jump j) =>
    if h : j = l ∧ cold = some (.jump next) then return ⟨by rw [h.1,h.2]; exact .jump⟩ else none
  | some (.assign p e j) =>
    if h : j = l ∧ cold = some (.assign p e next) then
      return ⟨by rw [h.1,h.2]; exact .assign ..⟩
    else none
  | _ => none

/-- Compare ordered label tables in one pass, skipping inserted hot labels.
    Each matching row certifies both lookups, even for a repeated label. -/
def rows (skip : String → Bool) (R : Option α → Option β → Prop) (empty : R none none)
    (check : ∀ x y, Option (PLift (R (some x) (some y)))) :
    (h : List (String × α)) → (c : List (String × β)) →
    Option (PLift (∀ l, skip l = false → R (h.lookup l) (c.lookup l)))
  | [],[] => some ⟨fun _ _ => empty⟩
  | [],_::_ => none
  | (key,hot)::hs, cs => do
    if bypass : skip key then
      let tail ← rows skip R empty check hs cs
      return ⟨by
        intro l keep
        have different : (l == key) = false := by
          apply beq_eq_false_iff_ne.mpr
          intro eq
          simp [eq,bypass] at keep
        simpa [List.lookup,different] using tail.down l keep⟩
    else
      match cs with
      | [] => none
      | (other,cold)::rest =>
        if same : other = key then
          let here ← check hot cold
          let tail ← rows skip R empty check hs rest
          return ⟨by
            intro l keep
            simp only [List.lookup,same]
            cases l == key
            · exact tail.down l keep
            · exact here.down⟩
        else none

private def sites (h c : Code) (label header : String) :
    Option (PLift (∀ l, l ≠ label → Site label header (h.fetch l) (c.fetch l))) := do
  let pair ← rows (· == label)
    (fun hot cold : Option (Option Block) => Site label header hot.join cold.join)
    (.same _) (site label header) h.blocks c.blocks
  return ⟨fun l ne => pair.down l (by simp [ne])⟩

def inspect (h c : Code) (shape : Nat → Option Core.ObjectShape := fun _ => none) : Except String (Pair h c) := do
  match parsed : readGate h.worker with
  | none => throw "expected a single copy preheader"
  | some (label,gate) =>
    if frame : h.signed = c.signed ∧ h.worker.params = c.worker.params ∧ h.worker.locals = c.worker.locals ∧
        h.worker.entry = c.worker.entry ∧ c.fetch label = none ∧ h.fetch label = none then
      let some points := sites h c label gate.header | throw "mismatched copy workers"
      let some cycle := readCycle c gate shape | throw "unrecognized element copy"
      let some done := follow h gate.finish (.ret true) | throw "nonterminal element copy"
      let ⟨signed,params,locals,entry,cold,absent⟩ := frame
      return ⟨label,gate,parsed,signed,params,locals,entry,cold,absent,points.down,cycle,done.down⟩
    else throw "incompatible copy frames"

end Vive.C.Objects.Bulk
