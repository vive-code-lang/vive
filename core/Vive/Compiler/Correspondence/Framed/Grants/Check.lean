-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Path
import Vive.Compiler.Correspondence.Framed.Grants.Siblings

/-! Identify how each granted argument is supplied in the actual
    call. A lexical descriptor may pass directly. A borrowed one
    has a checked route from its named storage and field path. -/
namespace Vive.Compiler.Correspondence.Framed.Grants
open Core

def windowRoute (src dst size : Nat) : Route := ⟨⟨src,{},src⟩,dst,.window size⟩

inductive Carrier (g : Checked) (q : CheckedProc) (actuals : List Nat) (slot : Nat) (path : Core.PlacePath) (dst operand : Nat) : Option Method → Prop where
  | bridge (size raw : Nat) (bare : path = {}) (first : (windowRoute slot raw size).Valid g q operand)
      (last : (windowRoute raw dst size).Valid g q operand) : Carrier g q actuals slot path dst operand (some (.window size))
  | sibling (b : Siblings.Call) (bare : path = {}) (parent : b.parent = slot) (child : b.dst = dst)
      (valid : b.Valid g q actuals) : Carrier g q actuals slot path dst operand b.method?
  | same (held : slot = dst) (root : path = {}) : Carrier g q actuals slot path dst operand none
  | issued (r : Route) (held : r.slot = slot) (root : r.path = path) (borrowed : r.target = dst)
      (flow : r.Valid g q operand) (closed : Sealed r g q operand) : Carrier g q actuals slot path dst operand (some r.method)

@[inline] private def source? : Instr → Option (Nat × Nat × Method)
  | .step (.lend i h n t) .. => some (i,h,.elements n t)
  | .step (.host (.shareBytes i h)) .. => some (i,h,.shared)
  | .step (.object (.view i h a n v)) .. =>
    if ok : v.byElement then some (i,h,.view a n ⟨v,ok⟩) else none
  | .step (.openSpan i h a n) .. => some (i,h,.span a n)
  | .step (.openSlice i h a n) .. => some (i,h,.slice a n)
  | .step (.openWindow ⟨i,h,a,n,none⟩) .. => some (i,h,.bytes a n)
  | .step (.object (.reborrow i h)) .. => some (i,h,.whole)
  | _ => none

private def candidate (g : Checked) (q : CheckedProc) (actuals : List Nat) (slot : Nat) (path : Core.PlacePath)
    (dst operand holder : Nat) (method : Option Method) (worker? : Option Siblings.Call := none) :
    Option (PLift (Carrier g q actuals slot path dst operand method)) := do
  if let some worker := worker? then
    let b := {worker with parent := slot}
    if ok : path = {} ∧ b.dst = dst ∧ b.method? = method then
      let checked ← b.check g q actuals
      return ⟨ok.2.2 ▸ .sibling b ok.1 rfl ok.2.1 checked.down⟩
    none
  let issue (m : Method) : Option (PLift (Carrier g q actuals slot path dst operand (some m))) := do
    let r : Route := ⟨⟨slot,path,holder⟩,dst,m⟩
    let ok ← r.check g q operand
    let ends ← r.seal g q operand
    return ⟨.issued r rfl rfl rfl ok.down ends.down⟩
  match method with
  | none => none
  | some (.bytes (.lit 0) (.reg n)) =>
    if holder == slot then issue (.window n)
    else if bare : path = {} then do
      let first ← (windowRoute slot holder n).check g q operand
      let last ← (windowRoute holder dst n).check g q operand
      return ⟨.bridge n holder bare first.down last.down⟩
    else none
  | some m => issue m

/-- A subrange of inline elements has two descriptors. The full loan
    remains available until the call returns, while its clipped child
    is the actual operand. A direct grant uses the same slot for both. -/
def typedProjection (g : Checked) (q : CheckedProc) (owner full : Nat) (path : Core.PlacePath)
    (method view : Option Method) : Bool :=
  match view with
  | none => true
  | some (.view ..) | some (.bytes ..) =>
    let source := if path == {} then some (Check.slotAt q.decl owner).ty
      else ((Typing.env g q.decl default).project owner path).map Ty.ref
    let target := (Check.slotAt q.decl full).ty
    source.any fun ty => match method with
      | some .shared => ty.sharesOctets target
      | some (.bytes (.lit 0) (.reg _)) =>
        (view matches some (.bytes ..)) && target.isByteView && target.acceptsByteWindow ty.byteCarrier
      | some (.elements n t) => decide (ty.elementLoan? target g.records = some (n,t))
      | _ => false
  | _ => false

structure Supply (uses : Nat → Prop) (g : Checked) (q : CheckedProc) (actuals : List Nat) (slot : Nat) (path : Core.PlacePath) (dst : Nat) where
  full : Nat
  method : Option Method
  projection : Option Method
  owner : Carrier g q actuals slot path full dst method ∨
    ∃ holder m, m.encoding? = none ∧ method = some m ∧ (Route.mk ⟨slot,path,holder⟩ full m).Selected g q uses
  cut : Carrier g q actuals full {} dst dst projection
  shape : typedProjection g q slot full path method projection

def Supply.access (x : Supply uses g q actuals slot path dst) := x.projection <|> x.method
def Supply.receiver (x : Supply uses g q actuals slot path dst) := if x.projection.isSome then x.full else slot

private def Supply.direct {m : Option Method} (h : Carrier g q actuals slot path dst dst m) : Supply uses g q actuals slot path dst :=
  ⟨dst,m,none,.inl h,.same rfl rfl,rfl⟩

private def supply (sites : Indexed.Sites p q) (label : Nat) (actuals : List Nat)
    (slot : Nat) (path : Core.PlacePath) (dst : Nat) :
    Option (Supply (Frame.Order.Reached p q label) p.graph q actuals slot path dst) :=
  let g := p.graph
  if same : slot = dst ∧ path = {} then some (Supply.direct (.same same.1 same.2))
  else q.code.findSome? fun ins => do
    let worker? := Siblings.Call.candidate? g q dst ins
    let opened := (source? ins).filter (·.1 == dst)
    let full ← opened.map (·.2.1) <|> worker?.map (·.parent)
    -- A typed octet prefix of a byte grant still measures its cuts in bytes.
    let route (src : Nat) :=
      let loan := worker?.map fun w =>
        if (Check.slotAt q.decl src).ty.isByteView && (Check.slotAt q.decl dst).ty.isOctetView then
          {w with layout := none} else w
      (opened.map (·.2.2) <|> loan.bind (·.method?),loan)
    let (method,direct?) := route slot
    if let some proof := candidate g q actuals slot path dst dst full method direct? then
      return Supply.direct proof.down
    -- Another arm may open the same descriptor from different storage.
    -- Check every physical call reached by this source invocation.
    if let some m := method then
      let r : Route := ⟨⟨slot,path,full⟩,dst,m⟩
      if h : (m matches .whole | .slice ..) ∧ dst < q.decl.slots.length then
        have plain : m.encoding? = none := by
          have := h.1
          cases m <;> first | rfl | contradiction
        let pcs := sites.pcs.lookup label
        let ready ← ((r.flow g q dst).checkAt g q pcs.contains "missing selected loan").toOption
        have selected : r.Selected g q (Frame.Order.Reached p q label) :=
          ⟨h.2, fun pc state seen at_ =>
            ready.down pc state seen (List.contains_iff_mem.mpr ((sites.pcs.reached label pc).mpr at_))⟩
        return ⟨dst,some m,none,.inr ⟨full,m,plain,rfl,selected⟩,.same rfl rfl,rfl⟩
    unless method matches some (.view ..) | some (.bytes ..) | none do none
    q.code.findSome? fun loan => do
      let (base,holder,initial) ← source? loan
      unless base == full || worker?.isSome do none
      let (method,worker?) := route base
      if shape : typedProjection g q slot base path (some initial) method then
        let owner ← candidate g q actuals slot path base dst holder (some initial)
        let cut ← candidate g q actuals base {} dst dst full method worker?
        return ⟨base,some initial,method,.inl owner.down,cut.down,shape⟩
      none

/-- A view opens the requested interval. A slice lends its whole
    visible extent read-only before any call-site cut. -/
def scopedLoan (g : Checked) (q : CheckedProc) (slot dst : Nat)
    (mode : Option Method) (want : Option Bounds) : Bool :=
  match mode with
  | some (.view _ _ opening) =>
    want.isSome && decide ((ObjectShape.opening g.records (Check.slotAt q.decl slot).ty
      (Check.slotAt q.decl dst).ty).toOption = some opening.val)
  | some (.elements .slice t) =>
    (Check.slotAt q.decl slot).ty == .slice t && (Check.slotAt q.decl dst).ty == .view false t
  | _ => true

def Supply.scoped (x : Supply uses g q actuals slot path dst) (want : Option Bounds) :=
  scopedLoan g q x.receiver dst x.access want &&
    (x.projection.isNone || scopedLoan g q slot x.full x.method none)

def clipStride (p : Checked) (q : CheckedProc) (descriptor : Nat) (clip : Option Bounds) :=
  if clip.isSome then Check.projectionStride p.records (Check.slotAt q.decl descriptor).ty else .ok 1

structure Bound (plan : InvocationPlan) (inv : Invocation) (p : Frame.Order.Program) (q : CheckedProc) (e : Surface.Expr) (x : NamedInput) where
  slot : Nat
  path : Core.PlacePath
  pos : Nat
  descriptor : Nat
  supply : Supply (Frame.Order.Reached p q inv.pc) p.graph q inv.args slot path descriptor
  window : Option Bounds
  indexed : CarrierOf plan.arguments.scope e x p q inv.pc slot path
  suitable : Suitable inv
  literal : MatchesLiteral q e slot path
  named : (receiver p.script plan.arguments.scope e x).lexical p plan.arguments.scope e
  origin : Addressed p e (receiver p.script plan.arguments.scope e x).name slot path
  opened : (receiver p.script plan.arguments.scope e x).projected p q plan.arguments.scope e x slot supply.full supply.method
  actual : inv.Argument plan.signature x.formal pos descriptor
  request : Extent p q inv.pc ((receiver p.script plan.arguments.scope e x).cutStride q slot supply.full) (interval? e x) window
  scope : supply.scoped window
  stride : Nat
  units : clipStride p.graph q descriptor (callBounds? x supply.access window) = .ok stride
  form : inv.windows.filter (·.position == pos) = ((callBounds? x supply.access window).map (·.window pos stride)).toList
  coordinates : ∀ pc, Frame.Order.Reached p q inv.pc pc → sameBounds (Frame.Homes.known q pc) (localCut x supply.access) window

abbrev Bound.method (x : Bound plan inv p q e input) := x.supply.access

def bind (plan : InvocationPlan) (inv : Invocation) (sites : Indexed.Sites p q)
    (positions : inv.Positions plan.signature) (e : Surface.Expr) (x : NamedInput) (request : Grant) : Result (Bound plan inv p q e x) := do
  let root := receiver p.script plan.arguments.scope e x
  let ⟨⟨slot,path⟩,source⟩ ← locate p e root.name
  let nested ← Grants.source plan.arguments.scope e x request sites inv.pc slot path
  let ⟨(pos,dst),hit⟩ ← positions.get x.formal
  let some issued := supply sites inv.pc inv.args slot path dst | throw s!"missing carrier of '{x.actual}' at {dst}"
  let method := issued.access
  let ⟨window,req⟩ ← extent sites.checks inv.pc (root.cutStride q slot issued.full) (interval? e x) request
  if scope : issued.scoped window ∧ root.projected p q plan.arguments.scope e x slot issued.full issued.method then
    let clip := callBounds? x method window
    match units : clipStride p.graph q dst clip with
    | .error why => throw why
    | .ok stride =>
      if form : Suitable inv ∧ MatchesLiteral q e slot path ∧ root.lexical p plan.arguments.scope e ∧
          inv.windows.filter (·.position == pos) = (clip.map (·.window pos stride)).toList then
        let ⟨suitable,literal,named,formed⟩ := form
        let cut := localCut x method
        let match_ ← sites.each inv.pc (fun pc => sameBounds (Frame.Homes.known q pc) cut window) fun pc =>
          if h : sameBounds (sites.homes pc) cut window then .ok ⟨by rwa [sites.known] at h⟩
          else .error s!"different opening coordinates for '{x.formal}'"
        return ⟨slot,path,pos,dst,issued,window,nested.down,suitable,literal,named,source,scope.2,
          hit,req,scope.1,stride,units,formed,match_.down⟩
  throw s!"different grant to '{x.formal}'"

abbrev Needed (x : Surface.Expr × NamedInput) := x.2.grant?.isSome = true ∨ (range? x.1).isSome = true

def Granted (plan : InvocationPlan) (inv : Invocation) (p : Frame.Order.Program) (q : CheckedProc) (x : Surface.Expr × NamedInput) :=
  Needed x → Nonempty (Bound plan inv p q x.1 x.2)

private def input (plan : InvocationPlan) (inv : Invocation) (sites : Indexed.Sites p q)
    (positions : inv.Positions plan.signature) (x : Surface.Expr × NamedInput) : Result (PLift (Granted plan inv p q x)) := do
  match h : x.2.grant? with
  | none =>
    if seen : (range? x.1).isNone then
      return ⟨by simp [Granted,Needed,h,Option.isNone_iff_eq_none.mp seen]⟩
    throw "missing grant for a window operand"
  | some w =>
    let ok ← bind plan inv sites positions _ _ w
    return ⟨fun _ => ⟨ok⟩⟩

abbrev All (plan : InvocationPlan) (inv : Invocation) (p : Frame.Order.Program) (q : CheckedProc) :=
  ∀ pair ∈ plan.arguments.expanded.zip plan.arguments.inputs, Granted plan inv p q pair

def check (plan : InvocationPlan) (inv : Invocation) (sites : Indexed.Sites p q)
    (positions : inv.Positions plan.signature) : Result (PLift (All plan inv p q)) := do
  let checked ← Certification.all (input plan inv sites positions) (plan.arguments.expanded.zip plan.arguments.inputs).reverse
  return ⟨by simpa [All] using checked.down⟩

end Vive.Compiler.Correspondence.Framed.Grants
