-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallAccess
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Frame.OperationSyntax

/-! A call may lend several disjoint ranges of the same parent.
    Its grant worker retains the inputs and returns one child per range. -/
namespace Vive.Surface.Frame

structure Sibling.Window where
  start : String
  count : String
  term : Expr
  deriving Inhabited

def Sibling.Window.actual (w : Sibling.Window) (src : String) := s!"{src}[{w.start},{w.count}]"

private structure Sibling where
  position : Nat
  ty : Core.Ty
  window? : Option Sibling.Window

/-- A generic loan takes its access mode from the formal and its
    element type from the view or resident sequence. -/
def Sibling.carrier (actual : Option Core.Ty) : Core.Ty → Core.Ty :=
  let elem? := actual.bind fun ty => if let .view _ t := ty then some t else ty.sliceElement?
  let octets := elem? == some .octet || actual.any Core.Ty.isOctetView
  fun ty => match ty, elem? with
    | .view edit _, some elem => .view edit elem
    | ty, _ => if octets then ty.octetCarrier else ty

private def Sibling.loans (group : Array Sibling) (actual : Option Core.Ty) : List Core.Ty :=
  let adapt := Sibling.carrier actual
  group.toList.map fun w => adapt w.ty

def Sibling.key (types : List String) :=
  "windows_" ++ "_".intercalate (types.map Identifier.component)

def Sibling.frame (types : List String) : Source.Signature :=
  let ins := types.zipIdx.map fun (ty,i) =>
    Source.Field.slot {name := s!"src{i}",type := some ty,live := true}
  let outs := types.zipIdx.map fun (ty,i) =>
    Source.Field.slot {name := s!"dst{i}",type := some s!"{ty}@src{i}",live := false}
  {entry := ins ++ outs,ok := ⟨true,(List.range types.length).map fun i => s!"dst{i}"⟩,err := ⟨true,[]⟩}

def Sibling.namedCut : Expr → Bool
  | .window _ _ (.name ..) _ | .unary _ (.window _ _ (.name ..) _) => true
  | _ => false

@[inline] def Sibling.startsAtZero : Expr → Bool
  | .window _ _ (.literal _ 0) _ | .unary _ (.window _ _ (.literal _ 0) _) => true
  | _ => false

/-- Literal cuts and unrelated places fit the ordinary frame call. -/
@[specialize] def Sibling.maySplit (args : List α) (get : α → CallOperand) : CallOperand → Bool
  | .window root (.name ..) _ =>
      let n := args.countP fun a => match get a with
        | .window src .. => src == root
        | _ => false
      n ≥ 3 || (n == 2 && !args.any fun a => match get a with
        | .window src (.literal _ 0) _ => src == root
        | _ => false)
  | _ => false

private def plain : Expr → Expr
  | .unary {text := "edit", ..} e => e
  | e => e

@[specialize] private def firstWindow? {m} [Monad m] (args : Array Expr) (i : Nat)
    (selects : Expr → m Bool) : m (Option Nat) := do
  unless args.size > 1 && args.any (· matches .unary {text := "edit", ..} (.window ..)) do return none
  let mut first := none
  for j in [:args.size] do
    let term := args[j]!
    if i != j then
      unless (← selects (plain term)) do continue
    if first.isNone then first := some j
    if term matches .unary .. then return first
  return none

/-- When any cut needs to write, repeated named or literal indices
    select the resident once at the first argument. -/
def Sibling.projection? (args : Array Expr) (i : Nat) : Option Nat := Id.run do
  let value := plain args[i]!
  let .window root .. := value | return none
  unless (fieldPath root).1 matches .index .. do return none
  firstWindow? args i fun other => pure (sameWindowParent value other)

/-- The first worker to select a writable array field opens its parent.
    Later cuts can read new coordinates while borrowing that same view. -/
structure WorkerField (α : Type) where
  window : Expr
  view? : Option α := none

def WorkerField.edit? (arg : Expr) : Option (WorkerField α) := do
  let value := (namedArgument? arg).elim arg Prod.snd
  let .unary {text := "edit", ..} window@(.window parent ..) := value | none
  guard ((fieldPath parent).1 matches .index ..)
  return {window}

def WorkerField.index? (fields : Array (WorkerField α)) (arg : Expr) :=
  fields.findIdx? fun f => sameWindowParent f.window (plain arg)

structure WorkerWindows (α β : Type) where
  cuts : Std.HashMap (String × Nat) α := {}
  fields : Array (WorkerField β) := #[]

/-- The same layout spelling can denote different units in a template
    and its caller. Share a selection by storage and resolved layout. -/
@[specialize] def Sibling.packed? {m} [Monad m] (args : Array Expr) (i : Nat) (selected : Expr × Core.Ty)
    (project : Expr → m (Option (Expr × Core.Ty))) : m (Option Nat) :=
  firstWindow? args i fun other => do
    let .window root .. := other | return false
    let some (src,ty) ← project root | return false
    return ty == selected.2 && sameSelector src selected.1

private structure Cut where
  point : Expr
  left : Core.Ty
  right : Core.Ty
  position : Nat

private structure Partition where
  root : Expr
  first : Nat
  cuts : List Cut

def Sibling.bounds? (value : Expr) : Option (Expr × Expr) :=
  if let .window _ _ a n := plain value then some (a,n) else none

/-- Follow equal endpoints in address order. Keep the written role of
    each window, including empty windows at a repeated cut. -/
def Sibling.sequence? (whole : Bool) (ranges : List (Expr × Expr)) : Option (List Nat) := do
  let (first,stop) ← ranges.head?
  let zero := Expr.literalAt first.site 0
  let order := if suffix stop then ranges.zipIdx.reverse else ranges.zipIdx
  let (empty,rest) := order.partition fun ((a,n),_) =>
    (n matches .literal _ 0) || n.windowEnd?.any (same a)
  let mut pending := empty ++ rest
  let mut cursor := zero
  if !whole && !ranges.any (same zero ·.1) then
    let (lo,_) ← ranges.find? fun (lo,_) => !rest.any (fun ((a,n),_) => (after? a n).any (same lo))
    cursor := lo
  let mut positions := #[]
  for _ in ranges do
    let last := pending.tail.isEmpty
    let i ← pending.findIdx? fun ((a,n),_) => same cursor a && (if last then !whole || suffix n else !suffix n)
    let ((a,n),pos) ← pending[i]?
    pending := pending.eraseIdx i
    positions := positions.push pos
    unless last do cursor ← after? a n
  return positions.toList
where
  suffix (e : Expr) := e.windowEnd?.getD e matches .name {text := "..", ..}
  same : Expr → Expr → Bool
    | .literal _ x, .literal _ y => x == y
    | .name x, .name y => x.text == y.text
    | _, _ => false
  after? (a n : Expr) := n.windowEnd? <|> match a,n with
    | .literal _ 0, b => some b
    | .literal _ i, .literal t k => some (.literal t (i+k))
    | _, .literal _ 0 => some a
    | _, _ => none

private def Sibling.partition? (values : List Expr) (loans : List Core.Ty) (whole := true) : Option Partition := do
  guard (values.length ≥ (if whole then 3 else 2) && values.any Sibling.namedCut)
  let .window root .. := plain values.head! | none
  let (_,edit) ← (values.zip loans).find? fun (e,ty) =>
    ty.isExclusiveView && !(plain e matches .window _ _ _ (.literal _ 0))
  guard (loans.all (·.acceptsCallArg edit))
  let ranges ← values.mapM bounds?
  let first :: others ← sequence? whole ranges | none
  let mut left := loans[first]!
  let mut cuts : List Cut := []
  for pos in others do
    let right := loans[pos]!
    cuts := ⟨ranges[pos]!.1,left,right,pos⟩ :: cuts
    if right.isExclusiveView then left := right
  -- Prefix pairs and empty prefixes already fit the ordinary grant.
  guard (!(ranges[first]!.1 matches .literal _ 0) || !cuts.tail.all (·.point matches .literal _ 0))
  return ⟨root,first,cuts⟩

-- Publish each right child and split the remaining prefix.
@[specialize] private def Partition.fold {m : Type → Type} [Monad m] (p : Partition)
    (issue : Option String → Bool → Cut → m (List String)) : m (List String) := do
  let n := p.cuts.length
  let mut slots := Array.replicate (n+1) ""
  let mut prev := none
  for cut in p.cuts, i in [:n] do
    let pair ← issue prev (i+1 == n) cut
    prev := pair.head?
    slots := slots.set! cut.position pair[1]!
  return (slots.set! p.first prev.get!).toList

/-- Each grant takes its coordinates from the prepared inputs. A prefix
    starts at zero, so all its children keep their original offsets. -/
private def Sibling.grant {m : Type → Type} [Monad m] (calls : Callables)
    (group : Array Sibling) (src : String) (ty : Option Core.Ty) (required : Bool)
    (issue : List String → List String → m (List String)) : m (Option (List String)) := do
  let loans := loans group ty
  let split? : Option (Partition × Array Window) := do
    guard (group.size > 2 || !group.any fun x => x.window?.any (·.start == "0"))
    let windows ← group.mapM (·.window?)
    let values := windows.toList.map Window.term
    let plan ← partition? values loans false
    -- A writable prefix and readers sharing one cut already fit the ordinary call rule.
    guard (windows[plan.first]!.start != "0" || plan.cuts.any fun c => c.right.isExclusiveView || windows[c.position]!.start != windows[plan.first]!.count)
    return (plan,windows)
  let some (p,bounds) := split? | do
    unless required do return none
    let args := group.toList.map fun v => v.window?.elim src (·.actual src)
    some <$> issue (loans.map calls.spelling) args
  some <$> p.fold fun previous last ⟨_,left,right,j⟩ => do
    let parent := previous.getD src
    let w := bounds[j]!
    let ty := calls.spelling left
    let pair ← issue [ty,calls.spelling right] [s!"{parent}[0,{w.start}]",w.actual parent]
    let first := bounds[p.first]!
    if last && (first.start != "0" || first.count != w.start) then
      -- Check the first captured interval inside the last prefix,
      -- including any change to the shared cut between arguments.
      let own ← issue [ty] [first.actual pair.head!]
      return own ++ pair.tail
    return pair

/-- Positions keep the input roles of distinct workers separate. Ordinary
    calls that can check their own windows only need multi-stage grants. -/
@[specialize] def Callables.lend {m : Type → Type} [Monad m] (calls : Callables)
    (slots : List (Source.Formal × String)) (window? : Nat → Source.Formal → Option Sibling.Window)
    (required : Bool) (typeOf : String → m (Option String))
    (issue : List String → List String → m (List String))
    (single : Source.Formal → String → String → String → m String) : m (Array String) := do
  let mut places := (slots.map Prod.snd).toArray
  let pending := slots.zipIdx.filterMap fun ((f,src),i) =>
    (window? i f).map fun w => (i,f,src,w)
  if pending.isEmpty then return places
  let mut groups : Std.HashMap String (Array (Nat × Source.Formal)) :=
    Std.HashMap.ofList (pending.map fun (_,_,src,_) => (src,#[]))
  for ((f,src),i) in slots.zipIdx do groups := groups.modify src (·.push (i,f))
  for (i,f,src,w) in pending do
    if let some members := groups[src]? then
      groups := groups.erase src
      let group := if members.size < 2 then #[] else
        members.filterMap fun (j,arg) => do
          let ty ← (arg.type.bind calls.storageType?).filter Core.Ty.isWindow
          return Sibling.mk j ty (window? j arg)
      if group.size ≥ 2 && group.any (·.ty.isExclusiveView) then
        let ty := (← typeOf src).bind calls.storageType?
        if let some children ← Sibling.grant calls group src ty required issue then
          for v in group, dst in children do places := places.set! v.position dst
    if required && places[i]! == src then
      places := places.set! i (← single f src w.start w.count)
  return places

abbrev Extents := Std.HashMap String Sibling.Window

abbrev WorkerFrame := String × List (Source.Formal × String)

/-- A declared frame includes the lexical captures after the visible roles. -/
inductive WorkerOperands where
  | declared (frame : WorkerFrame) (windows : Extents) (markers : List (Option String) := [])
  | raw (words : List String)

def WorkerOperands.slots : WorkerOperands → List (Source.Formal × String)
  | .declared frame _ _ => frame.2
  | .raw _ => []

def WorkerOperands.windows : WorkerOperands → Extents
  | .declared _ windows _ => windows
  | .raw _ => {}

private def WorkerOperands.words (worker : WorkerOperands) (places : List String) :=
  match worker with
  | .declared frame _ markers => workerCut frame.1 (restoreMarkers markers places)
  | .raw words => words

def WorkerOperands.joined (left right : WorkerOperands) (places : Array String) :=
  let size := left.slots.length
  left.words (places.extract 0 size).toList ++ "|" :: right.words (places.extract size places.size).toList

private def Callables.viewInputs (calls : Callables) (caller : Source.Signature) : Std.HashSet String := Id.run do
  let mut shared := {}
  let mut types : Std.HashMap String Bool := {}
  for field in caller.entry do
    let .slot f := field | continue
    let ty := f.type.getD "word"
    unless f.live && ty != "word" do continue
    let view := types[ty]?.getD ((calls.storageType? ty).any Core.Ty.isSharedView)
    types := types.insertIfNew ty view
    if view then shared := shared.insert f.name
  return shared

/-- Ordinary calls can insert whole storage loans before the call.
    Joined workers must receive those slots before dispatch. Core already
    captures each reader of an incoming shared view. -/
private def Callables.workerLoan? (calls : Callables) (joined : Bool)
    (f : Source.Formal) (ty actual : String) (again : Bool) : Option (String × Option String) := do
  let t ← calls.storageType? ty
  if again && (t matches .ref _) then return (actual,none)
  guard (t.isSharedView || (t matches .slice _))
  if joined && actual != ty &&
      (calls.storageType? actual).any (fun a => a.referent matches .array .. | .buf _ | .compact _) then
    let (op,loan) ← calls.argumentWindow? actual f
    return (loan,some op)
  guard (again && (joined || !t.isSharedView))
  return (((calls.window? actual false).map Prod.snd).getD ty,none)

def Callables.workerReaders {m : Type → Type} [Monad m] (calls : Callables)
    (slots : List (Source.Formal × String)) (places : Array String) (caller? : Option Source.Signature)
    (typeOf : String → m (Option String)) (lend : String → String → Option String → m String) :
    m (Array String) := do
  go slots 0 (.mk fun _ => caller?.elim {} calls.viewInputs) {} places
where
  go (rows : List (Source.Formal × String)) (i : Nat) (captured : Thunk (Std.HashSet String)) (seen : Std.HashSet String)
      (args : Array String) : m (Array String) := do
    let (f,_) :: rest := rows | return args
    let x := args[i]!
    let ty := f.type.getD "word"
    if !f.live || f.mode == .edit || ty == "word" || captured.get.contains x then
      go rest (i+1) captured seen args
    else
      let (again,seen) := seen.containsThenInsert x
      if again || caller?.isSome then
        let actual := (← typeOf x).getD ty
        if again || actual != ty then
          if let some (loan,op) := calls.workerLoan? caller?.isSome f ty actual again then
            return ← go rest (i+1) captured seen (args.set! i (← lend x loan op))
      go rest (i+1) captured seen args

/-- Repeated parents need a common grant when a sibling can write. -/
def Sibling.results? {m : Type → Type} [Monad m] (calls : Callables)
    (placeType : String → m (Option String)) (valueType : Expr → m String)
    (grant : Site → List String → List Expr → Option (List String) → m (List String))
    (assign : Site → Option String → String → m String)
    (dst : Option (List String)) (values : List Expr) : m (Option (List String)) := do
  let _ :: _ :: _ := values | return none
  if dst.isNone && !values.any (· matches .unary ..) then return none
  let windows := values.map plain
  let some roots := windows.mapM (fun e => windows.findIdx? (sameWindowParent e)) | return none
  if roots.Nodup then return none
  let types ← match dst with
    | some names => names.mapM placeType
    | none => values.mapM fun e => some <$> valueType e
  let loans := types.mapM fun name => match name.bind calls.storageType? with
    | some (.slice elem) => if dst.isNone then some (Core.Ty.view false elem) else none
    | ty => ty.filter Core.Ty.isWindow
  let grouped (ts : List Core.Ty) := (ts.zip roots).any fun (ty,src) => ty.isExclusiveView && roots.count src > 1
  let some loans := loans.filter grouped | return none
  let site := values.head!.site
  let plan := if roots.tail.all (· == roots.head!) then partition? values loans else none
  let some p := plan | do
    let args := values.zipWith (fun e ty =>
      if ty.isExclusiveView && (e matches .window ..) then Expr.unary (e.site.token "edit") e else e) loans
    some <$> grant site (loans.map calls.spelling) args dst
  -- Only published children use the requested layout. An intermediate
  -- prefix counts the original parent's cells at the next cut.
  let packed? ← if loans.any (·.packedFormat?.isSome) then do
      pure ((calls.storageType? (← valueType p.root)).bind Core.Ty.packedFormat?)
    else pure none
  let ordered ← p.fold fun previous last ⟨cut,left,right,_⟩ => do
    let left := if last then left else packed?.elim left.byteCarrier (.packedBytes left.isExclusiveView ·)
    let source := previous.elim p.root (fun slot => .name (site.token slot))
    let half (ty : Core.Ty) (a b : Expr) :=
      let arg := Expr.window source site a b
      if ty.isExclusiveView then Expr.unary (site.token "edit") arg else arg
    let end_ := Expr.windowEnd (site.token "..") (.name (site.token ".."))
    grant site [calls.spelling left,calls.spelling right]
      [half left (.literalAt site 0) cut, half right cut end_] none
  let some names := dst | return some ordered
  some <$> (names.zip ordered).mapM (fun (dest,src) => assign site (some dest) src)

def Sibling.callable (origin : Source.Line) (types : List String) : Callable :=
  {modulePath := none, origin, typeParams := [],frame := Sibling.frame types}

end Vive.Surface.Frame
