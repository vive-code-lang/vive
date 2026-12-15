-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallAccess
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Frame.InputEdits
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
private def Sibling.loans (group : Array Sibling) (actual : Option Core.Ty) : List Core.Ty :=
  let elem? := actual.bind fun ty => if let .view _ t := ty then some t else ty.sliceElement?
  let octets := elem? == some .octet || actual.any Core.Ty.isOctetView
  group.toList.map fun w => match w.ty, elem? with
    | .view edit _, some elem => .view edit elem
    | ty, _ => if octets then ty.octetCarrier else ty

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

/-- A window can share any prefix of its indexed path, even when the
    final members are in different arrays of the same resident. -/
private def ancestors (e member : Expr) (rest : List (Expr × Expr) := []) : List (Expr × Expr) :=
  match e with
  | .field p _ => ancestors p member rest
  | .index p .. => ancestors p p ((e,member)::rest)
  | _ => rest

private def selects (target : Expr) : Expr → Bool
  | e@(.field p _) | e@(.index p ..) => sameSelector target e || selects target p
  | _ => false

structure Sibling.Row where
  parents : List (Expr × Expr)
  leaf : Expr
  edits : List Expr
  pin : Bool
  grouped : Bool
  changes : String → Bool := fun _ => true

/-- A word already held in a temporary, or untouched by later arguments,
    needs no copy. Unresolved calls can edit any named place. -/
def Sibling.Row.after (row : Row) (edits : InputEdits) (i : Nat) : Row :=
  {row with changes := fun place => edits.contains none || edits.changesAfter i place}

/-- A packed layout name is resolved in the operand’s lexical scope. -/
@[specialize] private def packedPeer {m} [Monad m] (selected : Expr × Core.Ty)
    (w : Expr) (project : Expr → m (Option (Expr × Core.Ty))) : m Bool := do
  let .window root .. := w | return false
  return (← project root).any fun (src,ty) => ty == selected.2 && sameSelector src selected.1

structure Sibling.Rows where
  indices : List (Expr × String) := []
  arrays : List (Expr × String) := []

private def prior (e : Expr) (xs : List (Expr × String)) :=
  (xs.find? (sameSelector e ·.1)).map Prod.snd

/-- Open each shared ancestor at its first use. Retain a selected
    subscript across effects when a peer writes in that row. -/
@[specialize] def Sibling.Row.lend {m} [Monad m] (row : Row) (held : Rows) (write : Bool)
    (index : Nat → m String) (copy : String → m String) (open_ : Nat → Option String → String → Bool → m String) :
    m (String × Rows) := do
  let written := fun key => row.edits.any (selects key)
  let sub (held : Rows) (e : Expr) (j : Nat) := do
    if let some pos := prior e held.indices then return (pos,held)
    let src ← index j
    unless row.pin && (e matches .index _ _ (.name ..)) && written e do return (src,held)
    let pos ← if row.changes src then copy src else pure src
    return (pos,{held with indices := (e,pos)::held.indices})
  let mut parent? := none
  let mut saved := held
  for ((key,array),j) in row.parents.zipIdx do
    if let some slot := prior array saved.arrays then
      parent? := some slot
    else
      let (pos,next) ← sub saved key j
      let slot ← open_ j parent? pos (write || written array)
      saved := if written key then {next with arrays := (array,slot)::next.arrays} else next
      parent? := some slot
  let j := row.parents.length
  let (pos,next) ← sub saved row.leaf j
  return (← open_ j parent? pos write,next)

/-- The first operand to select a writable array field opens its parent.
    Later cuts can read new coordinates while borrowing that same view. -/
structure WorkerField (α : Type) where
  window : Expr
  view? : Option α := none
  grouped : Bool := false
  indices : List (Expr × String) := []

def WorkerField.edits (args : Array Expr) : Array (WorkerField α) :=
  let value := fun arg => (namedArgument? arg).elim arg Prod.snd
  args.filterMap fun arg => do
    let .unary {text := "edit", ..} window@(.window parent ..) := value arg | none
    guard (parent matches .field .. | .index ..)
    let grouped := args.size > 1 && args.any fun a =>
      let peer := plain (value a)
      siblingWindows window peer && !sameWindowParent window peer
    return {window,grouped}

def WorkerField.remember (f : WorkerField α) (view : α) (rows : Sibling.Rows) : WorkerField α :=
  let indices := if f.view?.isSome then f.indices else rows.indices.filter (fun (i,_) => selects i (residentRoot f.window))
  {f with view? := some view,indices}

@[specialize] def WorkerField.index? {m} [Monad m] (fields : Array (WorkerField α)) (arg : Expr)
    (typed : m (Option (Expr × Core.Ty))) (project : Expr → m (Option (Expr × Core.Ty))) : m (Option Nat) := do
  if fields.isEmpty then return none
  if let some selected ← typed then
    for h : j in [:fields.size] do
      if ← packedPeer selected fields[j].window project then return some j
    return none
  return fields.findIdx? fun f => sameWindowParent f.window (plain arg)

/-- A writable array on the path to two fields can be opened only once.
    Share that array across jobs. Each distinct field still selects its
    own index in source order. -/
def WorkerField.row? (fields : Array (WorkerField α)) (arg : Expr) (args : Array Expr)
    (held : Sibling.Rows) (worker shares pin : Bool) : Option Sibling.Row := do
  guard (!fields.isEmpty)
  let w@(.window src ..) := plain arg | none
  let leaf := (fieldPath src).1
  let .index p .. := leaf | none
  let parents := ancestors p p
  let grouped := worker && shares && fields.any (fun f => f.grouped && siblingWindows w f.window)
  let together := (pin || !held.indices.isEmpty || !parents.isEmpty) &&
    args.any (fun a => (plain a matches .window ..) && editsResident w true a) &&
    args.any (fun a => (plain a matches .window ..) && !sameWindowParent w (plain a) && sharesResident w (plain a) true)
  let edits := fields.toList.map fun f => residentRoot f.window
  guard (grouped || together || (worker && parents.any (fun (_,array) => edits.any (selects array))))
  return {parents,leaf,edits,grouped,pin := grouped || (pin && together)}

structure WorkerWindows (α β : Type) where
  cuts : Std.HashMap (String × Nat) α := {}
  fields : Array (WorkerField β) := #[]
  arrays : List (Expr × String) := []

/-- A later job can take two fields of a previously selected row.
    Both use the held subscript, even if the new field comes first. -/
@[specialize] def WorkerWindows.rows {m} [Monad m] (w : WorkerWindows α β) (args : Array Expr)
    (project : Expr → m (Option (Expr × Core.Ty))) : m Sibling.Rows := do
  let mut rows : Sibling.Rows := {arrays := w.arrays}
  unless w.fields.any (fun f => !f.indices.isEmpty) do return rows
  for arg in args do
    let window@(.window src ..) := plain arg | continue
    unless args.any (editsResident window true) do continue
    if let some j ← WorkerField.index? w.fields arg (project src) project then
      if let some f := w.fields[j]? then rows := {rows with indices := rows.indices ++ f.indices}
  return rows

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

/-- A call can check ranges on entry. Each worker needs a separate
    descriptor. A scope can extend an initial prefix in job order. -/
inductive WindowEntry where
  | call | grant | scope
  deriving BEq

private def Sibling.exactPrefix (ws : Array Window) (first second : List Nat) :=
  ws[first.head!]!.start == "0" && first.all (fun i => ws[i]!.count == ws[second.head!]!.start)

/-- Readers at the same cut may share a prefix. A cut
    retains the roles and original lengths of all of its readers. -/
private def Sibling.cuts? (ws : Array Window) (loans : List Core.Ty) (dispatch : Bool) :
    Option (List (List Nat)) := do
  guard (ws.size > 2 || !ws.any (·.start == "0"))
  guard (if dispatch then ws.any (fun w => w.start.toNat?.isNone || w.count.toNat?.isNone)
    else ws.any (namedCut ·.term))
  let (edit,_) ← loans.zipIdx.find? fun (ty,i) =>
    ty.isExclusiveView && (dispatch || !(plain ws[i]!.term matches .window _ _ _ (.literal _ 0)))
  guard (loans.all (·.acceptsCallArg edit))
  let slots := List.range ws.size
  let slots := if ws[0]!.start == "0" then slots else slots.reverse
  let mut groups : Array (List Nat) := #[]
  for i in slots do
    if !loans[i]!.isExclusiveView then
      if let some j := groups.findIdx? (fun g => !loans[g.head!]!.isExclusiveView &&
          ws[g.head!]!.start == ws[i]!.start) then
        groups := groups.modify j (i :: ·)
        continue
    groups := groups.push [i]
  let cuts := groups.toList
  let first :: second :: _ := cuts | none
  let initial := dispatch && exactPrefix ws first second
  guard (!initial || groups.size > 2)
  let linked : Option (List (List Nat)) := do
    let ranges ← ws.mapM (fun w => bounds? w.term)
    let start (i : Nat) := ranges[i]!.1
    let reaches (i j : Nat) :=
      (sequence?.after? (start i) ranges[i]!.2).any (sequence?.same (start j))
    let empty (i : Nat) := !ranges[i]!.2.inclusiveEnd && reaches i i
    let (vacant,active) := cuts.partition (·.all empty)
    let ordered := vacant ++ active
    -- At a shared start, empty roles come before any reader that
    -- names the next cut. Each reader still keeps its own bounds.
    let links := ordered.map fun g =>
      let i := g.head!
      let peer := fun h : List Nat => h.head! != i && ws[h.head!]!.start == ws[i]!.start
      let link := if g.tail.isEmpty then none else
        (if active.any peer then g.find? empty else none) <|>
          g.find? (fun j => !empty j && cuts.any (fun h => h.head! != i && reaches j h.head!))
      ranges[link.getD i]!
    let indices ← sequence? false links
    return indices.map (ordered[·]!)
  let order ← linked <|> (if initial then some cuts else none)
  -- A literal empty window is disjoint from every other window.
  -- Core checks the remaining prefix and its peers in one grant.
  let active := if ws.any (·.count == "0") then
      (order.map fun g => g.filter (fun i => ws[i]!.count != "0")).filter (!·.isEmpty)
    else order
  if let [a,b] := active then guard (!exactPrefix ws a b)
  return order

/-- Each right group receives its specified access. The remaining
    prefix needs to write only if a window within it needs to write. -/
@[specialize] private def Sibling.split {m : Type → Type} [Monad m] (loans : List Core.Ty)
    (first : List Nat) (more : List (List Nat))
    (issue : Option String → Core.Ty → List Nat → m (List String)) : m (Array String) := do
  let mut left := loans[first.head!]!
  let mut pending := []
  for part in more do
    pending := (left,part) :: pending
    if loans[part.head!]!.isExclusiveView then left := loans[part.head!]!
  let mut parent := none
  let mut slots := Array.replicate loans.length ""
  for (ty,part) in pending do
    let places ← issue parent ty part
    parent := places.head?
    for i in part, dst in places.tail do slots := slots.set! i dst
  for i in first do slots := slots.set! i parent.get!
  return slots

/-- Split off the last group, then lend within the remaining prefix.
    All operands keep the values captured before the first grant. -/
private def Sibling.grant {m : Type → Type} [Monad m] (calls : Callables)
    (group : Array Sibling) (src : String) (ty : Option Core.Ty) (mode : WindowEntry)
    (issue : List String → List String → m (List String)) : m (Option (List String)) := do
  let loans := loans group ty
  let split? : Option (Array Window × List (List Nat)) := do
    let ws ← group.mapM (·.window?)
    return (ws, ← cuts? ws loans (mode == .scope))
  let some (ws,first :: more) := split? | do
    if mode == .call then return none
    let args := group.toList.map fun v => v.window?.elim src (·.actual src)
    some <$> issue (loans.map calls.spelling) args
  let types (part : List Nat) := part.map fun i => calls.spelling loans[i]!
  let args (part : List Nat) (parent : String) := part.map fun i => ws[i]!.actual parent
  let mut slots ← split loans first more fun previous prefixTy part => do
    let parent := previous.getD src
    let right := args part parent
    let cut := ws[part.head!]!.start
    issue (calls.spelling prefixTy :: types part) (s!"{parent}[0,{cut}]" :: right)
  unless exactPrefix ws first more.head! do
    let own ← issue (types first) (args first slots[first.head!]!)
    for i in first, dst in own do slots := slots.set! i dst
  return some slots.toList

/-- Positions keep the input roles of distinct workers separate. Ordinary
    calls that can check their own windows only need multi-stage grants. -/
@[specialize] def Callables.lend {m : Type → Type} [Monad m] (calls : Callables)
    (slots : List (Source.Formal × String)) (window? : Nat → Source.Formal → Option Sibling.Window)
    (mode : WindowEntry) (typeOf : String → m (Option String))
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
        if let some children ← Sibling.grant calls group src ty mode issue then
          for v in group, dst in children do places := places.set! v.position dst
    if mode != .call && places[i]! == src then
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

/-- Workers can reuse a formal name. Look up each cut in the
    corresponding frame, after both sets of operands are captured. -/
def WorkerOperands.joined [Monad m] (left right : WorkerOperands) (calls : Callables) (caller : Source.Signature)
    (typeOf : String → m (Option String)) (lend : String → String → Option String → m String)
    (prepare : List (Source.Formal × String) → (Nat → Source.Formal → Option Sibling.Window) → m (Array String)) :
    m (List String) := do
  let slots := left.slots ++ right.slots
  let size := left.slots.length
  let places ← if left.windows.isEmpty && right.windows.isEmpty then pure (slots.map Prod.snd).toArray
    else prepare slots fun i f => (if i < size then left.windows else right.windows)[f.name]?
  let places ← calls.workerReaders slots places (some caller) typeOf lend
  return left.words (places.extract 0 size).toList ++ "|" :: right.words (places.extract size places.size).toList

/-- A complete partition uses the first parent for every cut. Even when
    field spellings agree, a caller and its template can name different layouts. -/
private def Callables.sameLayouts (calls : Callables) : Expr → Expr → Bool
  | .field a x, .field b y =>
    let format (t : Token) := ((calls.layoutName? t).bind calls.storageType?).bind Core.Ty.packedFormat?
    format x == format y && calls.sameLayouts a b
  | .index a .., .index b .. => calls.sameLayouts a b
  | _, _ => true

/-- Repeated parents need a common grant when a sibling can write. -/
def Sibling.results? {m : Type → Type} [Monad m] (calls : Callables)
    (placeType : String → m (Option String)) (valueType : Expr → m String)
    (grant : Site → List String → List Expr → Option (List String) → m (List String))
    (assign : Site → Option String → String → m String)
    (dst : Option (List String)) (values : List Expr) : m (Option (List String)) := do
  let _ :: _ :: _ := values | return none
  unless values.all (fun e => plain e matches .window ..) do return none
  if dst.isNone && !values.any (· matches .unary ..) then return none
  let windows := values.map plain
  -- Publish clipped or nested members together. Opening one child
  -- first can otherwise reserve the parent of the next result.
  let project := windows.dropLast.any fun e => match e with
    | .window root _ first count => match (fieldPath root).1 with
      | .index p .. => ((fieldPath p).1 matches .index ..) || !Callables.entireWindow first count
      | _ => false
    | _ => false
  let related (e x : Expr) := sameWindowParent e x || (project && sharesResident e x true)
  let some roots := windows.mapM (fun e => windows.findIdx? (related e)) | return none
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
  let complete : Option (Expr × List (Expr × Expr) × List Nat) := do
    guard (values.length > 2 && values.any namedCut && windows.tail.all (sameWindowParent windows.head!))
    let .window root .. := windows.head! | none
    guard (calls.aliases.isEmpty || windows.tail.all (fun w => calls.sameLayouts root (residentRoot w)))
    let (_,edit) ← (windows.zip loans).find? fun (e,ty) =>
      ty.isExclusiveView && !(e matches .window _ _ _ (.literal _ 0))
    guard (loans.all (·.acceptsCallArg edit))
    let ranges ← windows.mapM bounds?
    let order ← sequence? true ranges
    guard (order.tail.dropLast.any fun i => !(ranges[i]!.1 matches .literal _ 0))
    return (root,ranges,order)
  let some (root,ranges,first :: more) := complete | do
    let args := values.zipWith (fun e ty =>
      if ty.isExclusiveView && (e matches .window ..) then Expr.unary (e.site.token "edit") e else e) loans
    some <$> grant site (loans.map calls.spelling) args dst
  -- A complete partition publishes each child directly. Intermediate
  -- prefixes use the parent's units until the final split.
  let packed? ← if loans.any (·.packedFormat?.isSome) then do
      pure ((calls.storageType? (← valueType root)).bind Core.Ty.packedFormat?)
    else pure none
  let slots ← split loans [first] (more.map fun i => [i]) fun previous left part => do
    let i := part.head!
    let cut := ranges[i]!.1
    let right := loans[i]!
    let left := if i == more.head! then left else packed?.elim left.byteCarrier (.packedBytes left.isExclusiveView ·)
    let source := previous.elim root (fun slot => .name (site.token slot))
    let half (ty : Core.Ty) (a b : Expr) :=
      let arg := Expr.window source site a b
      if ty.isExclusiveView then Expr.unary (site.token "edit") arg else arg
    let end_ := Expr.windowEnd (site.token "..") (.name (site.token ".."))
    grant site [calls.spelling left,calls.spelling right]
      [half left (.literalAt site 0) cut, half right cut end_] none
  let some names := dst | return some slots.toList
  some <$> (names.zip slots.toList).mapM (fun (dest,src) => assign site (some dest) src)

def Sibling.callable (origin : Source.Line) (types : List String) : Callable :=
  {modulePath := none, origin, typeParams := [],frame := Sibling.frame types}

end Vive.Surface.Frame
