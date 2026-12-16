-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallAccess
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Frame.InputEdits
import Vive.Surface.Frame.OperationSyntax

/-! A call may lend several disjoint ranges of the same parent.
    Its grant worker retains the inputs and returns one child per range. -/
namespace Vive.Surface.Frame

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

/-- Count peer windows on the resolved place, including aliases. -/
@[specialize] def Sibling.maySplit (args : List α) (get : α → CallOperand)
    (place : String → String) (x : CallOperand) : Bool := Id.run do
  let .window root (.name ..) _ := x | return false
  let mut n := 0
  let mut zero := false
  for a in args do
    let .window src first _ := get a | continue
    if src != root && place src != place root then continue
    if n == 2 then return true
    n := n+1
    zero := zero || (first matches .literal _ 0)
  return n == 2 && !zero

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

private def selects (place : String → String) (target : Expr) : Expr → Bool
  | e@(.field p _) | e@(.index p ..) => sameSelector place target e || selects place target p
  | e => sameSelector place target e

structure Sibling.Row where
  parents : List (Expr × Expr)
  /-- Cuts may share the saved leaf. A bare projection reads its own subscript. -/
  leaf? : Option Expr
  edits : List Expr
  pin : Bool
  grouped : Bool
  changes : String → Bool := fun _ => true

/-- A word already held in a temporary, or untouched by later arguments,
    needs no copy. Unresolved calls can edit any named place. -/
def Sibling.Row.after (row : Row) (edits : InputEdits) (i : Nat) : Row :=
  {row with changes := fun place => edits.contains none || edits.changesAfter i place}

structure Sibling.Rows where
  indices : List (Expr × String) := []
  arrays : List (Expr × String) := []

private def prior (place : String → String) (e : Expr) (xs : List (Expr × String)) :=
  (xs.find? (sameSelector place e ·.1)).map Prod.snd

/-- Open each shared ancestor at its first use. Retain a selected
    subscript across effects when a peer writes in that row. -/
@[specialize] def Sibling.Row.lend {m} [Monad m] (row : Row) (place : String → String) (held : Rows) (write : Bool)
    (index : Nat → m String) (copy : String → m String) (open_ : Nat → Option String → String → Bool → m String) :
    m (String × Rows) := do
  let written := fun key => row.edits.any (selects place key)
  let sub (held : Rows) (e : Expr) (j : Nat) := do
    if let some pos := prior place e held.indices then return (pos,held)
    let src ← index j
    unless row.pin && (e matches .index _ _ (.name ..)) && written e do return (src,held)
    let pos ← if row.changes src then copy src else pure src
    return (pos,{held with indices := (e,pos)::held.indices})
  let mut parent? := none
  let mut saved := held
  for ((key,array),j) in row.parents.zipIdx do
    if let some slot := prior place array saved.arrays then
      parent? := some slot
    else
      let (pos,next) ← sub saved key j
      let slot ← open_ j parent? pos (write || written array)
      saved := if written key then {next with arrays := (array,slot)::next.arrays} else next
      parent? := some slot
  let j := row.parents.length
  let (pos,next) ← if let some key := row.leaf? then sub saved key j else pure (← index j,saved)
  return (← open_ j parent? pos write,next)

/-- The first operand to select a writable array field opens its parent.
    Later cuts can read new coordinates while borrowing that same view. -/
structure WorkerField (α : Type) where
  window : Expr
  view? : Option α := none
  grouped : Bool := false
  indices : List (Expr × String) := []

def WorkerField.edits (place : String → String) (args : Array Expr) : Array (WorkerField α) :=
  let value := fun arg => (namedArgument? arg).elim arg Prod.snd
  args.filterMap fun arg => do
    let .unary {text := "edit", ..} window := value arg | none
    guard (residentRoot window matches .field .. | .index ..)
    let grouped := (window matches .window ..) && args.size > 1 && args.any fun a =>
      let peer := plain (value a)
      siblingWindows place window peer && !sameWindowParent place window peer
    return {window,grouped}

def WorkerField.remember (f : WorkerField α) (place : String → String) (view : α) (rows : Sibling.Rows) : WorkerField α :=
  let indices := if f.view?.isSome then f.indices else rows.indices.filter (fun (i,_) => selects place i (residentRoot f.window))
  {f with view? := some view,indices}

@[specialize] def WorkerField.index? {m} [Monad m] (place : String → String) (fields : Array (WorkerField α)) (arg : Expr)
    (typed : m (Option (Expr × Core.Ty))) (project : Expr → m (Option (Expr × Core.Ty))) : m (Option Nat) := do
  if fields.isEmpty then return none
  let some (owner,layout) ← typed |
    return fields.findIdx? fun f => sameWindowParent place f.window (plain arg)
  for h : j in [:fields.size] do
    let .window src .. := fields[j].window | continue
    -- Resolve a packed alias only on a path through the requested owner.
    unless selects place owner src do continue
    if (← project src).any (fun (root,ty) => ty == layout && sameSelector place owner root) then return some j
  return none

/-- A writable array on the path to two fields can be opened only once.
    Share that array across jobs. Each distinct field still selects its
    own index in source order. -/
def WorkerField.row? (place : String → String) (fields : Array (WorkerField α)) (arg : Expr) (args : Array Expr)
    (held : Sibling.Rows) (worker shares pin : Bool) : Option Sibling.Row := do
  guard (!fields.isEmpty)
  let w := plain arg
  let leaf := (fieldPath (residentRoot w)).1
  let .index p .. := leaf | none
  let parents := ancestors p p
  let grouped := worker && shares && fields.any (fun f => f.grouped && siblingWindows place w f.window)
  let together := (w matches .window ..) && (pin || !held.indices.isEmpty || !parents.isEmpty) &&
    args.any (fun a => (plain a matches .window ..) && editsResident place w true a) &&
    args.any (fun a => (plain a matches .window ..) && !sameWindowParent place w (plain a) && sharesResident place w (plain a) true)
  let edits := fields.toList.map fun f => residentRoot f.window
  guard (grouped || together || parents.any (fun (_,array) => edits.any (selects place array)))
  let leaf? := if w matches .window .. then some leaf else none
  return {parents,leaf?,edits,grouped,pin := grouped || (pin && together)}

structure WorkerWindows (α β : Type) where
  cuts : Std.HashMap (String × Nat) α := {}
  fields : Array (WorkerField β) := #[]
  arrays : List (Expr × String) := []

/-- A later job can take two fields of a previously selected row.
    Both use the held subscript, even if the new field comes first. -/
@[specialize] def WorkerWindows.rows {m} [Monad m] (w : WorkerWindows α β) (place : String → String) (args : Array Expr)
    (project : Expr → m (Option (Expr × Core.Ty))) : m Sibling.Rows := do
  let mut rows : Sibling.Rows := {arrays := w.arrays}
  unless w.fields.any (fun f => !f.indices.isEmpty) do return rows
  for arg in args do
    let window@(.window src ..) := plain arg | continue
    unless args.any (editsResident place window true) do continue
    if let some j ← WorkerField.index? place w.fields arg (project src) project then
      if let some f := w.fields[j]? then rows := {rows with indices := rows.indices ++ f.indices}
  return rows

def Sibling.bounds? (value : Expr) : Option (Expr × Expr) :=
  if let .window _ _ a n := plain value then some (a,n) else none

/-- A call can check ranges on entry. Each worker needs a separate
    descriptor. A scope can extend an initial prefix in job order. -/
inductive WindowEntry where
  | call | grant | scope
  deriving BEq

private def Sibling.exactPrefix (ws : Array Window) (first second : List Nat) :=
  first.all (fun i => ws[i]!.start == "0" && ws[i]!.count == ws[second.head!]!.start)

/-- Readers at the same cut may share a prefix. A cut
    retains the roles and original lengths of all of its readers. -/
private def Sibling.cuts? (ws : Array Window) (loans : List Core.Ty)
    (place : String → String) (dispatch : Bool) : Option (List (List Nat)) := do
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
  let reader (g : List Nat) := !loans[g.head!]!.isExclusiveView
  let linked : Option (List (List Nat)) := do
    let key? : Expr → Option (Nat ⊕ String)
      | .literal _ n => some (.inl n)
      | .name n => some (.inr (place n.text))
      | _ => none
    let ranges ← ws.mapM fun w => do
      let (a,n) ← bounds? w.term
      return (key? a,n,(after? a n).bind key?)
    let start (i : Nat) := ranges[i]!.1
    let stop (i : Nat) := ranges[i]!.2.1
    let endAt (i : Nat) := ranges[i]!.2.2
    let same (x y : Option (Nat ⊕ String)) := x.isSome && x == y
    let reaches (i : Nat) := same (endAt i)
    let empty (i : Nat) := !(stop i).inclusiveEnd && reaches i (start i)
    let (vacant,active) := cuts.partition (·.all empty)
    -- At a shared start, empty roles come before any reader that
    -- names the next cut. Each reader still keeps its own bounds.
    let rows := (vacant ++ active).map fun g =>
      let i := g.head!
      let peer := fun h : List Nat => h.head! != i && ws[h.head!]!.start == ws[i]!.start
      let link := if g.tail.isEmpty then none else
        (if active.any peer then g.find? empty else none) <|>
          g.find? (fun j => !empty j && cuts.any (fun h => h.head! != i && reaches j (start h.head!)))
      (g,link.getD i)
    let order := if suffix (stop rows.head!.2) then rows.reverse else rows
    let (tied,rest) := order.partition (fun p => reaches p.2 (start p.2))
    let mut pending := tied ++ rest
    let origin (i : Nat) := !rest.any (fun p => reaches p.2 (start i))
    let (_,first) ← rows.find? (fun p => start p.2 == some (.inl 0)) <|> rows.find? (origin ·.2)
    let mut cursor := start first
    let mut chain := []
    for _ in cuts do
      let (g,i) ← pending.find? fun p =>
        same cursor (start p.2) && (pending.tail.isEmpty || !suffix (stop p.2))
      pending := pending.erase (g,i)
      chain := g :: chain
      if pending.isEmpty then return chain.reverse
      cursor := endAt i
      if chain.tail.isEmpty && reader g then
        -- Leading readers can also arrive at this cut from another start.
        let (peers,rest) := pending.partition fun (h,j) =>
          reader h && reaches j cursor && origin j
        chain := peers.map Prod.fst ++ chain
        pending := rest
    return chain.reverse
  let order ← linked <|> (if initial then some cuts else none)
  -- A writer bounds every leading reader. Those readers need
  -- just one shared parent, even if their windows overlap.
  let (front,rest) := order.span reader
  let order := match front with
    | a :: b :: tail =>
      -- Identical first readers can reuse the prefix issued with the second group.
      if tail.isEmpty && exactPrefix ws a b then order else front.flatten :: rest
    | _ => order
  -- A literal empty window is disjoint from every other window.
  -- Core checks the remaining prefix and its peers in one grant.
  let active := if ws.any (·.count == "0") then
      (order.map fun g => g.filter (fun i => ws[i]!.count != "0")).filter (!·.isEmpty)
    else order
  if let [a,b] := active then guard (!exactPrefix ws a b)
  return order
where
  suffix (e : Expr) := e.windowEnd?.getD e matches .name {text := "..", ..}
  after? (a n : Expr) := n.windowEnd? <|> match a,n with
    | .literal _ 0, b => some b
    | .literal _ i, .literal t k => some (.literal t (i+k))
    | _, .literal _ 0 => some a
    | _, _ => none

/-- Split off the last group, then lend within the remaining prefix.
    All operands keep the values captured before the first grant. -/
private def Sibling.grant {m : Type → Type} [Monad m] (calls : Callables)
    (group : Array Sibling) (src : String) (ty : Option Core.Ty) (place : String → String) (mode : WindowEntry)
    (issue : List String → List String → m (List String))
    (check? : Option (Window → String → m Unit)) : m (Option (List String)) := do
  let loans := loans group ty
  let split? : Option (Array Window × List (List Nat)) := do
    let ws ← group.mapM (·.window?)
    return (ws, ← cuts? ws loans place (mode == .scope))
  let some (ws,first :: more) := split? | do
    if mode == .call then return none
    let args := group.toList.map fun v => v.window?.elim src (·.actual src)
    some <$> issue (loans.map calls.spelling) args
  -- A tested editor checks each cut against its enclosing prefix
  -- before transferring the resident. All cuts already fit the field.
  if let some check := check? then
    for part in first :: more, next in more do
      let stop := ws[next.head!]!.start
      for i in part do
        let w := ws[i]!
        unless w.start == "0" && w.count == stop do check w stop
  let types (part : List Nat) := part.map fun i => calls.spelling loans[i]!
  let args (part : List Nat) (parent : String) := part.map fun i => ws[i]!.actual parent
  -- Each prefix writes only if it still contains an editable child.
  let mut left := loans[first.head!]!
  let mut pending := []
  for part in more do
    pending := (left,part) :: pending
    if loans[part.head!]!.isExclusiveView then left := loans[part.head!]!
  let mut parent := src
  let mut slots := Array.replicate group.size ""
  for (prefixTy,part) in pending do
    let cut := ws[part.head!]!.start
    let places ← issue (calls.spelling prefixTy :: types part) (s!"{parent}[0,{cut}]" :: args part parent)
    parent := places.head!
    for i in part, dst in places.tail do slots := slots.set! i dst
  if exactPrefix ws first more.head! then
    for i in first do slots := slots.set! i parent
  else
    let own ← issue (types first) (args first parent)
    for i in first, dst in own do slots := slots.set! i dst
  return some slots.toList

/-- Positions keep the input roles of distinct workers separate. Ordinary
    calls that can check their own windows only need multi-stage grants. -/
@[specialize] def Callables.lend {m : Type → Type} [Monad m] (calls : Callables)
    (slots : List (Source.Formal × String)) (window? : Nat → Source.Formal → Option Sibling.Window)
    (mode : WindowEntry) (place : String → String) (typeOf : String → m (Option String))
    (issue : List String → List String → m (List String))
    (single : Source.Formal → String → String → String → m String)
    (check? : Option (Sibling.Window → String → m Unit) := none) : m (Array String) := do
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
        if let some children ← Sibling.grant calls group src ty place mode issue check? then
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

/-- Repeated parents need a common grant when a sibling can write. -/
def Sibling.results? {m : Type → Type} [Monad m] (calls : Callables) (place : String → String)
    (placeType : String → m (Option String)) (valueType : Expr → m String)
    (grant : Site → List String → List Expr → Option (List String) → m (List String))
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
  let related (e x : Expr) := sameWindowParent place e x || (project && sharesResident place e x true)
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
  let args := values.zipWith (fun e ty =>
    if ty.isExclusiveView && (e matches .window ..) then Expr.unary (e.site.token "edit") e else e) loans
  some <$> grant site (loans.map calls.spelling) args dst

def Sibling.callable (origin : Source.Line) (types : List String) : Callable :=
  {modulePath := none, origin, typeParams := [],frame := Sibling.frame types}

end Vive.Surface.Frame
