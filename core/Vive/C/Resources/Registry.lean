-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Destructors
import Vive.C.Resources.Plan
import Vive.C.Resources.Threaded.Parser

/-! Link a destructor's ordered operations to their exact typedefs.
Every child call must take the address of a member of the
function's pointee and target a destructor of that member type. -/
namespace Vive.C.Resources

structure Registry where
  types : Types := []
  functions : List (Function × Location) := []
  walkers : List (Threaded.Program × Location) := []
  walker : Option (String × Nat) := none
  aliases : List (String × String) := []

/-- Local name, original typedef name and parsed layout. A nested
    destructor can use another spelling of the very same record. -/
private abbrev Definition := String × String × Layout

private def typedefAt (previous : List Definition) : Scalar.Tokens → Option Definition
  | [.name "typedef",.name old,.name alias,.symbol ";"] =>
    if Scalar.Lexer.identifier alias then (previous.lookup old).map (alias,·) else none
  | part => (typedef part).map fun (name,l) => (name,name,l)

private def addType (previous : List Definition) (item : Scalar.Tokens × Location) :=
  (typedefAt previous item.1).toList ++ previous

def definitions (parts : List (Scalar.Tokens × Location)) := (parts.foldl addType []).reverse

def read (texts : List String) : Registry :=
  let parts := locate texts
  let defs := definitions parts
  {types := defs.map fun (name,_,l) => (name,l)
   aliases := defs.filterMap fun (name,root,_) => if name == root then none else some (name,root)
   functions := parts.filterMap fun (ts,loc) => (destructor ts).map (·,loc)
   walkers := parts.filterMap fun (ts,loc) => (Threaded.parse ts).map (·,loc)}

def Registry.findWalker? (r : Registry) (name : String) := r.walkers.find? (·.1.name == name)

theorem walker_issued (texts name) : (read texts).findWalker? name = Threaded.read texts name := rfl

def Registry.find? (r : Registry) (name : String) := r.functions.find? (·.1.name == name)

private abbrev Link := String → String → Option Plan

private def memberPlan (link : Link) (types : Array String) (origin : Nat) (base : String) (item : FieldCall) := do
  guard (item.base = base ∧ origin ≤ item.position)
  let pos := item.position - origin
  let child ← link (← types[pos]?) item.callee
  return Plan.field pos child

/-- Each field ordinal identifies the full declaring arm and its first field. -/
def armTable (rows : List (List String)) : Array (Nat × Array String) :=
  rows.foldl (fun acc fields =>
    acc ++ Array.replicate fields.length (acc.size,fields.toArray)) #[]

private def switchPlan (link : Link) (types : List (List String)) (arms : List Arm) :=
  let table := armTable types
  arms.foldrM (fun arm (tail : Plan) => do
    let first ← arm.calls.head?
    let (offset,fields) ← table[first.position]?
    let program ← arm.calls.foldlM (fun (head : Plan) call =>
      (memberPlan link fields offset "p" call).map head.followedBy) .done
    return program.arm arm.tag offset tail) .done

def Registry.active (r : Registry) (method : String) (key : Nat) :=
  r.walker.any fun (name,count) => name == method && key < count

/-- The original declaration named by a local typedef. -/
abbrev Registry.original (r : Registry) (name : String) := (r.aliases.lookup name).getD name

def Registry.resolve (r : Registry) : Nat → String → String → Option Plan
  | _, "vv_owner","vv_owner_drop" => some .owner
  | n+1,ty,callee => do
    let (f,_) ← r.find? callee
    guard (f.pointee == ty || r.original f.pointee == r.original ty)
    if let [.walk method index param] := f.body then
      guard (param = f.parameter ∧ r.active method index)
      return .link index
    if let [.store k body] := f.body then
      guard (ty = k.cType ∧ f.parameter = "p")
      match body with
      | none => return .store k none .done
      | some call => return .store k (some call.cast) (← r.resolve n call.cast call.callee)
    let array := fun count elem => do
      if f.body.isEmpty then return Plan.done
      let [.reverse base len fn] := f.body | none
      guard (base = f.parameter ∧ len = count)
      return Plan.repeat len (← r.resolve n elem fn)
    match ← r.types.lookup ty with
    | .cell _ =>
      guard (f.parameter = "p")
      let [.cell call] := f.body | none
      match call with
      | none => return .cell none .done
      | some c => return .cell (some c.cast) (← r.resolve n c.cast c.callee)
    | .object _ => if f.body.isEmpty then return .done else none
    | .product fields =>
      if f.body.isEmpty then return .done
      let fields := fields.toArray
      f.body.foldlM (fun (plan : Plan) item => do
        let .field call := item | none
        return plan.followedBy (← memberPlan (r.resolve n) fields 0 f.parameter call)) .done
    | .nullable fields =>
      let [.nullable path tag calls] := f.body | none
      guard (f.parameter = "p")
      let fields := fields.toArray
      let active ← calls.foldlM (fun (head : Plan) call =>
        (memberPlan (r.resolve n) fields 0 "p" call).map head.followedBy) .done
      return .nullable path tag active
    | .tagged _ arms =>
      if f.body.isEmpty then return .done
      let [.cases clauses] := f.body | none
      guard (f.parameter = "p")
      switchPlan (r.resolve n) arms clauses
    | .array count elem => array (some count) elem
    | .arrayPrefix backing =>
      let .array _ elem ← r.types.lookup backing | none
      array none elem
  | _,_,_ => none

def Registry.plan (r : Registry) := r.resolve r.functions.length

def Issued (texts : List String) (part : Scalar.Tokens) :=
  ∃ block ∈ texts, ∃ text ∈ fragments block, ∃ xs ys, Scalar.Lexer.tokenize text = some (xs ++ part ++ ys)

/-- Follow every lexical alias back to the original declaration. -/
inductive Declares (occurs : Scalar.Tokens → Prop) (layout : Layout) (root : String) : String → Prop where
  | direct : occurs part → typedef part = some (root,layout) → Declares occurs layout root root
  | alias : occurs [.name "typedef",.name old,.name name,.symbol ";"] →
      Declares occurs layout root old → Declares occurs layout root name

private theorem earlier {xs : List (String × α)} (h : xs.lookup name = some layout) : (name,layout) ∈ xs := by
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp h
  rw [eq]; simp

private theorem types_declared (seen : List Definition) (parts : List (Scalar.Tokens × Location))
    (before : ∀ a ∈ seen, Declares occurs a.2.2 a.2.1 a.1) (decl : ∀ p ∈ parts, occurs p.1) :
    ∀ a ∈ parts.foldl addType seen, Declares occurs a.2.2 a.2.1 a.1 := by
  induction parts generalizing seen with
  | nil => exact before
  | cons p ps ih =>
    apply ih _ ?_ (fun x h => decl x (.tail _ h))
    intro a in_
    rcases List.mem_append.mp in_ with now | was
    · have typed : typedefAt seen p.1 = some a := Option.mem_toList.mp now
      have printed := decl p (.head _)
      unfold typedefAt at typed
      split at typed
      · rename_i old name token
        rw [token] at printed
        split at typed <;> try contradiction
        obtain ⟨l,h,e⟩ := Option.map_eq_some'.mp typed
        cases e
        exact .alias printed (before (old,l) (earlier h))
      · obtain ⟨⟨n,t⟩,decl,e⟩ := Option.map_eq_some'.mp typed
        cases e
        exact .direct printed decl
    · exact before _ was

private theorem entered (entry : (alias,root,ty) ∈ definitions (locate texts))
    (embed : ∀ {p}, Issued texts p → occurs p) : Declares occurs ty root alias :=
  types_declared [] (locate texts) (by simp)
    (fun _ h => embed (included (in_section (located h)))) _ (List.mem_reverse.mp entry)

theorem type_issued (hit : (read texts).types.lookup name = some ty)
    (embed : ∀ {p}, Issued texts p → occurs p) : ∃ root, Declares occurs ty root name := by
  obtain ⟨⟨alias,root,l⟩,member,eq⟩ := List.mem_map.mp (earlier hit)
  cases eq
  exact ⟨root,entered member embed⟩

theorem alias_issued (hit : (read texts).aliases.lookup name = some root) :
    ∃ ty, Declares (Issued texts) ty root name := by
  obtain ⟨⟨alias,base,l⟩,member,eq⟩ := List.mem_filterMap.mp (earlier hit)
  change (if alias == base then none else some (alias,base)) = some (name,root) at eq
  split at eq <;> try contradiction
  cases eq
  exact ⟨l,entered member (fun x => x)⟩

theorem function_issued (hit : (f,k) ∈ (read texts).functions) :
    ∃ part, Location.get? texts k = some part ∧ Issued texts part ∧ ∃ rest, part = f.header ++ rest ∧ Destructors.Sequence action rest f.body [.symbol "}"] := by
  obtain ⟨⟨p,loc⟩,member,got⟩ := List.mem_filterMap.mp hit
  change (destructor p).map (·,loc) = some (f,k) at got
  obtain ⟨_,parsed,same⟩ := Option.map_eq_some'.mp got
  cases same
  exact ⟨p,located member,included (in_section (located member)),Destructors.consumed parsed⟩

theorem body_issued (hit : (read texts).find? name = some (f,k)) :
    ∃ part, Location.get? texts k = some part ∧ Issued texts part ∧ ∃ rest, part = f.header ++ rest ∧ Destructors.Sequence action rest f.body [.symbol "}"] :=
  function_issued (List.mem_of_find?_eq_some hit)

end Vive.C.Resources
