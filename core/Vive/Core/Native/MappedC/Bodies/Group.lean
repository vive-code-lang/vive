-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Local
import Vive.Core.Native.MappedC.Bodies.Calls
import Vive.Certification.Traversal

/-!
# A closed group of mapped workers

The public call selects the first pair of names. Each pair of call
sites identifies a further pair. A certificate checks every proposed
pair against the selected Core graph and the complete C definitions,
including the entry, formal and local types, and both call successors.
-/
namespace Vive.Core.Native.MappedC.Bodies
open Vive.C.Mapped
open Body (Block)

abbrev Key := String × String

structure Inventory where
  graph : Checked
  schema : Schema
  unit : Body.Unit
  types : Body.Products

def withSchema (graph : Checked) (schema : Schema) (texts : List String) (types : Body.Products := {}) : Inventory :=
  ⟨graph,schema,Body.parseUnit texts types,types⟩

def unitInventory (graph : Checked) (u : Vive.C.TranslationUnit) : Inventory :=
  withSchema graph ⟨graph.records,{}⟩ u.definitions (Body.products u.declarations)

def inventory (graph : Checked) (binding : HostView.C.Binding) (texts : List String) : Inventory :=
  withSchema graph ⟨graph.records,binding⟩ texts

def Inventory.lookup (u : Inventory) (k : Key) : Option Context := do
  return Context.prepare u.graph (← u.graph.findProc? k.1) (← Body.find u.unit k.2) u.types

theorem Inventory.contains {u : Inventory} (hit : u.lookup k = some c) :
    u.graph.findProc? k.1 = some c.proc ∧ Body.find u.unit k.2 = some c.worker := by
  obtain ⟨q,src,rest⟩ := Option.bind_eq_some.mp hit
  obtain ⟨w,fn,done⟩ := Option.bind_eq_some.mp rest
  cases done
  exact ⟨src,fn⟩

theorem worker_text (hit : (unitInventory graph unit_).lookup key = some ctx) :
    ∃ text ∈ unit_.definitions, Body.Parser.parse text (Body.products unit_.declarations) = some ctx.worker := by
  have found := (Inventory.contains hit).2
  exact List.mem_filterMap.mp (List.mem_of_find?_eq_some found)

/-- Every word helper called in the active source tokens has its
validated definition among this unit's declarations. -/
theorem worker_helpers (hit : (unitInventory graph unit_).lookup key = some ctx) :
    ∃ text ∈ unit_.definitions, ∃ ts, Body.Parser.targetTokens text = some ts ∧
      ctx.worker.helpers = Vive.C.Scalar.WordHelper.references ts ∧
      Vive.C.Scalar.WordHelper.Linked unit_.declarations ctx.worker.helpers := by
  obtain ⟨text,used,raw⟩ := worker_text hit
  obtain ⟨ts,tokens,refs⟩ := Body.Parser.references raw
  exact ⟨text,used,ts,tokens,refs,Body.Parser.helpers_linked raw⟩

/-- Both the worker body and the type of a product cell come from
the supplied translation unit. -/
theorem product_type (hit : (unitInventory graph unit_).lookup key = some ctx)
    (used : v ∈ ctx.worker.vars) (ty : v.ty = .product alias width) :
    ∃ raw ∈ unit_.declarations, (alias,width) ∈ Body.typedefs raw := by
  obtain ⟨_,_,parsed⟩ := worker_text hit
  exact Body.Parser.declaration_used parsed used ty

inductive Rule (u : Inventory) (keys : List Key) (w : Context) (pc : Nat) (r : Row) : Instr → Block → Prop where
  | returned (has : results w.proc ok ⊆ r) : Rule u keys w pc r (.ret ok) (.ret ok)
  | invoke (key : (target,call.symbol) ∈ keys) (child : u.lookup (target,call.symbol) = some dest)
      (transfer : binds w dest r args call y n) :
      Rule u keys w pc r (.step (.call target [] args []) y n) (.call call)
  | wrapped {src i y n dst depth : Nat} {ps : C.Mapped.Body.Transfers.Paths}
      (live : (src,t) ∈ r) (shape : u.schema.members? name = some [t]) (room : w.valid i (.product name))
      (complete : (C.Mapped.Body.Transfers.copy (Products.members u.schema) (fun x _ => x) t ps).isSome)
      (plan : Products.Build u.schema w dst (erase (erase r src) i) y i (.product name) depth) :
      Rule u keys w pc r (.step (.pack i [src]) y n) (.assign dst (.wrap src (depth+1) ps) (C.label y))
  | packed (ready : Products.Ready u.schema w r name ⟨true,dst,ids,0⟩)
      (room : src < w.proc.decl.slots.length)
      (move : w.proc.code[y]? = some (.step (.move src dst) k m))
      (jump : w.worker.fetch (C.label y) = some (.jump (C.label k)))
      (next : w.next k (emit (erase (Products.retire r ids) src) dst (.product name))) :
      Rule u keys w pc r (.step (.pack src ids) y n) (.product ⟨true,dst,ids,0⟩ (C.label y))
  | ordinary (matched : Local u.schema w pc r i b) : Rule u keys w pc r i b

private def rule? (u : Inventory) (keys : List Key) (w : Context) (pc : Nat) (r : Row) :
    (i : Instr) → (b : Block) → Option (PLift (Rule u keys w pc r i b))
  | .ret ok,b =>
    if h : results w.proc ok ⊆ r ∧ b = .ret ok then some ⟨h.2.symm ▸ .returned h.1⟩ else none
  | .step (.call name [] args []) y n, .call a =>
    match hit : u.lookup (name,a.symbol) with
    | some dest =>
      if h : (name,a.symbol) ∈ keys ∧ binds w dest r args a y n then some ⟨.invoke h.1 hit h.2⟩ else none
    | none => none
  | .step (.pack i [src]) y _,.assign dst (.wrap source (depth+1) ps) label => do
    let t ← w.sort src
    let .product name ← w.sort i | none
    if h : source = src ∧ label = C.label y ∧ (src,t) ∈ r ∧ u.schema.members? name = some [t] ∧
        w.valid i (.product name) ∧ (C.Mapped.Body.Transfers.copy (Products.members u.schema) (fun x _ => x) t ps).isSome then
      let plan ← Products.build? u.schema w dst (erase (erase r src) i) y i (.product name) depth
      return ⟨by
        obtain ⟨rfl,rfl,live,shape,room,checked⟩ := h
        exact .wrapped live shape room checked plan.down⟩
    none
  | .step (.pack src ids) y n,b => do
    if let some t := local? u.schema w pc r b (.step (.pack src ids) y n) then return ⟨.ordinary t.down⟩
    match move : w.proc.code[y]? with
    | some (.step (.move from_ dst) k m) =>
      let .product ty ← w.sort dst | none
      let op : C.Mapped.Body.ProductMove := ⟨true,dst,ids,0⟩
      if h : from_ = src ∧ b = .product op (C.label y) ∧ src < w.proc.decl.slots.length ∧
          Products.Ready u.schema w r ty op ∧ w.worker.fetch (C.label y) = some (.jump (C.label k)) ∧
          w.next k (emit (erase (Products.retire r ids) src) dst (.product ty)) then
        return ⟨by
          obtain ⟨rfl,rfl,room,ready,jump,next⟩ := h
          exact .packed ready room move jump next⟩
      none
    | _ => none
  | i,b => (local? u.schema w pc r b i).map fun t => ⟨.ordinary t.down⟩

/-- An open worker group may supply its own checked rule for a
native call. The closed interpretation has no such transitions. -/
abbrev Extension := Context → Nat → Instr → Block → Prop

def Extension.closed : Extension := fun _ _ _ _ => False
abbrev Extension.Reader (extra : Extension) := ∀ w pc i b, Option (PLift (extra w pc i b))
def Extension.empty (extra : Extension) : extra.Reader := fun _ _ _ _ => none

def PairAt (u : Inventory) (keys : List Key) (w : Context) (pc : Nat) (extra : Extension := .closed) :=
  ∃ i b, w.proc.code[pc]? = some i ∧ w.worker.fetch (C.label pc) = some b ∧
    (Rule u keys w pc (w.row pc) i b ∨ extra w pc i b)

def checkPair (u : Inventory) (keys : List Key) (w : Context) (pc : Nat)
    (extra : Extension := .closed) (reader : extra.Reader := extra.empty) : Result (PLift (PairAt u keys w pc extra)) :=
  match src : w.proc.code[pc]?, dst : w.worker.fetch (C.label pc) with
  | some i,some b =>
    match rule? u keys w pc (w.row pc) i b with
    | some h => .ok ⟨i,b,src,dst,.inl h.down⟩
    | none =>
      match reader w pc i b with
      | some h => .ok ⟨i,b,src,dst,.inr h.down⟩
      | none => .error s!"{w.proc.decl.name}: unsupported C worker transition at PC {pc}"
  | _,_ => .error s!"{w.proc.decl.name}: missing Core instruction or C label at PC {pc}"

structure Valid (u : Inventory) (keys : List Key) (w : Context) (extra : Extension := .closed) : Prop where
  declared : w.layout u.schema
  internal : w.proc.decl.nativeLeaf.isNone
  start : w.worker.entry = C.label 0
  accepts : w.next 0 (inputs w.proc)
  sites : ∀ pc, w.active pc → PairAt u keys w pc extra

def validate (u : Inventory) (keys : List Key) (w : Context) (extra : Extension := .closed)
    (reader : extra.Reader := extra.empty) : Result (PLift (Valid u keys w extra)) := do
  if h : w.layout u.schema ∧ w.proc.decl.nativeLeaf.isNone ∧ w.worker.entry = C.label 0 ∧ w.next 0 (inputs w.proc) then
    let table ← Certification.all (fun i => checkPair u keys w i extra reader) w.labels
    return ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2,fun i inside => table.down i (Context.considered inside)⟩⟩
  else throw s!"{w.proc.decl.name}: unsupported C worker signature or entry"

private def callees (w : Context) : List Key :=
  w.proc.code.toList.zipIdx.filterMap fun (i,pc) => do
    let .step (.call name ..) .. := i | none
    let .call site ← w.worker.fetch (C.label pc) | none
    return (name,site.symbol)

private partial def collect (u : Inventory) (pending seen : List Key) : List Key :=
  match pending with
  | [] => seen
  | k::ks =>
    if seen.contains k || (u.graph.findProc? k.1).any (·.decl.nativeLeaf.isSome) then collect u ks seen else
      let rest := (u.lookup k).elim ks (fun w => callees w ++ ks)
      collect u rest (k::seen)

def Inventory.keys (u : Inventory) (k : Key) := collect u [k] []

structure Group (u : Inventory) (start : Key) (extra : Extension := .closed) where
  keys : List Key
  root : Context
  selected : u.lookup start = some root
  member : start ∈ keys
  verified : ∀ k ∈ keys, ∀ w, u.lookup k = some w → Valid u keys w extra

private def check (u : Inventory) (keys : List Key) (extra : Extension) (reader : extra.Reader) (k : Key) :
    Result (PLift (∀ w, u.lookup k = some w → Valid u keys w extra)) := do
  match at_ : u.lookup k with
  | none => throw s!"{k.1}: missing worker for C symbol '{k.2}'"
  | some w =>
    let h ← validate u keys w extra reader
    return ⟨by intro w' eq; cases eq; exact h.down⟩

def group (u : Inventory) (key : Key) (extra : Extension := .closed)
    (reader : extra.Reader := extra.empty) : Result (Group u key extra) := do
  match hit : u.lookup key with
  | none => throw s!"{key.1}: missing public worker '{key.2}'"
  | some root =>
    let members := u.keys key
    if has : key ∈ members then
      let checked ← Certification.all (check u members extra reader) members
      return ⟨members,root,hit,has,checked.down⟩
    else throw "missing root in the selected C worker group"

def inspect (p : Checked) (binding : HostView.C.Binding) (texts : List String) (name symbol : String) :=
  group (inventory p binding texts) (name,symbol)

end Vive.Core.Native.MappedC.Bodies
