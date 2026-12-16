-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Effects.Control
import Vive.Core.CallFrameProof

/-! Reading a provider's handle from the shadow frame yields the handle
    in Reference. The correspondence is parametric in the initial
    handles and the successful allocation results. -/
namespace Vive.Core.Effects.Control
abbrev Actual := Reference.Value

def bare : Actual → Actual
  | .reference v => bare v
  | v => v

def child (v : Option Actual) (i : Nat) : Option Actual :=
  match v.map bare with
  | some (.record fields) => fields[i]?
  | _ => none

def observed (v : Option Actual) : List Nat → Option UInt64
  | [] => match v.map bare with
    | some (.word n) => some n
    | _ => none
  | i::path => observed (child v i) path

def Name.at (n : Name) : List Nat → Identity
  | [] => n.whole
  | i::path => (n.field i).at path

structure Handles where
  inputs : Reference.Slots
  issued : List Nat → UInt64

def Handles.word (env : Handles) : Identity → Option UInt64
  | .unknown => none
  | .literal n => some n.toUInt64
  | .fresh path => some (env.issued path)
  | .input i path => observed env.inputs[i]! path

def Named (env : Handles) (n : Name) (v : Option Actual) : Prop :=
  ∀ path, n.at path ≠ .unknown → observed v path = env.word (n.at path)

private theorem unused (path) : Name.opaque.at path = .unknown := by
  induction path with
  | nil => rfl
  | cons i rest ih => cases i <;> simpa [Name.at,Name.field] using ih

inductive Known (env : Handles) : Name → Option Actual → Prop
  | hidden : Known env .opaque v
  | symbol {id : Identity} (has : Named env (.atom id) v) : Known env (.atom id) v
  | product (body : v.map bare = some (.record (x::xs))) (head : Known env a (some x))
      (tail : Known env b (some (.record xs))) : Known env (.cons a b) v
  | empty (body : v.map bare = some (.buffer cap #[])) : Known env .empty v
  | one (body : v.map bare = some (.buffer cap #[x])) (item : Known env a (some x)) : Known env (.one a) v

theorem Known.opaque (env) (v) : Known env .opaque v := .hidden

theorem Known.handle (known : Known env n v) (uses : n.whole ≠ .unknown) :
    observed v [] = env.word n.whole := by
  cases known <;> try contradiction
  rename_i h
  exact h [] uses

theorem Known.field (h : Known env n v) (i) : Known env (n.field i) (child v i) := by
  induction h generalizing i with
  | hidden | empty | one => cases i <;> exact .hidden
  | @symbol v id named =>
    cases id <;> try {cases i <;> exact .hidden}
    exact .symbol (fun path got => named (i::path) got)
  | product data head tail _ ih =>
    cases i with
    | zero => simpa [Name.field,child,data] using head
    | succ j => simpa [Name.field,child,bare,data] using ih j

theorem Known.named (h : Known env n v) : Named env n v := by
  intro path used
  induction path generalizing n v with
  | nil => exact h.handle used
  | cons i _ ih => exact ih (h.field i) used

private theorem input_field (i base path) :
    (Name.atom (.input i base)).at path = .input i (base ++ path) := by
  induction path generalizing base with
  | nil => simp [Name.at,Name.whole]
  | cons k rest ih => simp [Name.at,Name.field,ih,List.append_assoc]

theorem Known.input (env) (i) : Known env (.atom (.input i [])) env.inputs[i]! := by
  apply Known.symbol
  simp [Named,input_field,Handles.word]

theorem Known.issued (env) (site) : Known env (.atom (.fresh site)) (some (.word (env.issued site))) := by
  apply Known.symbol
  intro path used
  cases path with
  | nil => rfl
  | cons k ks => cases k <;> simp [Name.at,Name.field,unused] at used

theorem Known.literal (env) (n : UInt64) : Known env (.atom (.literal n.toNat)) (some (.word n)) := by
  apply Known.symbol
  intro path used
  cases path with
  | nil => simp [Name.at,Name.whole,observed,Handles.word,bare]
  | cons k ks => cases k <;> simp [Name.at,Name.field,unused] at used

theorem Known.cons (item : Known env a (some v)) (rest : Known env b (some (.record vs))) :
    Known env (.cons a b) (some (.record (v::vs))) := .product rfl item rest

private theorem Known.transfer (h : Known env n x) (same : y.map bare = x.map bare) : Known env n y := by
  cases h with
  | hidden => exact .hidden
  | empty data => exact .empty (same.trans data)
  | one data item => exact .one (same.trans data) item
  | product data head tail => exact .product (same.trans data) head tail
  | symbol has =>
    have identical (path) : observed y path = observed x path := by
      cases path <;> simp only [observed,child,same]
    exact .symbol (fun path used => (identical path).trans (has path used))

theorem Known.reference : Known env n (some (.reference v)) ↔ Known env n (some v) :=
  ⟨fun h => h.transfer rfl,fun h => h.transfer rfl⟩

structure Matches (env : Handles) (slots : Slots) (values : Reference.Slots) : Prop where
  sizeEq : slots.size = values.size
  slot : ∀ i : Nat, Known env slots[i]! values[i]!

theorem Matches.set (h : Matches env slots values) (i : Nat) (ok : Known env n v) :
    Matches env (slots.set! i n) (values.set! i v) := by
  simp only [Array.set!_eq_setIfInBounds]
  refine ⟨by simp [h.sizeEq],?_⟩
  intro j
  by_cases inside : j < slots.size
  · have bound : j < values.size := h.sizeEq ▸ inside
    rw [getElem!_pos _ _ (by simpa using inside),getElem!_pos _ _ (by simpa using bound)]
    by_cases same : i = j
    · subst i; simpa [inside,bound] using ok
    · simpa [same,inside,bound,getElem!_pos slots j inside, getElem!_pos values j bound] using h.slot j
  · rw [getElem!_neg _ _ (by simpa using inside)]
    apply Known.opaque

private theorem erase_eq_map (slots : Slots) (ids : List Nat) :
    erase slots ids = slots.mapIdx (fun i name => if ids.contains i then .opaque else name) := by
  induction ids generalizing slots with
  | nil => ext <;> simp [erase]
  | cons j ids ih =>
    change erase (slots.set! j .opaque) ids = _
    rw [ih]
    apply Array.ext
    · simp
    intro i hi hj
    simp only [Array.getElem_mapIdx,Array.set!_eq_setIfInBounds]
    by_cases e : i = j
    · subst j; simp
    · have bound : i < slots.size := by simpa using hj
      simp [bound,e,Ne.symm e]

theorem keep_eq (slots : Slots) (op : Op) (ok : Bool) :
    keep slots op ok = slots.mapIdx (fun i n => if CallFrame.keeps {} i ok op then n else .opaque) := by
  simp only [CallFrame.keeps_empty,keep]
  cases ScalarInputs.clobbers ok op with
  | none => ext <;> simp
  | some ids => simp [erase_eq_map]

theorem Matches.footprint (h : Matches env slots values) (size : result.size = values.size)
    (retained : ∀ i, CallFrame.keeps {} i ok op → result[i]? = values[i]?) :
    Matches env (keep slots op ok) result := by
  rw [keep_eq]
  refine ⟨by simp [size,h.sizeEq],?_⟩
  intro i
  by_cases bound : i < slots.size
  · have input : i < values.size := h.sizeEq ▸ bound
    have output : i < result.size := size.symm ▸ input
    rw [getElem!_pos _ _ (by simpa using bound)]
    simp only [Array.getElem_mapIdx]
    split
    · rename_i kept
      have eq : result[i] = values[i] := by simpa [input,output] using retained i kept
      simpa [getElem!_pos result i output, getElem!_pos values i input,getElem!_pos slots i bound,eq] using h.slot i
    · exact .opaque _ _
  · rw [getElem!_neg _ _ (by simpa using bound)]
    exact .opaque _ _

theorem Matches.keep (h : Matches env slots values) (run : Reference.runOp policy values mem op = .ok out) :
    Matches env (keep slots op out.ok) out.slots :=
  h.footprint (Reference.run_size run) (fun _ kept => CallFrame.primitive_frame run kept)

private theorem exact_ (at_ : Reference.liveAt slots i = .ok v) : slots[i]! = some v := by
  unfold Reference.liveAt at at_
  cases h : slots[i]? with
  | none => simp [h] at at_
  | some got =>
    cases got with
    | none => simp [h] at at_
    | some w =>
      have size := (Array.getElem?_eq_some_iff.mp h)
      simpa [getElem!_pos slots i size.choose,h,size.choose_spec] using at_

theorem Matches.copy (h : Matches env s v) (at_ : Reference.liveAt v i = .ok x) :
    Known env s[i]! (some x) := by
  simpa [exact_ at_] using h.slot i

theorem Matches.clear (h : Matches env s v) (fields : List Nat) :
    Matches env (erase s fields) (Reference.moveArgs v fields) := by
  induction fields generalizing s v with
  | nil => exact h
  | cons a xs ih => exact ih (h.set a (Known.opaque env none))

private theorem Matches.pack {fields : List Nat} (h : Matches env s v)
    (read : fields.mapM (Reference.liveAt v) = .ok vs) :
    Known env ((fields.map (fun i => s[i]!)).foldr Name.cons .opaque) (some (.record vs)) := by
  induction fields generalizing vs with
  | nil => exact .opaque _ _
  | cons i is ih =>
    rw [List.mapM_cons] at read
    obtain ⟨value,got,read⟩ := Result.bind_ok read
    obtain ⟨rest,gotRest,rfl'⟩ := Result.bind_ok read
    cases Except.ok.inj rfl'
    exact .cons (h.copy got) (ih gotRest)

private theorem Matches.unpack {n : Name} (h : Matches env s v) (xs : List Nat) (vs : List Actual) (start : Nat)
    (enough : xs.length ≤ vs.length)
    (all_ : ∀ i, Known env (n.field (start+i)) vs[i]?) :
    Matches env ((xs.zipIdx start).foldl (fun s (d,i) => s.set! d (n.field i)) s)
      ((xs.zip vs).foldl (fun s (i,v) => s.set! i (some v)) v) := by
  induction xs generalizing s v vs start with
  | nil => exact h
  | cons j js ih =>
    cases vs with
    | nil => simp at enough
    | cons x rest =>
      have field : Known env (n.field start) (some x) := all_ 0
      have tail (i) : Known env (n.field ((start+1)+i)) rest[i]? := by
        simpa [Nat.add_assoc,Nat.add_comm 1] using all_ (i+1)
      exact ih (h.set j field) _ _ (by simpa using enough) tail

/-- A path is read through the same checked field steps as a borrow. -/
private theorem Matches.project (h : Matches env s v)
    (got : Reference.readPlace v i path = .ok x) :
    Known env (path.fieldsRev.foldr (fun j n => n.field j) s[i]!) (some x) := by
  obtain ⟨indirect,fields⟩ := path
  induction fields generalizing x with
  | nil =>
    obtain ⟨root,picked,hit⟩ := Result.bind_ok got
    obtain ⟨value,live,next⟩ := Result.bind_ok picked
    change Except.ok root = Except.ok x at hit
    cases Except.ok.inj hit
    cases indirect
    · cases Except.ok.inj next
      exact h.copy live
    · cases value <;> try contradiction
      cases Except.ok.inj next
      exact Known.reference.mp (h.copy live)
  | cons j js ih =>
    change Reference.readPlace v i (PlacePath.extend ⟨indirect,js⟩ [j]) = .ok x at got
    rw [Reference.readPlace_extend] at got
    obtain ⟨parent,found,taken⟩ := Result.bind_ok got
    have kids := (ih found).field j
    cases parent <;> try contradiction
    rename_i vs
    change Known env _ vs[j]? at kids
    obtain ⟨value,atField,next⟩ := Result.bind_ok taken
    change Except.ok value = Except.ok x at next
    cases Except.ok.inj next
    dsimp only at atField
    cases row : vs[j]? <;> simp [row] at atField
    rw [row,Except.ok.inj atField] at kids
    exact kids


/-- Every successful unpack has the arity of the declared product. -/
def Shaped (op : Op) (values : Reference.Slots) : Prop :=
  ∀ src ids vs, op = .unpack src ids → Reference.liveAt values src = .ok (.record vs) → ids.length ≤ vs.length

private theorem Matches.transport (h : Matches env s v) (shape : Shaped op v)
    (raw : Reference.runOp policy v mem op = .ok out) (built : Control.transport s op = some names) :
    out.ok = true ∧ Matches env names out.slots := by
  unfold Control.transport at built
  split at built <;> try contradiction
  all_goals cases Option.some.inj built
  · cases Except.ok.inj raw
    exact ⟨rfl,h.set _ (.literal _ _)⟩
  · obtain ⟨x,read,next⟩ := Result.bind_ok raw
    cases Except.ok.inj next
    obtain ⟨value,live,read⟩ := Result.bind_ok read
    cases value <;> try contradiction
    cases Except.ok.inj read
    exact ⟨rfl,h.set _ (h.copy live)⟩
  · obtain ⟨_,read,next⟩ := Result.bind_ok raw
    obtain ⟨_,live,read⟩ := Result.bind_ok read
    cases Except.ok.inj read
    cases Except.ok.inj next
    exact ⟨rfl,h.set _ (h.copy live)⟩
  · obtain ⟨_,live,next⟩ := Result.bind_ok raw
    cases Except.ok.inj next
    exact ⟨rfl,(h.set _ (Known.opaque env none)).set _ (h.copy live)⟩
  · obtain ⟨_,read,next⟩ := Result.bind_ok raw
    obtain ⟨_,live,read⟩ := Result.bind_ok read
    cases Except.ok.inj read
    cases Except.ok.inj next
    exact ⟨rfl,h.set _ (h.project live)⟩
  · obtain ⟨_,live,next⟩ := Result.bind_ok raw
    cases Except.ok.inj next
    exact ⟨rfl,h.set _ (Known.reference.mpr (h.project live))⟩
  · obtain ⟨_,live,next⟩ := Result.bind_ok raw
    cases Except.ok.inj next
    exact ⟨rfl,(h.clear _).set _ (h.pack live)⟩
  · obtain ⟨item,live,next⟩ := Result.bind_ok raw
    cases item <;> try contradiction
    cases Except.ok.inj next
    refine ⟨rfl,(h.set _ (Known.opaque env none)).unpack _ _ 0 (shape _ _ _ rfl live) ?_⟩
    intro i
    simpa [child,bare] using (h.copy live).field i

theorem primitive_step (h : Matches env t.active.slots s)
    (shape : Shaped op s) (raw : Reference.runOp policy s mem op = .ok out) :
    ∃ choices next, primitive t op y z track = .silent choices ∧ next ∈ choices ∧
      next = t.move (if out.ok then y else z) next.active.slots ∧
      Matches env next.active.slots out.slots := by
  cases built : transport t.active.slots op with
  | some next =>
    obtain ⟨ok,match_⟩ := h.transport shape raw built
    rw [ok,primitive,built]
    refine ⟨_,_,rfl,List.mem_cons_self,rfl,?_⟩
    change Matches env (if track then next else keep _ _ true) _
    split
    · exact match_
    · simpa [ok] using h.keep raw
  | none =>
    have rest := h.keep raw
    simp only [primitive,built]
    cases ok : out.ok <;> rw [ok] at rest
    · exact ⟨_,_,rfl,List.mem_cons_of_mem _ List.mem_cons_self,rfl,rest⟩
    · exact ⟨_,_,rfl,List.mem_cons_self,rfl,rest⟩

end Vive.Core.Effects.Control
