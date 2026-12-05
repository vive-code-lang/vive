-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Recipes
import Vive.Compiler.Correspondence.Physical
import Vive.Compiler.Correspondence.Alignment

namespace Vive.Compiler.Correspondence.Selection
open Core

/-- A declaration without a body supplies a provider contract only. -/
def importLeaf (m : Package.Member) : Package.Body :=
  {decl := {m.signature with nativeLeaf := some (.linked ⟨m.abi,m.withoutRefusal⟩)},
   code := #[], unwind := #[], occupied := #[], forgets := []}

def Inputs.read (src : Inputs) (n : String) :=
  src.definition n <|> (src.external n).map importLeaf

abbrev MemberSource (units : List Package.Unit) (n : String) (raw : Package.Body) :=
  ∃ u ∈ units, ∃ m ∈ u.members, m.signature.name = n ∧
    ((m.body = some raw ∧ SameContract m.signature raw.decl) ∨ (m.body = none ∧ raw = importLeaf m))

theorem external_member (h : (packages units).external n = some m) :
    ∃ u ∈ units, m ∈ u.members ∧ m.signature.name = n ∧ m.body = none := by
  obtain ⟨u,owner,found⟩ := List.exists_of_findSome?_eq_some h
  have contract := List.find?_some found
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at contract
  exact ⟨u,owner,List.mem_of_find?_eq_some found,contract⟩

theorem read_member (h : (packages units).read n = some raw) : MemberSource units n raw := by
  unfold Inputs.read at h
  cases original : (packages units).definition n with
  | some b =>
    simp [original] at h
    obtain ⟨u,owner,m,member,name,contract⟩ := package_member original
    subst b
    exact ⟨u,owner,m,member,name,.inl contract⟩
  | none =>
    simp [original] at h
    obtain ⟨m,picked,body⟩ := h
    obtain ⟨u,owner,member,name,absent⟩ := external_member picked
    exact ⟨u,owner,m,member,name,.inr ⟨absent,body.symm⟩⟩

abbrev Pool := Array (Array UInt8)

/-- The destination pool proposes addresses. No literal's bytes may
    change and every relocated address must denote the original bytes. -/
def relocate (pool : Pool) (s : Slot) : Slot :=
  match s.byteSource with
  | some (.literal l) =>
    let region := (pool.findIdx? (· == l.data)).getD pool.size
    {s with byteSource := some (.literal {l with region})}
  | _ => s

/-- The literal pool cannot witness the contents of a linked data symbol. -/
def Stored (pool : Pool) (s : Slot) : Prop :=
  match s.byteSource with
  | some (.literal l) => l.linked = none ∧ pool[l.region]? = some l.data
  | _ => True

instance : Decidable (Stored pool s) := by unfold Stored; split <;> infer_instance

theorem relocate_bytes (ok : Stored pool (relocate pool s)) (bytes : s.byteSource = some (.literal lit)) :
    ∃ region, (relocate pool s).byteSource = some (.literal {lit with region}) ∧ pool[region]? = some lit.data := by
  simp only [relocate,bytes,Stored] at *
  exact ⟨_,rfl,ok.2⟩

structure Context where
  source : Inputs
  linked : Checked
  named : Names
  pool : Pool
  keys : Recipe

def Context.callback (c : Context) (i : ProcInstance) (d : Proc) : Option (Option (String × List Ty)) :=
  d.callback.mapM fun (n,ts) =>
    (target c.source c.linked c.named (.ofCall n ts (d.params.zip i.types))).map fun s => (s,[])

def Context.frame (c : Context) (i : ProcInstance) (n : String) (raw : Package.Body)
    (cb : Option (String × List Ty)) (rows : Array (Nat × Instr)) : Proc :=
  let d := decl raw.decl i n
  let temps := (List.range (raw.code.filter snapshot).size).map fun j =>
    ({name := s!"(key snapshot {j})",ty := .word} : Slot)
  let body := rows.map fun (pc,_) => d.body[pc]?.getD {location := d.location, content := .text []}
  {d with locals := d.locals.map (relocate c.pool) ++ temps, callback := cb, body}

def Context.expansion (c : Context) := action c.keys c.source c.linked c.named

/-- A dead call can target a worker absent from the concrete instance
    graph. The placeholder preserves PC numbering and is never visited. -/
def materialize (raw : Array Instr) (pc : Nat) : Option Action → Result Action
  | some a => .ok a
  | none =>
    if (raw[pc]? matches some (.step (.call ..) ..)) && Alignment.unreachable raw pc then
      .ok ⟨[],.fault⟩
    else .error s!"unresolved source action {pc}"

def Context.actions (c : Context) (i : ProcInstance) (raw : Package.Body) : Result (Array Action) :=
  raw.code.mapIdxM fun pc ins => materialize raw.code pc (c.expansion i raw pc ins)

theorem materialize_omitted (h : materialize raw pc none = .ok placeholder) :
    (raw[pc]? matches some (.step (.call ..) ..)) ∧ ¬ Alignment.Live raw pc := by
  by_cases both : ((raw[pc]? matches some (.step (.call ..) ..)) && Alignment.unreachable raw pc) = true
  · obtain ⟨call,dead⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨call,Alignment.unreachable_sound dead⟩
  · simp only [materialize,both,↓reduceIte,reduceCtorEq] at h

/-- Check reachability again in the assembled graph, independently of
    the placement of prelude instructions. -/
def Implements (code : Array Instr) (pc : Nat) (action : Option Action) (can : Op → Bool := fun _ => true) : Prop :=
  match action with
  | some a => Sequence code pc a.last a.pre
  | none => Alignment.unreachable code pc can = true

instance : Decidable (Implements code pc a can) := by cases a <;> unfold Implements <;> infer_instance

theorem Implements.visited (h : Implements code pc a can) (live : Alignment.Live code pc can) :
    ∃ op, a = some op ∧ Sequence code pc op.last op.pre := by
  cases a with
  | some op => exact ⟨op,rfl,h⟩
  | none => exact False.elim (Alignment.unreachable_sound h live)

abbrev Faithful (c : Context) (i : ProcInstance) (raw : Package.Body) (q : CheckedProc) :=
  raw.decl.name = i.name ∧ raw.decl.params.length = i.types.length ∧
  (∀ s ∈ q.decl.locals, Stored c.pool s) ∧
  ∀ pc ∈ List.range raw.code.size, Implements q.code pc (c.expansion i raw pc raw.code[pc]!)

structure Original (c : Context) (i : ProcInstance) (raw : Package.Body) (q : CheckedProc) : Prop where
  selected : instanceOf c.named q.decl.name = some i
  read : c.source.read i.name = some raw
  authored : c.keys.library.findProc? q.decl.name = none
  callback : c.callback i raw.decl = some q.decl.callback
  faithful : Faithful c i raw q
  assembled : ∃ acts, c.actions i raw = .ok acts ∧
    q.decl = c.frame i q.decl.name raw q.decl.callback (layout acts) ∧ q.code = assemble acts

theorem Original.body_size (o : Original c i raw q) : q.decl.body.size = q.code.size := by
  obtain ⟨acts,_,frame,code⟩ := o.assembled
  rw [frame,code]
  simp [Context.frame,assemble]

def Origin (c : Context) (q : CheckedProc) :=
  (∃ i raw, Original c i raw q) ∨
    (instanceOf c.named q.decl.name = none ∧ c.keys.library.findProc? q.decl.name = some q)

def Context.worker (c : Context) (name : String) : Result {q // Origin c q} := do
  match selected : instanceOf c.named name, recipe : c.keys.library.findProc? name with
  | some i,none =>
    match found : c.source.read i.name with
    | none => throw s!"{i.name}: missing admitted body or opaque declaration"
    | some raw =>
      match callback : c.callback i raw.decl with
      | none => throw s!"{i.name}: callback selection differs"
      | some cb =>
        match built : c.actions i raw with
        | .error e => .error e
        | .ok acts =>
          let rows := layout acts
          let q := physical (c.frame i name raw cb rows) (rows.map Prod.snd)
            (.explicit raw.unwind) (raw.occupied.map Occupancy.narrow)
          if valid : Faithful c i raw q then
            return ⟨q,.inl ⟨i,raw,selected,found,recipe,callback,valid,acts,built,rfl,physical_code⟩⟩
          else throw s!"{i.name}: invalid selected instance, literal, or typed instruction"
  | none,some q =>
    have equal : q.decl.name = name := by
      rw [Checked.findProc?_eq] at recipe
      simpa using List.find?_some recipe
    return ⟨q,.inr (by rw [equal]; exact ⟨selected,recipe⟩)⟩
  | _,_ => throw s!"{name}: no unique origin for this worker"

theorem Original.instruction (o : Original c i raw q) (hit : raw.code[pc]? = some ins)
    (live : Alignment.Live q.code pc) :
    ∃ a, c.expansion i raw pc ins = some a ∧ Sequence q.code pc a.last a.pre := by
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp hit
  have proof := o.faithful.2.2.2 pc (List.mem_range.mpr bound)
  rw [getElem!_pos raw.code pc bound,eq] at proof
  exact proof.visited live

end Vive.Compiler.Correspondence.Selection
