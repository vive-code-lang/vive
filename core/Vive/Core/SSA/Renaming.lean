-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.FrameTree
import Vive.Core.SSA.Saved

/-! Propagate slot definitions in sparse frames and construct a join's
    parameter columns when an operand needs them. -/
namespace Vive.Core.SSA.Builder

/-- A pending cell refers to a block whose predecessors are still being
    visited. A join cell refers to a parameter that can be constructed
    from the incoming edges if a later instruction needs this slot. -/
private inductive Cell where
  | entry
  | pending (pc : Nat)
  | join (pc : Nat)
  | value (v : Value)
  deriving DecidableEq

@[inline] private def Cell.read (cfg : CFG) (i : Nat) : Cell → Value
  | .entry => if cfg.entry[i]! then .input i else .vacant
  | .pending pc | .join pc => .param pc i
  | .value v => v

private abbrev rank (keys : Array Nat) (i : Nat) := keys[i]?.getD 0

/-- Number the mutable slots that an instruction reads. A wide frame
    with a few demanded slots uses short paths, and writes to slots
    that are never read do not enter the tree. -/
private structure Positions where
  keys : Array Nat
  count : Nat
  bound : ∀ i, rank keys i ≤ count
  unique : ∀ i j, rank keys i ≠ 0 → rank keys i = rank keys j → i = j

private theorem rank_nil (n i : Nat) : rank (Array.replicate n 0) i = 0 := by
  simp only [rank,Array.getElem?_replicate]
  split <;> rfl

private theorem rank_set (a : Array Nat) (v : Nat) (h : k < a.size) (i : Nat) :
    rank (a.set k v h) i = if i = k then v else rank a i := by
  by_cases eq : i = k
  · subst i; simp [rank,h]
  · simp [rank,eq,Ne.symm eq]

@[inline] private def Positions.add (p : Positions) (k : Nat) : Positions :=
  if h : k < p.keys.size ∧ rank p.keys k = 0 then
    ⟨p.keys.set k (p.count+1) h.1,p.count+1,
     by intro i; rw [rank_set]; split <;> have := p.bound i <;> omega,
     by
       intro i j live same
       rw [rank_set] at live
       simp only [rank_set] at same
       by_cases ik : i = k <;> by_cases jk : j = k
       all_goals simp only [ik,jk,↓reduceIte] at live same
       all_goals first | exact p.unique i j live same | (have := p.bound i; have := p.bound j; omega)⟩
  else p

private def Positions.build (cfg : CFG) : Positions := Id.run do
  let mut p : Positions := ⟨Array.replicate cfg.entry.size 0,0,by simp [rank_nil],by simp [rank_nil]⟩
  -- Give early positions to slots with repeated reads. This keeps
  -- frequently accessed loop counters near the root of a wide frame.
  let mut seen := Array.replicate cfg.entry.size false
  let mut firstReads := []
  for e in cfg.effects do
    for i in e.reads do
      unless cfg.fixedInputs[i]! do
        if seen[i]! then p := p.add i
        else
          seen := seen.set! i true
          firstReads := i :: firstReads
  for i in firstReads do p := p.add i
  return p

private structure Numbered extends CFG where
  positions : Positions

private instance : Coe Numbered CFG := ⟨Numbered.toCFG⟩
private abbrev Numbered.key (c : Numbered) (slot : Nat) := rank c.positions.keys slot

/-- Position zero identifies the source of untouched slots. A write
    changes only the path to its own position. -/
private abbrev Row := FrameTree Cell

@[inline] private def Row.cell (t : Row) (cfg : Numbered) (i : Nat) := t.get (cfg.key i)
@[inline] private def Row.write (t : Row) (cfg : Numbered) (i : Nat) (v : Cell) : Row :=
  let k := cfg.key i
  if k = 0 then t else t.set k v

private theorem Row.cell_write (t : Row) (cfg : Numbered) (i j : Nat) (v : Cell) (live : cfg.key j ≠ 0) :
    (t.write cfg i v).cell cfg j = if i = j then v else t.cell cfg j := by
  by_cases ij : i = j
  · subst i; simp [write,cell,live]
  have ne : cfg.key i ≠ cfg.key j := fun h => ij (cfg.positions.unique j i live h.symm).symm
  unfold write cell
  dsimp only
  split <;> simp [ij,ne]

/-- The completed block can later supply any name proved at its site
    in place of the provisional parameter. -/
private def Cell.denotes (cfg : Numbered) (i : Nat) (v : Value) : Cell → Prop
  | .pending pc => Named cfg pc i v
  | tag => tag.read cfg i = v

private theorem Cell.denotes_read {cfg : Numbered} (t : Cell) : t.denotes cfg i (t.read cfg i) := by
  cases t <;> first | rfl | exact .parameter

private abbrev Supports (cfg : Numbered) (row : Row) (holds : Nat → Value → Prop) :=
  ∀ i v, cfg.key i ≠ 0 → (row.cell cfg i).denotes cfg i v → holds i v

private abbrev Frame (cfg : Numbered) (pc : Nat) := {row : Row // Supports cfg row (Named cfg pc)}
private abbrev Output (cfg : Numbered) (e : Edge) := {row : Row // Supports cfg row (Incoming cfg e)}

@[inline] private def Frame.read (f : Frame cfg pc) (i : Nat) : Name cfg pc i :=
  if live : cfg.key i ≠ 0 then ⟨_,f.property i _ live (Cell.denotes_read _)⟩
  else if fixed : cfg.fixedInputs[i]! then ⟨.input i,.fixed fixed⟩
  else ⟨_,.parameter⟩

@[inline] private def Frame.provisional (cfg : Numbered) (pc : Nat) : Frame cfg pc :=
  ⟨.uniform (.pending pc),fun _ _ _ h => h⟩

@[inline] private def Frame.value (f : Frame cfg pc) : Definition → Value
  | .value v => v
  | .copy s => (f.read s).val

/-- Copies read the input frame. The first matching write in the
    effect list supplies the slot’s definition on the chosen exit. -/
@[inline] private def Frame.update (f : Frame cfg pc) (ws : List (Nat × Definition)) : Row :=
  ws.foldr (fun (i,d) t => t.write cfg i (.value (f.value d))) f.val

@[inline] private def Frame.patch (f : Frame cfg pc) : (ws : List (Nat × Definition)) → {t : Row // t = f.update ws}
  | [] => ⟨f.val,rfl⟩
  | [(i,d)] => ⟨f.val.write cfg i (.value (f.value d)),rfl⟩
  | ws => ⟨f.update ws,rfl⟩

private theorem Frame.updated (f : Frame cfg pc) (ws : List (Nat × Definition)) (i : Nat) (live : cfg.key i ≠ 0) :
    (f.update ws).cell cfg i = ((ws.lookup i).map (Cell.value ∘ f.value)).getD (f.val.cell cfg i) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨k,d⟩ := w
    change (Row.write (f.update rest) cfg k _).cell cfg i = _
    rw [Row.cell_write _ _ _ _ _ live]
    by_cases eq : k = i
    · subst k; simp [Cell.read]
    · simpa [eq,beq_false_of_ne (Ne.symm eq),List.lookup_cons] using ih

@[inline] private def Frame.output (f : Frame cfg pc) (e : Exit) : Output cfg (.from pc e) :=
  let patch := f.patch (cfg.effects[pc]!.changes e)
  ⟨patch.val,by
    intro i v live origin
    rw [patch.property,Frame.updated _ _ _ live,SiteEffects.lookup_changes] at origin
    cases h : cfg.effects[pc]!.definition e i with
    | none => rw [h] at origin; exact .kept h (f.property i v live origin)
    | some d =>
      rw [h] at origin
      change f.value d = v at origin
      rw [←origin]
      cases d with
      | value v => exact .write h
      | copy s => exact .copied h (f.read s).property⟩

private structure Frames (cfg : Numbered) where
  rows : Array (Option Row)
  valid : ∀ pc t, rows[pc]?.join = some t → Supports cfg t (Named cfg pc)

@[inline] private def Frames.get (fs : Frames cfg) (pc : Nat) : Frame cfg pc :=
  match h : fs.rows[pc]?.join with
  | none => .provisional cfg pc
  | some f => ⟨f,fs.valid pc f h⟩

/-- Replace the provisional cells inherited from a completed header,
    preserving writes made in its body. This lets the next loop reuse
    those definitions when several exits meet. -/
private def Frame.seal (f : Frame cfg pc) (parent : Frame cfg k) : Frame cfg pc :=
  let fill := FrameTree.fill (.pending k) f.val parent.val
  ⟨fill.val,by
    intro i v live h
    have ok := fill.property (cfg.key i)
    change _ = if f.val.cell cfg i = .pending k then parent.val.cell cfg i else f.val.cell cfg i at ok
    change (fill.val.get (cfg.key i)).denotes cfg i v at h
    rw [ok] at h
    apply f.property i v live
    split at h
    · rename_i origin
      rw [origin]
      exact parent.property i v live h
    · exact h⟩

@[inline] private def Frames.resolved (fs : Frames cfg) (pc : Nat) : Frame cfg pc :=
  let f := fs.get pc
  match f.val.root with
  | .pending k =>
    if k == pc then f else
    let parent := fs.get k
    if parent.val.root == .pending k then f else f.seal parent
  | _ => f

@[inline] private def Frames.output (fs : Frames cfg) (resolve : Bool) : (e : Edge) → Output cfg e
  | .entry => ⟨.uniform .entry,by intro i v _ eq; cases eq; exact .entry⟩
  | .from pc e => (if resolve then fs.resolved pc else fs.get pc).output e

private def Shared (pc : Nat) (key : α → Cell) (seen : List α) (v : Cell) : Prop :=
  v = .join pc ∨ (∃ e ∈ seen, key e = v) ∧ ∀ e ∈ seen, key e = v ∨ key e = .pending pc

private theorem Shared.add (m : Shared pc key seen x) (prev : p ∈ seen)
    (merge : FrameTree.Choice (.join pc) (.pending pc) (key p) x (key e) v) : Shared pc key (e::seen) v := by
  cases merge with
  | defer => exact .inl rfl
  | keep ok =>
    rcases m with bad | ⟨⟨k,h,v⟩,all⟩
    · exact .inl bad
    refine .inr ⟨⟨k,by simp [h],v⟩,List.forall_mem_cons.mpr ⟨?_,all⟩⟩
    rcases ok with cur | loop | old
    · exact .inl cur
    · exact .inr loop
    · exact old ▸ all p prev
  | take old =>
    rcases m with bad | ⟨_,all⟩
    · simp [old] at bad
    refine .inr ⟨⟨e,by simp,rfl⟩,List.forall_mem_cons.mpr ⟨.inl rfl,?_⟩⟩
    exact fun k hit => .inr ((all k hit).elim (·.trans old) id)

private abbrev Sources (cfg : Numbered) := (e : Edge) → Output cfg e

private abbrev Agrees (edge : Sources cfg) (pc : Nat) (seen : List Edge) (row : Row) :=
  ∀ i, Shared pc (fun e => (edge e).val.cell cfg i) seen (row.cell cfg i)

/-- Where the next edge repeats the last one's sources, keep what is
    already known. The prefix of visited edges is only used in the proof. -/
@[specialize] private def Sources.gather (edge : Sources cfg) (pc : Nat) (old row : Row) (es : List Edge) :
    {t : Row // ∀ prev seen, old = (edge prev).val → Agrees edge pc (prev::seen) row →
      Agrees edge pc (es.reverse ++ prev::seen) t} :=
  match es with
  | [] => ⟨row,fun _ _ _ prior => prior⟩
  | e :: rest =>
    let out := edge e
    let loop := row.root == .pending pc || out.val.root == .pending pc
    -- Different origins have no shared default. The column walk can
    -- compare their individual definitions when a slot is needed.
    if !loop && row.root != out.val.root then
      ⟨.uniform (.join pc),fun _ _ _ _ _ => .inl rfl⟩
    else
    let t := FrameTree.merge (.join pc) (.pending pc) old row out.val
    let last := gather edge pc out.val t.val rest
    ⟨last.val,by
      intro prev seen eq prior
      have next : Agrees edge pc (e::prev::seen) t.val := fun i =>
        Shared.add (prior i) List.mem_cons_self (by
          have choice := t.property (cfg.key i)
          simp only [eq] at choice
          exact choice)
      simpa [List.append_assoc] using last.property e (prev::seen) rfl next⟩

private theorem Agrees.named (edge : Sources cfg) (pc : Nat)
    (row : Row) (valid : Agrees edge pc cfg.predecessors[pc]!.reverse row) (i : Nat) (v : Value)
    (live : cfg.key i ≠ 0) (read : (row.cell cfg i).denotes cfg i v) : Named cfg pc i v := by
  rcases valid i with param | ⟨⟨k,hit,one⟩,all⟩
  · rw [param] at read
    change Value.param pc i = v at read
    rw [←read]; exact .parameter
  let take := fun e => (edge e).val.cell cfg i == row.cell cfg i
  refine .common take ⟨k,List.mem_reverse.mp hit,by simp [take,one]⟩ ?_
  intro e mem
  apply (edge e).property i _ live
  simp only [take,beq_iff_eq]
  split
  · rename_i eq; rw [eq]; exact read
  · rename_i ne
    have prior : (edge e).val.cell cfg i = .pending pc := (all e (List.mem_reverse.mpr mem)).resolve_left ne
    rw [prior]
    exact Named.parameter

@[inline] private def Frames.compute (fs : Frames cfg) (pc : Nat) : Frame cfg pc :=
  match order : cfg.predecessors[pc]! with
  | [] => ⟨.uniform (.value .vacant),by intro i v _ eq; cases eq; exact .orphan order⟩
  | [e] =>
    let out := fs.output true e
    ⟨out.val,fun i v live h => .sole order (out.property i v live h)⟩
  | e :: rest =>
    -- Later instructions may need the whole frame. At a return with
    -- fewer reads than edges, let the column walk resolve those reads.
    let full := cfg.hasSuccessor pc || cfg.effects[pc]!.reads.length ≥ cfg.predecessors[pc]!.length
    let edge : Sources cfg := fs.output full
    let out := edge e
    let last := Sources.gather edge pc out.val out.val rest
    have first : Agrees edge pc [e] out.val := by simp [Agrees,Shared,out]
    have ok : Agrees edge pc cfg.predecessors[pc]!.reverse last.val := by
      simpa [order] using last.property e [] rfl first
    ⟨last.val,Agrees.named edge pc last.val ok⟩

@[inline] private def Frames.put (fs : Frames cfg) (pc : Nat) (f : Frame cfg pc) : Frames cfg :=
  ⟨fs.rows.setIfInBounds pc (some f.val),by
    intro k v hit
    by_cases same : k = pc
    · subst k
      rw [Array.getElem?_setIfInBounds] at hit
      simp at hit
      split at hit <;> simp_all
      subst v
      exact f.property
    exact fs.valid k v (by simpa [Array.getElem?_setIfInBounds,same,Ne.symm same] using hit)⟩

private def Frames.start (cfg : Numbered) : Frames cfg :=
  ⟨Array.replicate cfg.effects.size none,by
    intro k v h
    rw [Array.getElem?_replicate] at h
    split at h <;> simp at h⟩

private instance : Nonempty (Frames cfg) := ⟨Frames.start cfg⟩

/-- Visit predecessors before reading their outputs. A provisional row
    breaks the cycles in this traversal. -/
private inductive Visit where
  | need (pc : Nat)
  | put (pc : Nat)

@[inline] private def Frames.dependencies (fs : Frames cfg) (pc : Nat) :=
  (cfg.predecessors[pc]!).foldl (fun work e =>
    match e with
    | .entry => work
    | .from k _ => if (fs.rows[k]?.join).isSome then work else Visit.need k :: work) []

private partial def Frames.walk (fs : Frames cfg) : List Visit → Frames cfg
  | [] => fs
  | .put pc :: rest => walk (fs.put pc (fs.compute pc)) rest
  | .need pc :: rest =>
    if (fs.rows[pc]?.join).isSome then walk fs rest else
    match fs.dependencies pc with
    | [] => walk (fs.put pc (fs.compute pc)) rest
    | back => walk (fs.put pc (.provisional cfg pc)) (back ++ .put pc :: rest)

@[inline] private def Frames.ensure (fs : Frames cfg) (pc : Nat) : Frames cfg :=
  if (fs.rows[pc]?.join).isSome then fs else
  match fs.dependencies pc with
  | [] => fs.put pc (fs.compute pc)
  | back =>
    -- If the request began in a loop body, let its header receive
    -- the provisional parameter on the first returning edge.
    let fs := if cfg.predecessors[pc]! matches [_] then fs else fs.put pc (.provisional cfg pc)
    fs.walk (back ++ [.put pc])

/-- Read a single column from the original predecessor frames, keeping
    any provisional header names on which its inputs depend. -/
private def Frames.incoming (fs : Frames cfg) (i : Nat) : (e : Edge) → InputName cfg e i
  | .entry => ⟨_,.entry⟩
  | .from pc exit =>
    match found : cfg.effects[pc]!.definition exit i with
    | some (.value v) => ⟨v,.write found⟩
    | some (.copy s) => ⟨_,.copied found ((fs.get pc).read s).property⟩
    | none => ⟨_,.kept found ((fs.get pc).read i).property⟩

private abbrev Column (cfg : Numbered) := {p : Parameter // Supplied cfg p}

private def Frames.column (fs : Frames cfg) (pc i : Nat) : Column cfg :=
  let edges := cfg.predecessors[pc]!
  let rows := edges.map fun e => (e,(fs.incoming i e).val)
  have order : rows.map Prod.fst = edges := by simp [rows,Function.comp_def]
  have supplied : Supplied cfg (Parameter.pack (.param pc i) (rows.map Prod.fst) rows.length rows) :=
    .pack pc i rows order (by
      rintro e v hit
      obtain ⟨k,_,eq⟩ := List.mem_map.mp hit
      cases eq
      exact (fs.incoming i e).property)
  ⟨Parameter.pack (.param pc i) edges rows.length rows,by rw [order] at supplied; exact supplied⟩

private structure Collected (cfg : Numbered) where
  columns : Parameters cfg := Parameters.empty
  names : Stored cfg := Stored.empty 0

private instance : Inhabited (Collected cfg) := ⟨{}⟩

private inductive Demand (cfg : Numbered) where
  | want (key : Value)
  | put (column : Column cfg)

/-- Keep a parameter's own name while visiting its inputs, so that a
    recursive use finds the column already in progress. Emit it after
    visiting its dependencies. -/
private partial def Collected.visit (fs : Frames cfg) (c : Collected cfg) : List (Demand cfg) → Collected cfg
  | [] => c
  | .put col :: rest => visit fs {c with columns := c.columns.push col.val col.property} rest
  | .want key@(.param pc i) :: rest =>
    if c.names.val[pc]![i]? == some key then visit fs c rest else
    let column := fs.column pc i
    let work := column.val.inputs.foldl (fun work v =>
      if v matches .param .. then .want v :: work else work) (.put column :: rest)
    let names := c.names.record pc i ⟨_,.parameter⟩
    visit fs {c with names} work
  | .want _ :: rest => visit fs c rest

private def Collected.record (fs : Frames cfg) (c : Collected cfg) (pc i : Nat) (v : Name cfg pc i) : Collected cfg :=
  let c := if v.val matches .param .. then c.visit fs [.want v.val] else c
  if (c.names.val[pc]![i]?).isSome then c else {c with names := c.names.record pc i v}

/-- Save the names used by instructions and materialize their parameter
    dependencies. After substitution a copy can use its original home
    if both slots still carry that value. -/
def nameValues (src : CFG) : Renamed src × Parameter.Batch := Id.run do
  let cfg := Numbered.mk src (Positions.build src)
  if cfg.positions.count == 0 then
    let empty : Parameters cfg := .empty
    return ((Stored.empty cfg.effects.size).rename empty.simplify,empty.batch)
  let mut fs := Frames.start cfg
  let mut c : Collected cfg := {names := Stored.empty cfg.effects.size}
  let mut homeUses := #[]
  for h : pc in [:cfg.effects.size] do
    for i in cfg.effects[pc].reads do
      if cfg.key i == 0 then continue
      fs := fs.ensure pc
      let v := (fs.get pc).read i
      c := c.record fs pc i v
      if (v.val matches .param ..) || v.val.home?.any (fun o => o != i && !cfg.fixedInputs[o]!) then
        homeUses := homeUses.push (pc,i,v.val)
  let count := c.columns.val.size
  let first := c.columns.simplify
  for (pc,i,v) in homeUses do
    let value := first.table.resolveParameter v
    if let some other := value.home? then
      if i != other && !cfg.fixedInputs[other]! then
        c := c.record fs pc other ((fs.get pc).read other)
  let a := if c.columns.val.size == count then first else c.columns.simplify
  let values := c.names.rename a
  let ps := c.columns.batch
  let params := if a.table.isEmpty then ps else ps.rename a.table.contains a.table.resolveParameter
  return (values,params)

end Vive.Core.SSA.Builder
