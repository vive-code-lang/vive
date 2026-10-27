import Vive.Values.CursorFacts
import Vive.Values.RangeReference

namespace Vive.Values.CursorBounds

structure Config where
  source : Nat
  cursor : Nat
  index : Nat
  limit : Nat
  length : Nat
  deriving DecidableEq

def Config.slots (c : Config) := [c.source, c.cursor, c.index, c.limit, c.length]

def Config.preserves (c : Config) (changed : Option (List Nat)) : Event :=
  if changed.any (fun ds => ds.all fun i => !c.slots.contains i) then .keep else .forget

def Config.compare (c : Config) (fn : Cmp) (a b : Arg) (ok : Bool) : Event :=
  let pair := match fn, a, b, ok with
    | .lt, .reg i, .reg j, true | .le, .reg j, .reg i, false => some (i,j)
    | _, _, _, _ => none
  match pair with
  | some (i,j) =>
    if i == c.index && j == c.limit then .test else
    if i == c.limit && j == c.length then .limitTest else .keep
  | none => .keep

/-- Unknown writes abandon the observations. A checked cursor transfer and
    an ordinary integer increment each have their own local transfer rule. -/
def Config.event (c : Config) (ok : Bool) (op : Op) : Event :=
  match op with
  | .len d src =>
    if d == c.length && src == c.source then .measure else c.preserves (Range.writtenSlots ok op)
  | .compactOpen dst src start =>
    if dst == c.cursor && src == c.source && start == .lit 0 then .opened else .forget
  | .set d (.lit n) =>
    if d == c.index && n == 0 then .zero else c.preserves (Range.writtenSlots ok op)
  | .bin .add d (.reg i) (.lit n) | .bin .add d (.lit n) (.reg i) =>
    if d == c.index && i == c.index && n == 1 then .increment else c.preserves (Range.writtenSlots ok op)
  | .cmp fn a b => c.compare fn a b ok
  | .compactNext cursor dst =>
    if cursor == c.cursor && !c.slots.contains dst then
      if ok then .next else .keep
    else .forget
  | .compactKeep cursor src =>
    if cursor == c.cursor && !c.slots.contains src then .keep else .forget
  | .compactLast dst _ => c.preserves (some (if ok then [dst] else []))
  | _ => c.preserves (Range.writtenSlots ok op)

def Config.edges (c : Config) : Instr → List (Nat × Event)
  | .jump dst => [(dst,.keep)]
  | .step op yes no => [(yes,c.event true op),(no,c.event false op)]
  | _ => []

def Config.graph (c : Config) (proc : CheckedProc) := proc.code.map c.edges

def Step (g : Array (List (Nat × Event))) (pc : Nat) (s : State) (dst : Nat) (t : State) :=
  ∃ e, (dst,e) ∈ g[pc]?.getD [] ∧ e.permits s t

private def advance (g : Array (List (Nat × Event))) (pc : Nat) (fs : Facts) :=
  (g[pc]?.getD []).map fun (dst,e) => (dst,e.apply fs)

def Config.solve (c : Config) (proc : CheckedProc) :=
  Optimize.forward proc.code.size [] join (advance (c.graph proc))

structure Certificate (proc : CheckedProc) where
  config : Config
  distinct : config.slots.Nodup
  inFrame : config.slots.all (fun i => i < proc.decl.slots.length) = true
  table : Array (Option Facts)
  closed : config.solve proc = some table

def Certificate.admits (c : Certificate proc) (pc cursor : Nat) :=
  cursor == c.config.cursor && (c.table[pc]?).join.any inside

theorem Certificate.in_bounds {c : Certificate proc}
    (trace : Optimize.Visit (Step (c.config.graph proc)) start pc s)
    (hit : c.admits pc cursor = true) : s.read < s.cursorLength := by
  obtain ⟨fs, found, good⟩ := Optimize.facts_on_visit (meaning := Valid) c.closed (by simp [Valid])
    (fun h valid => beq_iff_eq.mp h ▸ join_right valid) (fun valid step => by
      obtain ⟨e, member, permitted⟩ := step
      exact ⟨_,List.mem_map.mpr ⟨(_,e),member,rfl⟩,e.apply_sound valid permitted⟩) trace
  change (c.table[pc]?).join = some fs at found
  have use := (Bool.and_eq_true_iff.mp hit).2
  simp only [found, Option.any_some] at use
  exact inside_sound good use

private def opened : Instr → Option (Nat × Nat)
  | .step (.compactOpen dst src (.lit 0)) .. => some (dst,src)
  | _ => none

private def measured : Instr → Option (Nat × Nat)
  | .step (.len dst src) .. => some (dst,src)
  | _ => none

private def compared : Instr → Option (Nat × Nat)
  | .step (.cmp .lt (.reg i) (.reg n)) .. | .step (.cmp .le (.reg n) (.reg i)) .. => some (i,n)
  | _ => none

private def candidates (code : List Instr) : List Config := Id.run do
  let measures := (code.filterMap measured).eraseDups
  let tests := (code.filterMap compared).eraseDups
  let mut found := []
  for (cursor,source) in (code.filterMap opened).eraseDups do
    for (length,buf) in measures do
      if buf != source then continue
      for (limit,stop) in tests do
        if stop != length then continue
        for (index,bound) in tests do
          if bound != limit then continue
          let cfg := Config.mk source cursor index limit length
          if cfg.slots.Nodup then
            found := cfg :: found
            if found.length == 8 then return found
  return found

abbrev Plan (proc : CheckedProc) := List (Certificate proc)

def Plan.admits (p : Plan proc) (pc cursor : Nat) := p.any (·.admits pc cursor)

/-- Candidate enumeration only bounds analysis cost. The independently closed
    forward table proves every accepted use, including all loop backedges. -/
def select (proc : CheckedProc) : Plan proc :=
  if proc.code.size > 96 || proc.decl.slots.length > 32 then [] else
  (candidates proc.code.toList).filterMap fun cfg =>
    if distinct : cfg.slots.Nodup then
      if bounded : cfg.slots.all (fun i => i < proc.decl.slots.length) = true then
      match closed : cfg.solve proc with
      | some table =>
        let cert : Certificate proc := ⟨cfg, distinct, bounded, table, closed⟩
        if proc.code.toList.zipIdx.any (fun (ins,pc) => match ins with
          | .step (.compactNext cursor _) .. => cert.admits pc cursor
          | _ => false) then some cert else none
      | none => none
      else none
    else none

end Vive.Values.CursorBounds
