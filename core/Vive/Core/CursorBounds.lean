import Vive.Core.CursorFacts
import Vive.Analysis.Flow.Graph
import Vive.Analysis.Flow.Solver
import Vive.Core.WrittenSlots
import Vive.Core.Range.Search

namespace Vive.Core.CursorBounds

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

def Config.edges (c : Config) (ins : Instr) := ins.mapEdges .keep c.event

def Config.graph (c : Config) (proc : CheckedProc) := proc.code.map c.edges

abbrev Step (g : Analysis.FlowGraph Event) := g.Step Event.permits

def Config.solve (c : Config) (proc : CheckedProc) :=
  Analysis.forward proc.code.size [] join
    (Analysis.FlowGraph.transfer (c.graph proc) (fun _ => Event.apply))

structure Certificate (proc : CheckedProc) where
  config : Config
  distinct : config.slots.Nodup
  inFrame : config.slots.all (fun i => i < proc.decl.slots.length) = true
  table : Array (Option Facts)
  closed : config.solve proc = some table

def Certificate.admits (c : Certificate proc) (pc cursor : Nat) :=
  cursor == c.config.cursor && (c.table[pc]?).join.any inside

private def opened : Instr → Option (Nat × Nat)
  | .step (.compactOpen dst src (.lit 0)) .. => some (dst,src)
  | _ => none

private def measured : Instr → Option (Nat × Nat)
  | .step (.len dst src) .. => some (dst,src)
  | _ => none

private def candidates (code : Array Instr) : List {c : Config // c.slots.Nodup} := Id.run do
  let cursors := Range.Search.pairs code opened
  if cursors.isEmpty then return []
  let measures := Range.Search.pairs code measured
  let tests := Range.Search.pairs code Range.indexLimit?
  let mut found := []
  for (cursor,source) in cursors do
    for (length,buf) in measures do
      if buf != source then continue
      for (limit,stop) in tests do
        if stop != length then continue
        for (index,bound) in tests do
          if bound != limit then continue
          let cfg := Config.mk source cursor index limit length
          if distinct : cfg.slots.Nodup then
            found := ⟨cfg,distinct⟩ :: found
            if found.length == Range.Search.limit then return found
  return found

abbrev Plan (proc : CheckedProc) := List (Certificate proc)

def Plan.admits (p : Plan proc) (pc cursor : Nat) := p.any (·.admits pc cursor)

/-- Candidate enumeration only bounds analysis cost. The independently closed
    forward table proves every accepted use, including all loop backedges. -/
def select (proc : CheckedProc) : Plan proc :=
  if !Range.Search.eligible proc then [] else
  (candidates proc.code).filterMap fun ⟨cfg,distinct⟩ =>
    if bounded : cfg.slots.all (fun i => i < proc.decl.slots.length) = true then
      match closed : cfg.solve proc with
      | some table =>
        let cert : Certificate proc := ⟨cfg,distinct,bounded,table,closed⟩
        if Range.Search.anySite proc.code (fun pc ins => match ins with
          | .step (.compactNext cursor _) .. => cert.admits pc cursor
          | _ => false) then some cert else none
      | none => none
    else none

end Vive.Core.CursorBounds
