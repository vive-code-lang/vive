import Vive.Core.ConservedFacts
import Vive.Core.RangeBounds
import Vive.Core.Range.Search

namespace Vive.Core.Conserved

structure Config where
  storage : Nat
  first : Nat
  middle : Nat
  stop : Nat
  left : Nat
  right : Nat
  out : Nat
  deriving DecidableEq

def Config.words (p : Config) : List Nat := [p.first,p.middle,p.stop,p.left,p.right,p.out]
def Config.slots (p : Config) := p.storage :: p.words
def Config.cursor (p : Config) : Cursor → Nat
  | .left => p.left | .right => p.right | .out => p.out

def Config.startAt (p : Config) : Cursor → Nat
  | .right => p.middle | _ => p.first

inductive Source where
  | copy (i : Nat) | increment (i : Nat) | other

def Source.bin : Bin → Arg → Arg → Source
  | .add,.reg i,.lit n | .add,.lit n,.reg i => if n == 1 then .increment i else .other
  | _,_,_ => .other

def Config.write (p : Config) (d : Nat) (source : Source) : Event :=
  if !p.slots.contains d then .keep
  else match [Cursor.left,.right,.out].find? (fun c => d == p.cursor c) with
    | some c => match source with
      | .copy i => if i == p.startAt c then .start c else .forget
      | .increment i => if i == d then .inc c else .forget
      | .other => .forget
    | none => .forget

def isReg (i : Nat) : Arg → Bool
  | .reg j => j == i
  | _ => false

def Config.below (p : Config) (a b : Arg) : Event :=
  if isReg p.left a && isReg p.middle b then .leftTest else
  if isReg p.right a && isReg p.stop b then .rightTest else .keep

def Config.compare (p : Config) (fn : Cmp) (a b : Arg) (ok : Bool) : Event :=
  match (fn.edge ok).strictOperands? a b with
  | some (lo,hi) => p.below lo hi
  | none => .keep

def Config.event (p : Config) (ok : Bool) : Op → Event
  | .set d (.reg i) => p.write d (.copy i)
  | .set d _ | .select _ d .. => p.write d .other
  | .bin fn d a b => p.write d (Source.bin fn a b)
  | .cmp fn a b => p.compare fn a b ok
  | .load d .. => if ok then p.write d .other else .keep
  | .store d .. => if p.words.contains d then .forget else .keep
  | .call _ _ args _ => if args.any p.slots.contains then .forget else .keep
  | _ => .forget

def Config.edges (p : Config) (i : Instr) :=
  Analysis.FlowGraph.coalesce <| i.mapEdges .keep p.event

def Config.graph (p : Config) (proc : CheckedProc) := proc.code.map p.edges
abbrev Step (g : Analysis.FlowGraph Event) := g.Step Event.permits

private def Config.solve (p : Config) (proc : CheckedProc) :=
  Analysis.forward proc.code.size [Fact.fit] join
    (Analysis.FlowGraph.transfer (p.graph proc) (fun _ => Event.apply))

structure Plan (proc : CheckedProc) where
  config : Config
  distinct : config.slots.Nodup
  table : Array (Option Facts)
  closed : config.solve proc = some table

def Plan.admits (p : Plan proc) (pc owner : Nat) (idx : Arg) :=
  owner == p.config.storage && isReg p.config.out idx && (p.table[pc]?).join.any inside

private def copy : Instr → Option (Nat × Nat)
  | .step (.set d (.reg i)) .. => some (d,i) | _ => none

private def store : Instr → Option (Nat × Nat)
  | .step (.store s (.reg i) _) .. => some (s,i) | _ => none

private def increments (code : Array Instr) (i : Nat) := code.any fun ins => match ins with
  | .step (.bin fn d a b) .. => match Source.bin fn a b with
    | .increment j => d == i && i == j
    | _ => false
  | _ => false

private def candidates (proc : CheckedProc) : List {c : Config // c.slots.Nodup} := Id.run do
  let code := proc.code
  let stores := Range.Search.pairs code store
  if stores.isEmpty then return []
  let mut found := []
  let copies := Range.Search.pairs code copy
  let tests := Range.Search.pairs code Range.indexLimit?
  let live := fun i ty => (proc.decl.args[i]?).any fun s => s.live && s.ty == ty
  for (storage,out) in stores do
    if !live storage .owner || !increments code out then continue
    for (dst,first) in copies do
      if dst != out || !live first .word then continue
      for (left,middle) in tests do
        if !copies.contains (left,first) || !live middle .word || !increments code left then continue
        for (right,stop) in tests do
          if !copies.contains (right,middle) || !live stop .word || !increments code right then continue
          let cfg := Config.mk storage first middle stop left right out
          if distinct : cfg.slots.Nodup then
            found := ⟨cfg,distinct⟩ :: found
            if found.length == Range.Search.limit then return found
  return found

/-- Under middle ≤ stop, testing stop against a storage also covers its
    middle test. All other input guards remain in the full version. -/
def Config.fullGuards (p : Config) (guards : List (Nat × Nat)) :=
  (guards.filter (fun (s,i) => !(i == p.middle && guards.contains (s,p.stop)))) ++ [(p.storage,p.stop)]

/-- Reuse a procedure's existing multi-limit dispatch. The extra ordered
    entry test can license only the stores justified by the checked CFG. -/
def select (proc : CheckedProc) (ranges : Range.Plan proc) : Option (Plan proc) := do
  guard (Range.outlinesFallback ranges.guards)
  (candidates proc).findSome? fun ⟨cfg,distinct⟩ => do
    match closed : cfg.solve proc with
    | some table =>
      let p : Plan proc := ⟨cfg,distinct,table,closed⟩
      guard <| Range.Search.anySite proc.code fun pc ins =>
        (store ins).any fun (s,i) => p.admits pc s (.reg i)
      return p
    | none => none

end Vive.Core.Conserved
