import Vive.Values.ConservedFacts
import Vive.Values.RangeBounds

namespace Vive.Values.Conserved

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

def Config.compare (p : Config) : Cmp → Arg → Arg → Bool → Event
  | .lt,a,b,true => p.below a b
  | .le,a,b,false => p.below b a
  | _,_,_,_ => .keep

def Config.event (p : Config) (ok : Bool) : Op → Event
  | .set d (.reg i) => p.write d (.copy i)
  | .set d _ | .select _ d .. => p.write d .other
  | .bin fn d a b => p.write d (Source.bin fn a b)
  | .cmp fn a b => p.compare fn a b ok
  | .load d .. => if ok then p.write d .other else .keep
  | .store d .. => if p.words.contains d then .forget else .keep
  | .call _ _ args _ => if args.any p.slots.contains then .forget else .keep
  | _ => .forget

def Config.edges (p : Config) : Instr → List (Nat × Event)
  | .jump dst => [(dst,.keep)]
  | .step op yes no => [(yes,p.event true op),(no,p.event false op)]
  | _ => []

def Config.graph (p : Config) (proc : CheckedProc) := proc.code.map p.edges
def Step (g : Array (List (Nat × Event))) (pc : Nat) (s : State) (dst : Nat) (t : State) :=
  ∃ e, (dst,e) ∈ g[pc]?.getD [] ∧ e.permits s t

private def advance (g : Array (List (Nat × Event))) (pc : Nat) (fs : Facts) :=
  (g[pc]?.getD []).map fun (dst,e) => (dst,e.apply fs)

private def Config.solve (p : Config) (proc : CheckedProc) :=
  Optimize.forward proc.code.size [Fact.fit] join (advance (p.graph proc))

structure Plan (proc : CheckedProc) where
  config : Config
  distinct : config.slots.Nodup
  table : Array (Option Facts)
  closed : config.solve proc = some table

def Plan.admits (p : Plan proc) (pc owner : Nat) (idx : Arg) :=
  owner == p.config.storage && isReg p.config.out idx && (p.table[pc]?).join.any inside

theorem Plan.in_bounds {p : Plan proc} (fit : Fact.fit.holds start)
    (trace : Optimize.Visit (Step (p.config.graph proc)) start pc s)
    (hit : p.admits pc owner idx = true) : s.out.toNat < s.length := by
  have initial : Valid [.fit] start := by intro f h; simp only [List.mem_singleton] at h; exact h ▸ fit
  obtain ⟨fs,found,good⟩ := Optimize.facts_on_visit p.closed initial
    (fun h valid => beq_iff_eq.mp h ▸ join_right valid) (fun valid step => by
      obtain ⟨e,member,permitted⟩ := step
      exact ⟨_,List.mem_map.mpr ⟨(_,e),member,rfl⟩,e.apply_sound valid permitted⟩) trace
  change (p.table[pc]?).join = some fs at found
  have use := (Bool.and_eq_true_iff.mp hit).2
  simp only [found,Option.any_some] at use
  exact inside_sound good use

private def copy : Instr → Option (Nat × Nat)
  | .step (.set d (.reg i)) .. => some (d,i) | _ => none

private def bound : Instr → Option (Nat × Nat)
  | .step (.cmp .lt (.reg i) (.reg n)) .. | .step (.cmp .le (.reg n) (.reg i)) .. => some (i,n)
  | _ => none

private def store : Instr → Option (Nat × Nat)
  | .step (.store s (.reg i) _) .. => some (s,i) | _ => none

private def increments (code : List Instr) (i : Nat) := code.any fun ins => match ins with
  | .step (.bin fn d a b) .. => match Source.bin fn a b with
    | .increment j => d == i && i == j
    | _ => false
  | _ => false

private def candidates (proc : CheckedProc) (code : List Instr) : List Config := Id.run do
  let mut found := []
  let copies := (code.filterMap copy).eraseDups
  let tests := (code.filterMap bound).eraseDups
  let live := fun i ty => (proc.decl.args[i]?).any fun s => s.live && s.ty == ty
  for (storage,out) in (code.filterMap store).eraseDups do
    if !live storage .owner || !increments code out then continue
    for (dst,first) in copies do
      if dst != out || !live first .word then continue
      for (left,middle) in tests do
        if !copies.contains (left,first) || !live middle .word || !increments code left then continue
        for (right,stop) in tests do
          if !copies.contains (right,middle) || !live stop .word || !increments code right then continue
          let cfg := Config.mk storage first middle stop left right out
          if cfg.slots.Nodup then
            found := cfg :: found
            if found.length == 8 then return found
  return found

/-- Under middle ≤ stop, testing stop against a storage also covers its
    middle test. All other input guards remain in the full version. -/
def Config.fullGuards (p : Config) (guards : List (Nat × Nat)) :=
  (guards.filter (fun (s,i) => !(i == p.middle && guards.contains (s,p.stop)))) ++ [(p.storage,p.stop)]

/-- Reuse a procedure's existing multi-limit dispatch. The extra ordered
    entry test can license only the stores justified by the checked CFG. -/
def select (proc : CheckedProc) (ranges : Range.Plan proc) : Option (Plan proc) := do
  guard (Range.outlinesFallback ranges.guards)
  let code := proc.code.toList
  (candidates proc code).findSome? fun cfg => do
    if distinct : cfg.slots.Nodup then
      match closed : cfg.solve proc with
      | some table =>
        let p : Plan proc := ⟨cfg,distinct,table,closed⟩
        guard <| code.zipIdx.any fun (ins,pc) =>
          (store ins).any fun (s,i) => p.admits pc s (.reg i)
        return p
      | none => none
    else none

end Vive.Values.Conserved
