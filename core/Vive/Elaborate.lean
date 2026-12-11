import Vive.Language.Check

namespace Vive.Elaborate

open Language (Instr Rules Program)

/-- Only procedure boundaries carry user-written types. Labels are positions in
    the body, with label zero as the entry. -/
structure SourceProc (T Op Cut : Type) where
  entry : T
  exits : T × T
  blocks : List (Instr Op Cut)

abbrev Source (T Op Cut : Type) := List (SourceProc T Op Cut)

structure Error where
  proc : Nat
  block : Option Nat
  reason : String
  primitive : Bool := false
  deriving Repr

private structure Work (T : Type) where
  types : Array (Option T)
  pending : List (Nat × T)

private def offer [DecidableEq T] (pid pc target : Nat) (incoming : T) (w : Work T) :
    Except Error (Work T) :=
  match w.types[target]? with
  | none => .error ⟨pid, some pc, s!"label {target} is outside this procedure", false⟩
  | some none =>
    .ok ⟨w.types.setIfInBounds target (some incoming), (target, incoming) :: w.pending⟩
  | some (some previous) =>
    if previous = incoming then .ok w
    else .error ⟨pid, some pc, s!"paths to label {target} disagree on its input type", false⟩

private def solve [DecidableEq T] (pid : Nat) (body : Array (Instr Op Cut))
    (successors : Nat → T → Instr Op Cut → Except Error (List (Nat × T))) :
    Nat → Work T → Except Error (Array (Option T))
  | 0, w => if w.pending.isEmpty then .ok w.types else .error ⟨pid, none, "unfinished worklist", false⟩
  | fuel + 1, w => do
    let (pc, t) :: rest := w.pending | return w.types
    let some instr := body[pc]? | throw ⟨pid, some pc, "missing instruction", false⟩
    let edges ← successors pc t instr
    let next ← edges.foldlM (fun w (target, ty) => offer pid pc target ty w) {w with pending := rest}
    solve pid body successors fuel next

private def edges (r : Rules T Op Cut) (procs : Array (SourceProc T Op Cut)) (pid : Nat)
    (f : SourceProc T Op Cut) (pc : Nat) (t : T) (i : Instr Op Cut) :
    Except Error (List (Nat × T)) := do
  let err := fun msg => Error.mk pid (some pc) msg false
  let getProc := fun n => match procs[n]? with
    | some cal => .ok cal
    | none => .error (err s!"unknown procedure {n}")
  let split := fun k => match r.split k t with
    | some parts => .ok parts
    | none => .error (err "cannot partition the live slots at this call or fork")
  let join := fun k a b => match r.join k a b with
    | some out => .ok out
    | none => .error (err "cannot join the returned slots")
  match i with
  | .prim op yes no =>
    let some outs := r.prim op t | throw ⟨pid, some pc, "primitive requires different input slots or permissions", true⟩
    let refused := outs.2.elim [] (fun u => [(no,u)])
    return outs.1.elim refused (fun u => (yes,u) :: refused)
  | .jump label => return [(label, t)]
  | .branch yes no => return [(yes, t), (no, t)]
  | .ret b =>
    if r.fits t (Language.pick f.exits b) then return [] else throw (err "live slots do not match this exit")
  | .tail n =>
    let cal ← getProc n
    if !r.fits t cal.entry then throw (err "tail call disagrees with callee entry")
    if !Language.both (fun b => r.fits (Language.pick cal.exits b) (Language.pick f.exits b)) then
      throw (err "tail call disagrees with caller exits")
    return []
  | .call k n yes no =>
    let (arg, frame) ← split k
    let cal ← getProc n
    if !r.fits arg cal.entry then throw (err "call arguments disagree with callee entry")
    return [(yes, ← join k cal.exits.1 frame), (no, ← join k cal.exits.2 frame)]
  | .fork k l rr yes no =>
    let (x,y) ← split k
    let a ← getProc l
    let b ← getProc rr
    if !r.fits x a.entry || !r.fits y b.entry then throw (err "fork arguments disagree with child entries")
    let mut result := []
    for bl in [true, false] do
      for br in [true, false] do
        let out ← join k (Language.pick a.exits bl) (Language.pick b.exits br)
        result := (Language.pick (yes,no) (bl && br), out) :: result
    return result

private def table [DecidableEq T] (r : Rules T Op Cut) (procs : Array (SourceProc T Op Cut)) (pid : Nat)
    (f : SourceProc T Op Cut) : Except Error (Array (Option T)) := do
  let body := f.blocks.toArray
  let size := body.size
  let first ← offer pid 0 0 f.entry ⟨Array.replicate size none, []⟩
  let ts ← solve pid body (edges r procs pid f) size first
  if let some pc := ts.findIdx? Option.isNone then
    throw ⟨pid, some pc, "no input type reaches this label", false⟩
  return ts

private abbrev Tables (T : Type) := Array (Array (Option T))

private def decorate (s : Source T Op Cut) (types : Tables T) : Program T Op Cut :=
  s.mapIdx fun id f =>
    let row := types[id]?.getD #[]
    let blocks := f.blocks.mapIdx fun pc instr => (row[pc]?.join.getD f.entry, instr)
    ⟨f.entry, f.exits, blocks⟩

private def tables [DecidableEq T] (r : Rules T Op Cut) (s : Source T Op Cut) :
    Except Error (Tables T) :=
  let procs := s.toArray
  procs.mapIdxM (table r procs)

def infer [DecidableEq T] (r : Rules T Op Cut) (s : Source T Op Cut) :
    Except Error (Program T Op Cut) :=
  match tables r s with
  | .error err => .error err
  | .ok ts =>
    let p := decorate s ts
    if Language.check r p then .ok p else .error ⟨0, none, "inferred contexts failed validation", false⟩

/-- Validation is independent of the worklist that proposed the block types. -/
private theorem admitted [DecidableEq T] (r : Rules T Op Cut) (s : Source T Op Cut)
    (accepted : infer r s = .ok p) :
    Language.check r p = true ∧ ∃ ts, p = decorate s ts := by
  unfold infer at accepted
  cases h : tables r s <;> simp only [h] at accepted
  · contradiction
  · split at accepted
    · cases accepted
      exact ⟨by assumption, _, rfl⟩
    · contradiction

theorem infer_checked [DecidableEq T] (r : Rules T Op Cut) (s : Source T Op Cut)
    (accepted : infer r s = .ok p) : Language.check r p = true :=
  (admitted r s accepted).1

private theorem erase_types (xs : List α) (ty : Nat → β) :
    (xs.mapIdx fun i x => (ty i, x)).map Prod.snd = xs := by
  apply List.ext_getElem?
  intro i
  simp [Function.comp_def]

theorem infer_erases [DecidableEq T] (r : Rules T Op Cut) (s : Source T Op Cut)
    (accepted : infer r s = .ok p) : Language.erase p = s.map SourceProc.blocks := by
  obtain ⟨ts, rfl⟩ := (admitted r s accepted).2
  apply List.ext_getElem?
  intro i
  simp [Language.erase, decorate, Function.comp_def, erase_types]

/-- An accepted library exports exactly the boundary types written by its author. -/
theorem infer_signatures [DecidableEq T] (r : Rules T Op Cut) (s : Source T Op Cut)
    (accepted : infer r s = .ok p) :
    p.map (fun f => (f.entry,f.exits)) = s.map (fun f => (f.entry,f.exits)) := by
  obtain ⟨ts, rfl⟩ := (admitted r s accepted).2
  apply List.ext_getElem?
  intro i
  simp [decorate, Function.comp_def]

end Vive.Elaborate
