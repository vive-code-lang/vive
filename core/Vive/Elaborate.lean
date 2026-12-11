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

private def decorate (ty : Nat → T) (pc : Nat) : List (Instr Op Cut) → List (T × Instr Op Cut)
  | [] => []
  | instr :: rest => (ty pc, instr) :: decorate ty (pc + 1) rest

@[simp] private theorem decorate_erases (ty : Nat → T) (pc : Nat) (body : List (Instr Op Cut)) :
    (decorate ty pc body).map Prod.snd = body := by
  induction body generalizing pc with
  | nil => rfl
  | cons i rest ih => simp [decorate, ih]

private def edges (r : Rules T Op Cut) (source : Source T Op Cut) (pid : Nat)
    (f : SourceProc T Op Cut) (pc : Nat) (t : T) (i : Instr Op Cut) :
    Except Error (List (Nat × T)) := do
  let err := fun msg => Error.mk pid (some pc) msg false
  let getProc := fun n => (source[n]?).elim (.error (err s!"unknown procedure {n}")) Except.ok
  let split := fun k => (r.split k t).elim (.error (err "cannot partition the live slots at this call or fork")) Except.ok
  let join := fun k a b => (r.join k a b).elim (.error (err "cannot join the returned slots")) Except.ok
  let bs := [true, false]
  match i with
  | .prim op yes no =>
    let some outs := r.prim op t | throw ⟨pid, some pc, "primitive requires different input slots or permissions", true⟩
    return bs.filterMap fun b => (Language.pick outs b).map (fun u => (Language.pick (yes,no) b, u))
  | .jump label => return [(label, t)]
  | .branch yes no => return [(yes, t), (no, t)]
  | .ret b =>
    if r.fits t (Language.pick f.exits b) then return [] else throw (err "live slots do not match this exit")
  | .tail n =>
    let cal ← getProc n
    if !r.fits t cal.entry then throw (err "tail call disagrees with callee entry")
    if !bs.all (fun b => r.fits (Language.pick cal.exits b) (Language.pick f.exits b)) then
      throw (err "tail call disagrees with caller exits")
    return []
  | .call k n yes no =>
    let (arg, frame) ← split k
    let cal ← getProc n
    if !r.fits arg cal.entry then throw (err "call arguments disagree with callee entry")
    bs.mapM fun b => do
      return (Language.pick (yes,no) b, ← join k (Language.pick cal.exits b) frame)
  | .fork k l rr yes no =>
    let (x,y) ← split k
    let a ← getProc l
    let b ← getProc rr
    if !r.fits x a.entry || !r.fits y b.entry then throw (err "fork arguments disagree with child entries")
    let mut result := []
    for bl in bs do
      for br in bs do
        let out ← join k (Language.pick a.exits bl) (Language.pick b.exits br)
        result := (Language.pick (yes,no) (bl && br), out) :: result
    return result

private def table [DecidableEq T] (r : Rules T Op Cut) (s : Source T Op Cut) (pid : Nat)
    (f : SourceProc T Op Cut) : Except Error (Array (Option T)) := do
  let body := f.blocks.toArray
  let size := body.size
  let first ← offer pid 0 0 f.entry ⟨Array.replicate size none, []⟩
  let ts ← solve pid body (edges r s pid f) size first
  if let some pc := (List.range size).find? (fun j => ts[j]?.join.isNone) then
    throw ⟨pid, some pc, "no input type reaches this label", false⟩
  return ts

private def decorateProcs : Source T Op Cut → List (Array (Option T)) → Program T Op Cut
  | [], _ => []
  | f :: fs, tables =>
    let atLabel := fun pc => (((tables.head?.bind (·[pc]?)).join).getD f.entry)
    ⟨f.entry, f.exits, decorate atLabel 0 f.blocks⟩ :: decorateProcs fs tables.tail

private theorem decorateProcs_erases (s : Source T Op Cut) (tables : List (Array (Option T))) :
    Language.erase (decorateProcs s tables) = s.map SourceProc.blocks := by
  induction s generalizing tables with
  | nil => rfl
  | cons f fs ih =>
    change (_ :: Language.erase (decorateProcs fs tables.tail)) = f.blocks :: fs.map SourceProc.blocks
    rw [ih]
    simp [decorateProcs, Language.erase]

private theorem decorateProcs_signatures (s : Source T Op Cut) (tables : List (Array (Option T))) :
    (decorateProcs s tables).map (fun f => (f.entry, f.exits)) = s.map (fun f => (f.entry, f.exits)) := by
  induction s generalizing tables with
  | nil => rfl
  | cons f fs ih => simp [decorateProcs, ih]

private def tables [DecidableEq T] (r : Rules T Op Cut) (s : Source T Op Cut) :
    Except Error (List (Array (Option T))) :=
  s.zipIdx.mapM fun (f,pid) => table r s pid f

def infer [DecidableEq T] (r : Rules T Op Cut) (s : Source T Op Cut) :
    Except Error (Program T Op Cut) :=
  match tables r s with
  | .error err => .error err
  | .ok ts =>
    let p := decorateProcs s ts
    if Language.check r p then .ok p else .error ⟨0, none, "inferred contexts failed validation", false⟩

theorem infer_checked [DecidableEq T] (r : Rules T Op Cut) (s : Source T Op Cut)
    (accepted : infer r s = .ok p) : Language.check r p = true := by
  unfold infer at accepted
  cases h : tables r s <;> simp only [h] at accepted
  · contradiction
  · split at accepted
    · cases accepted
      assumption
    · contradiction

theorem infer_erases [DecidableEq T] (r : Rules T Op Cut) (s : Source T Op Cut)
    (accepted : infer r s = .ok p) : Language.erase p = s.map SourceProc.blocks := by
  unfold infer at accepted
  cases h : tables r s <;> simp only [h] at accepted
  · contradiction
  · split at accepted
    · cases accepted
      exact decorateProcs_erases ..
    · contradiction

/-- An accepted library exports exactly the boundary types written by its author. -/
theorem infer_signatures [DecidableEq T] (r : Rules T Op Cut) (s : Source T Op Cut)
    (accepted : infer r s = .ok p) :
    p.map (fun f => (f.entry,f.exits)) = s.map (fun f => (f.entry,f.exits)) := by
  unfold infer at accepted
  cases h : tables r s <;> simp only [h] at accepted
  · contradiction
  · split at accepted
    · cases accepted
      exact decorateProcs_signatures ..
    · contradiction

end Vive.Elaborate
