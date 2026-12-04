-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Propagation.Window
import ViveProofs.Ownership.Termination.Propagation.Compact

/-!
# Bounded proof search through partially known raw frames

The root arguments begin completely unconstrained at their
declared arity. Each primitive and call yields a finite
family of possible successors. A successful search covers
every branch in that family and every nested invocation.
The depth and work bounds limit proof construction.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

abbrev Work := ExceptT String (StateM Nat)
abbrev Explore (g : Checked) := (q : CheckedProc) → (pc : Nat) → (s : Store) → Work (Summary g q pc s)

def follow (read : Explore g) (q : CheckedProc) : (xs : Options Nat) → Work (Following g q xs)
  | [] => pure ⟨[],by simp⟩
  | (pc,s)::xs => do
    let first ← read q pc s
    let rest ← follow read q xs
    return Following.cons first rest

def call (read : Explore g) (name : String) (s : Store) : Work (Invocation g name s) := do
  if let some summary := Window.read g name s then return summary
  match site : Machine.findProc g name with
  | .error e => throw e
  | .ok proc =>
    if leaf : proc.decl.nativeLeaf.isNone then
      let summary ← read proc 0 (initial proc s)
      return summary.compact.worker site (Option.isNone_iff_eq_none.mp leaf)
    else throw s!"{name}: external interaction"

private def next (read : Explore g) (step : Branch g q pc s) : Work (Summary g q pc s) := do
  let moves := step.compact
  return moves.finish (← follow read q moves.moves)

abbrev Known (g : Checked) := Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination.Names (Quiet g)

private def rawCall (read : Explore g) (site : q.code[pc]? = some (.step op y n)) : Work (Branch g q pc s) := do
  match _known : op with
  | .call key _ xs [] =>
    let child ← call read key (arguments s xs)
    return invoke site child
  | _ => throw s!"{q.decl.name}: unsupported call at PC {pc}"

private def useQuiet (quiet : Known g) (site : q.code[pc]? = some (.step op y n)) (e : String) :
    Work (Branch g q pc s) := do
  match _known : op with
  | .call key _ _ _ =>
    let .ok ⟨proof⟩ := quiet key | throw e
    return opaqueCall proof site
  | _ => throw e

private def handleCall (quiet : Known g) (read : Explore g) (site : q.code[pc]? = some (.step op y n)) :
    Work (Summary g q pc s) := do
  let branch ← try rawCall read site catch e => useQuiet quiet site e
  next read branch

def callOp (op : Op) := op matches .call ..

def inspect (quiet : Known g) (reader : Reader) : Nat → Explore g
  | 0 => fun q pc _ => throw s!"{q.decl.name}: possible unbounded path at PC {pc}"
  | fuel+1 => fun q pc s => do
    let left ← get
    if left = 0 then throw s!"{q.decl.name}: search exhausted at PC {pc}"
    set (left-1)
    let read := inspect quiet reader fuel
    match site : (q.code[pc]? : Option Instr) with
    | some (.ret bit) => return done site
    | some (.jump _) => next read (Jump site)
    | some (.step op y n) =>
      if own : callOp op = false then
        let step := (reader s op).getD (fallback s op)
        next read (action step site own)
      else handleCall quiet read site
    | none =>
      next read (empty (by simp [site]) (by simp [edges,site]) (by rintro _ ⟨_,_,_,_,_,hit⟩; simp [site] at hit))
    | some .fault =>
      next read (empty (by simp [site]) (by simp [edges,site,Instr.successors,Instr.edges]) (by rintro _ ⟨_,_,_,_,_,hit⟩; simp [site] at hit))

def check (g : Checked) (name : String) (width : Nat) (reader : Reader) (depth := 256) (budget := 20000) :
    Result (PLift (∀ s : Slots, s.size = width → QuietAt g name s)) := do
  let result ← (call (inspect (checkWorkers g) reader depth) name (Array.replicate width Fact.any)).run.run' budget
  return ⟨fun s len => result.quiet (len ▸ Fits.unknown s)⟩

end ViveProofs.Ownership.Termination.Propagation
