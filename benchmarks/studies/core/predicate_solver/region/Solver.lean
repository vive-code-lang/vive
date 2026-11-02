import Vive.Values.CLI
import Vive.Values.Optimize.ByteClass

open Vive.Values ByteClass

@[extern "vive_profile_start"] opaque profileStart : IO Unit
@[extern "vive_profile_stop"] opaque profileStop : IO Unit

structure Query where
  proc : CheckedProc
  raw : Nat
  next : Nat
  key : Key proc raw next
  inc : Nat
  want : Class

private def eager (q : Query) : Class :=
  match q.key with
  | .identity => ByteClass.classify q.proc q.raw q.inc q.next
  | key => fromRows ((List.range 256).map fun k => (k,key.destination q.inc k)) q.inc

private def solve (role : String) (q : Query) :=
  if role == "eager" then eager q else q.key.classify q.inc

private def rawCandidate (p : CheckedProc) (pc : Nat) : Option Query := do
  let some (.step (.byteLoad raw _ (.reg cursor) .u8) next _) := p.code[pc]? | none
  let key : Key p raw next ← match edge : p.code[next]? with
    | some (.step (.bin op dst (.reg i) (.lit t)) yes no) =>
      if eq : i=raw then some (.right op dst t yes no (eq ▸ edge)) else none
    | some (.step (.bin op dst (.lit t) (.reg i)) yes no) =>
      if eq : i=raw then some (.left op dst t yes no (eq ▸ edge)) else none
    | _ => none
  let inc ← (List.range p.code.size).find? fun i =>
    (WordUpdate.read? p i).any fun step => step.slot==cursor && step.delta==1
  return ⟨p,raw,next,key,inc,key.classify inc⟩

def main (args : List String) : IO Unit := do
  let [role,count,file,filter] := args | throw (IO.userError "expected role, repetitions, file and selector")
  let some reps := count.toNat? | throw (IO.userError "expected a count")
  let program ← IO.ofExcept <| check (← readProgram file)
  let mut queries := #[]
  for proc in program.procs do
    if filter == "fragmented" || filter == "periodic-mask" then
      if proc.decl.name.endsWith "project_30" || (filter == "fragmented" && (proc.decl.name.endsWith "project_31" || proc.decl.name.endsWith "project_32")) then
        let some q := (List.range proc.code.size).findSome? (rawCandidate proc) | throw (IO.userError proc.decl.name)
        queries := queries.push q
    else if filter == "projected" || proc.decl.name.endsWith filter then
      for f in analyze proc do
        let l := f.loop
        if filter != "projected" || l.key.operation.isSome then
          queries := queries.push ⟨proc,l.entry.read.byte,l.entry.read.compare,l.key,l.inc,l.classes⟩
  if queries.isEmpty then throw (IO.userError ("no matched procedures: " ++ String.intercalate " " (program.procs.map (·.decl.name))))
  for q in queries do
    unless solve "eager" q == q.want && solve "region" q == q.want do throw (IO.userError "different class")
    IO.println s!"{q.proc.decl.name} {q.inc} {(q.key.spans q.inc 0 256).length} {q.want.negated} {q.want.runs.length} {q.want.exit}"
  let mut total := 0
  profileStart
  for _ in [:reps] do
    for q in queries do
      let c := solve role q
      unless c == q.want do throw (IO.userError "wrong classifier result")
      total := total + c.runs.length + c.exit.getD 0
  profileStop
  IO.println s!"queries {queries.size} repeats {reps} total {total}"
