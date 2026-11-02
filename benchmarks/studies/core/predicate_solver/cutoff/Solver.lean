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

private def select (c : Class) : Option Class :=
  if c.runs.isEmpty || c.runs.length > maxRuns then none else some c

private def solver (role : String) : Query → Option Class :=
  match role with
  | "eager" => fun q => select (eager q)
  | "region" => fun q => select (q.key.classify q.inc)
  | _ => fun q => (q.key.candidate? q.inc).bind fun c => select c.val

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
    if filter == "fragmented" || filter == "periodic-mask" || filter == "cutoff-all" then
      if proc.decl.name.startsWith "cutoff_" || proc.decl.name.endsWith "project_30" || (filter == "fragmented" && (proc.decl.name.endsWith "project_31" || proc.decl.name.endsWith "project_32")) then
        let some q := (List.range proc.code.size).findSome? (rawCandidate proc) | throw (IO.userError proc.decl.name)
        queries := queries.push q
    else if filter == "projected" || proc.decl.name.endsWith filter then
      for f in analyze proc do
        let l := f.loop
        if filter != "projected" || l.key.operation.isSome then
          queries := queries.push ⟨proc,l.entry.read.byte,l.entry.read.compare,l.key,l.inc,l.classes⟩
  if queries.isEmpty then throw (IO.userError ("no matched procedures: " ++ String.intercalate " " (program.procs.map (·.decl.name))))
  for q in queries do
    let want := select q.want
    unless ["eager","region","cutoff"].all (fun role => solver role q == want) do throw (IO.userError "different admission or class")
    IO.println s!"{q.proc.decl.name} {q.inc} {(q.key.spans q.inc 0 256).length} {q.want.negated} {q.want.runs.length} {q.want.exit} {want.isSome}"
  let solve := solver role
  let prepared := queries.map fun q => (q,select q.want)
  let mut total := 0
  profileStart
  for _ in [:reps] do
    for (q,want) in prepared do
      let c := solve q
      unless c == want do throw (IO.userError "wrong classifier result")
      total := total + c.elim 1 (fun x => x.runs.length + x.exit.getD 0)
  profileStop
  IO.println s!"queries {queries.size} repeats {reps} total {total}"
