-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Correctness
import Vive.Compiler.Correspondence.Values.Lowering

/-! Read the resolved lexical body and validate it against the selected
    worker. Positions suggested by lowering guide the search. The
    specification of an answer uses the original declaration and its
    resolved types. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

private structure Positions where
  lines : Array (Option Nat)
  labels : Std.HashMap String Nat

private def positions (q : CheckedProc) (lines : Array Vive.Source.Line) : Positions := Id.run do
  let lines := match lines[0]?.map (·.words) with
    | some ("locals" :: _) => lines.extract 1 lines.size
    | _ => lines
  let relocated := Std.HashMap.ofList q.decl.labels
  let physical := if relocated.contains "block_0" then (fun i => relocated[s!"block_{i}"]?) else some
  let mut labels := {}
  let mut pc := q.decl.valueInputs.length
  let mut result := #[]
  for l in lines do
    let actual := physical pc
    result := result.push actual
    let (name,instr) := Vive.Source.statement l.words
    if let some name := name then
      if let some i := actual then labels := labels.insert name i
    -- Frontend.appendParallel emits one gate and three call sites.
    match instr with
    | [] => pure ()
    | "parallel" :: _ => pc := pc+4
    | _ => pc := pc+1
  return ⟨result.push (physical pc),labels⟩

/-- The suggested locations have no effect on the source interpretation.
    Every reachable location and every live home must satisfy the
    correspondence relation. -/
def hints (src : Expression.Source) (q : CheckedProc) : Result Hints := do
  let (_,body) ← Values.lower src
  let usage := body.observed.getD {}
  let table := positions q body.lines
  let starts := Std.HashMap.ofList usage.starts.toList
  let homes := Std.HashMap.ofList usage.homes.toList
  let indices := Std.HashMap.ofList (q.decl.slots.zipIdx.map fun (slot,i) => (slot.name,i))
  let refuse := q.code.findIdx? (· matches .ret false)
  let pc := fun (s : Surface.Site) => do
    match (starts[s.key]?).bind (fun k => table.lines[k]?.join) <|> refuse with
    | some i => pure i
    | none => throw s!"no entry for statement at {s.line}:{s.column}"
  let arg := fun (place : String) => do
    if let some i := indices[place]? then return Vive.Core.IR.Arg.reg i
    if let some w := place.toNat? then return Vive.Core.IR.Arg.lit w.toUInt64
    throw s!"missing place '{place}'"
  let home := fun (t : Surface.Token) => do
    let some places := homes[(t.toSite.key,t.text)]? | throw s!"no home for '{t.text}'"
    places.mapM arg
  let count := fun (t : Surface.Token) => do
    let some loop := usage.counts.find? (·.binder.toSite.key == t.toSite.key)
      | throw s!"missing range for '{t.text}'"
    let some test := table.labels[loop.test]? | throw "missing range test"
    let step := table.labels[loop.advance]?
    let some i := indices[loop.index]? | throw "missing range cursor"
    let limit ← match q.code[test]? with
      | some (.step (.cmp .lt _ end_) ..) => pure end_
      | _ =>
        let some u := indices[loop.limit]? | throw "missing captured endpoint"
        pure (.reg u)
    return Count.Places.mk (.reg i) limit test step
  return {pc,home,parameter := home ∘ src.fn.decl.name.toSite.token,count}

private theorem arity_of_map {f : α → Result β} {xs : List α} (h : xs.mapM f = .ok ys) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨_,_,next⟩ := Result.bind_ok h
    obtain ⟨_,rest,done⟩ := Result.bind_ok next
    cases done
    simp [ih rest]

theorem Procedure.param_count (read : Procedure.read types fn = .ok p) : p.params.length = fn.params.size := by
  obtain ⟨_,ps,read⟩ := Result.bind_ok read
  simp only [Procedure.fromParams] at read
  split at read <;> try contradiction
  all_goals
    obtain ⟨_,_,r⟩ := Result.bind_ok read
    obtain ⟨_,_,r⟩ := Result.bind_ok r
    obtain ⟨_,_,r⟩ := Result.bind_ok r
    cases r
    exact arity_of_map ps

structure Certificate (c : Expression.Source) (q : CheckedProc) where
  declaration : Procedure
  source : Procedure.read c.types c.fn = .ok declaration
  one : declaration.result.width = 1
  checked : Valid declaration ⟨q,c.fn.params.size,declaration.result,isolated,[],.packet⟩

def certify (c : Expression.Source) (q : CheckedProc) : Result (Certificate c q) := do
  if c.adapter?.isSome then throw "generated adapter requires its own interpretation"
  match h : Procedure.read c.types c.fn with
  | .error reason => throw reason
  | .ok proc =>
    let verified ← validate (← hints c q) proc q
    if scalar : proc.result.width = 1 ∧ proc.arity = c.fn.params.size then
      return ⟨proc,h,scalar.1,by rw [←scalar.2]; exact verified.down⟩
    throw "expected a scalar calling interface"

/-- A finite source execution evaluates the resolved declaration in its
    own lexical environment. Its loops may take arbitrarily many turns. -/
def Returns (c : Expression.Source) (args : List UInt64) (value : Option UInt64) :=
  ∃ b, Procedure.read c.types c.fn = .ok b ∧ b.returns args value

theorem Certificate.returns (cert : Certificate c q) : Returns c args value ↔ cert.declaration.returns args value := by
  simp [Returns,cert.source]

/-- Each completed Reference execution has the exact lexical exit and
    result, with the initial memory and external state. -/
theorem Certificate.backward (cert : Certificate c q) (count : args.length = c.fn.params.size)
    (run : Provider.Execution graph policy oracle (start q args) [] m host stop final last) :
    ∃ value slots, Returns c args value ∧ slots[c.fn.params.size]? = some (value.map Value.word) ∧
      stop = .returned value.isSome slots ∧ final = m ∧ last = host := by
  simpa only [cert.returns] using cert.checked.backward cert.one count run

/-- A mathematical answer, including refusal, is possible exactly when
    the actual selected worker returns it at some finite fuel. -/
theorem Certificate.exec_iff (cert : Certificate c q) (count : args.length = c.fn.params.size) :
    Returns c args value ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start q args) [] m = .ok (.returned value.isSome slots,m) ∧
      slots[c.fn.params.size]? = some (value.map Value.word) := by
  rw [cert.returns]
  exact cert.checked.exec_iff cert.one count

end Vive.Compiler.Correspondence.Lexical
