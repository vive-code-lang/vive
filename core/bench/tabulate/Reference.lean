import Vive.Core.Run

open Vive.Core

/-- Equal name-independent instruction arrays run identically even in different
    programs, for every fuel, entry PC, slot array, memory and policy. -/
private theorem sameLeafExecution (p q : Checked) (a b : CheckedProc) (policy : RunPolicy)
    (same : a.code = b.code) (leaf : a.code.all TableSpec.nameIndependentStep = true) :
    ∀ fuel pc slots mem,
      Reference.Machine.exec p policy fuel ⟨a, pc, slots⟩ [] mem =
      Reference.Machine.exec q policy fuel ⟨b, pc, slots⟩ [] mem := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro pc slots mem
    cases read : a.code[pc]? with
    | none =>
      simp [Reference.Machine.exec, Reference.Machine.advance, ← same, read]
      rfl
    | some i =>
      have allowed := Array.all_eq_true_iff_forall_mem.mp leaf i (Array.mem_of_getElem? read)
      cases i with
      | fault => simp [TableSpec.nameIndependentStep] at allowed
      | ret ok => simp [Reference.Machine.exec, Reference.Machine.advance, ← same, read]
      | jump target =>
        simpa [Reference.Machine.exec, Reference.Machine.advance, ← same, read] using ih target slots mem
      | step op yes no =>
        cases op <;> simp [TableSpec.nameIndependentStep] at allowed
        all_goals simp [Reference.Machine.exec, Reference.Machine.advance, ← same, read, ih]

private def program := r#"import storage
private proc square in x:word ok x err x
  mul x x x
  return ok
end
private proc allocating in x:word ok x err x
  locals child:owner
  owner.new child 1 else bad
  drop child
  return ok
bad:
  return err
end
private proc squares in x:word ok x err x
  tabulate u16 256
  call square x else refused
  return ok
refused:
  return err
end
private proc invalid in x:word ok x err x
  tabulate u8 8
  eq x 3 -> bad done
done:
  return ok
bad:
  return err
end
private proc faulted in x:word ok x err x
  tabulate u8 8
  eq x 4 -> bad done
done:
  return ok
bad:
  fault
end
private proc calls_faulted in x:word ok x err x
  tabulate u8 8
  call faulted x else refused
  return ok
refused:
  return err
end
private proc too_wide in x:word ok x err x
  tabulate u8 4
  add x x 254
  return ok
end
proc mapped in x:word ok x err x
  call too_wide x else bad
  return ok
bad:
  return err
end
private proc spin in x:word ok x err x
  tabulate u8 8
  eq x 2 -> forever done
forever:
  jump forever
done:
  return ok
end
private proc hashed in x:word ok x err x
  tabulate u64 8
  value.hash x x
  return ok
end
proc observe in x:word y?:word ok x y err x
  call hashed x else failed
  set y x
  return ok
failed:
  return err
end
"#

private def failure (p : Checked) (name : String) (index : Nat) (why : String) (source := name) : IO Unit := do
  match tabulateWords p name 8 8 with
  | .ok _ => throw (IO.userError s!"'{name}' should fail at {index}")
  | .error e => unless (e.splitOn s!"'{source}'[{index}]").length > 1 && (e.splitOn why).length > 1 do
      throw (IO.userError e)

def main : IO Unit := do
  let source := (← IO.ofExcept (Vive.Frontend.fromFiles {texts := [("Reference.vive", program)]})).program
  let p ← IO.ofExcept (check source)
  let rows ← IO.ofExcept (tabulateWords p "squares" 256 16)
  unless rows == (List.range 256).toArray.map (fun i => (i*i).toUInt64) do
    throw (IO.userError "wrong order or values for private calls")
  unless (← IO.ofExcept (tabulateWords p "square" 3 8)) == #[0, 1, 4] do
    throw (IO.userError "unannotated pure initializer changed")
  for name in ["observe", "allocating"] do
    if let .ok _ := tabulateWords p name 3 8 then
      throw (IO.userError s!"unannotated invalid initializer '{name}' accepted")
  let hashes ← IO.ofExcept (tabulateWords p "hashed" 8 64)
  -- A constructed program can give different initializers the same diagnostic labels.
  let sharedLabels := { source with procs := source.procs.map fun proc =>
    { proc with tabulate := proc.tabulate.map fun spec => { spec with location := "same", sourceName := "same" } } }
  let checkedLabels ← IO.ofExcept (check sharedLabels)
  let (lower, tables) := withCheckedLowering checkedLabels fun source lower =>
    (lower, PreparedTables.ofSource source lower)
  for (name, expected) in [("squares", rows), ("hashed", hashes)] do
    let lowered ← IO.ofExcept (lower name)
    let some root := lowered.findProc? name | throw (IO.userError name)
    let some spec := root.decl.tabulate | throw (IO.userError name)
    unless (← IO.ofExcept (tables.words lowered name spec)) == expected do
      throw (IO.userError s!"distinct initializer '{name}' used the wrong table")
  for i in [:hashes.size] do
    let (_, word) ← IO.ofExcept (runWords p "observe" [i.toUInt64])
    unless some hashes[i]! == word do throw (IO.userError "table and ordinary entry disagree")
  failure p "invalid" 3 "refused"
  failure p "faulted" 4 "fault in procedure"
  -- The unrelated hashed initializer must not rename this helper.
  failure p "calls_faulted" 4 "fault in procedure 'faulted'"
  failure p "too_wide" 2 "256 does not fit in u8"
  failure p "spin" 2 "instruction fuel"
  let specialized ← IO.ofExcept (lowerKeys p "mapped")
  let some inner := specialized.procs.find? (·.decl.tabulate.isSome) |
    throw (IO.userError "private initializer was lost in specialization")
  failure specialized inner.decl.name 2 "256 does not fit in u8" "too_wide"
  IO.println "tabulate: private calls, row order, key lowering, refusal, fault, width and fuel passed"
