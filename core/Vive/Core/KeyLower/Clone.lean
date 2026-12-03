import Vive.Core.Check.Operands
import Vive.Core.KeyLower.SourceGraph
import Vive.Core.ValueInputs

namespace Vive.Core.KeyLower

private def blockName (pc : Nat) := "block_" ++ toString pc

/-- Reconstruct a concrete declaration before linking and checking the specialized program. -/
def clone (p : Checked) (named : List (ProcInstance × String)) (nameAt : Nat → String)
    (at_ : ProcInstance) (ownName : String) (keyName : Keys.Kind → Ty → String) : Result Proc := do
  let proc ← p.procedure at_.name
  -- The checked instructions already initialize private copies. Clone the
  -- body's actual bindings so the ordinary recheck does not copy them twice.
  let d := ValueInputs.bodyScope proc.decl
  let bindings := d.params.zip at_.types
  let concrete := fun (s : Slot) => { s with ty := s.ty.subst bindings }
  if d.nativeLeaf.isSome then
    -- A linked worker already implements the public value-argument convention.
    -- Rechecking the concrete frame must not generate entry copies for it.
    let callback ← d.callback.mapM fun (name,types) => do
      let target ← p.selectMethod (ProcInstance.ofCall name types bindings)
      let some symbol := named.lookup target | throw s!"missing callback instance '{name}'"
      return (symbol,[])
    return {d with name := ownName, params := [], args := d.args.map concrete, valueInputs := [], callback}
  -- The checker elaborates a map body from its declaration after linking the mapper.
  if let some spec := d.byteMap then
    let mapper := match named.lookup ⟨spec.mapper, []⟩ with
      | some name => name
      | none => nameAt named.length
    return { d with name := ownName, byteMap := some { spec with mapper } }
  let slot := fun i => (Check.slotAt d i).name
  let bound := fun (a : Arg) => match a with | .reg i => slot i | .lit v => toString v
  let keyTy := fun i => (Check.slotAt d i).ty.subst bindings
  let mut locals := d.locals.map concrete
  let mut labels := []
  let mut body : Array Line := #[]
  let mut pending ← proc.reachable
  while true do
    let (ins, pc) :: rest := pending | break
    pending := rest
    let line := d.body[pc]!
    labels := (blockName pc, body.size) :: labels
    let (words, extra) ← match ins with
      | .ret ok => pure ([if ok then ["return", "ok"] else ["return", "err"]], none)
      | .fault => pure ([["fault"]], none)
      | .jump target => pure ([["jump", blockName target]], none)
      | .step op yes no => do
        -- An explicit source edge still needs a label after unreachable blocks are dropped.
        let targets := ["->", blockName yes, blockName (if op.canTakeFailure then no else yes)]
        match op with
        | .call name types args windows =>
          let target ← p.selectMethod (ProcInstance.ofCall name types bindings)
          let some symbol := named.lookup target | throw s!"missing procedure instance '{name}'"
          let actuals := args.zipIdx.map fun (i, position) =>
            match windows.find? (·.position == position) with
            | some w => s!"{slot i}[{bound w.start},{bound w.count}]"
            | none => slot i
          pure ([(["call", symbol] ++ actuals) ++ targets], none)
        -- Removing dead predecessors can change which word home is preferred
        -- at a join. Start from the comparison admitted in the checked frame.
        | .cmp fn a b =>
          let name := match fn with | .eq => "eq" | .lt => "lt" | .le => "le"
          pure ([[name,bound a,bound b] ++ targets], none)
        | .hashRef dst key =>
          let .ref t := keyTy key | throw "expected a borrowed key"
          pure ([["set", slot dst, "0"], ["call", keyName .hashRef t, slot key, slot dst] ++ targets], none)
        | .hash dst key =>
          let t := keyTy key
          if dst == key then
            let mut temp := "key_snapshot"
            while (d.slots ++ locals).any (·.name == temp) do temp := temp ++ "_"
            pure ([["set", slot dst, "0"], ["call", keyName .hash t, temp, slot dst] ++ targets],
              some (({ name := temp, ty := .word } : Slot),slot key))
          else pure ([["set", slot dst, "0"], ["call", keyName .hash t, slot key, slot dst] ++ targets], none)
        | .choice => pure ([["branch", blockName yes, blockName no]], none)
        | .equal left right =>
          if left == right then pure ([["jump", blockName yes]], none)
          else
            let t := keyTy left
            pure ([["call", keyName .equal t, slot left, slot right] ++ targets], none)
        | .compareKeys dst left right =>
          let t := keyTy left
          if t == .word then
            pure ([["value.cmp", slot dst, slot left, slot right], ["jump", blockName yes]], none)
          else if left == right then pure ([["set", slot dst, "1"], ["jump", blockName yes]], none)
          else pure ([["set", slot dst, "1"],
            ["call", keyName .compare t, slot left, slot right, slot dst] ++ targets], none)
        | .relateRefs relation dst left right =>
          let .ref t := keyTy left | throw "expected a borrowed key"
          if left == right then pure ([["set", slot dst, "1"], ["jump", blockName yes]], none)
          else pure ([["set", slot dst, "1"], ["call", keyName (.ofRef relation) t, slot left, slot right, slot dst] ++ targets], none)
        | _ =>
          let raw := line.words.takeWhile (fun w => w != "->" && w != "else")
          pure (if op.mayFail then ([raw ++ targets], none)
            else if rest.head?.map Prod.snd == some yes then ([raw], none)
            else ([raw, ["jump", blockName yes]], none))
    if let some (fresh,source) := extra then
      locals := locals ++ [fresh]
      body := body.push {line with content := ["set",fresh.name,source], keySnapshot := true, resolvedCall := none}
    for words in words do
      let resolvedCall := if words.head? == some "call" then some [] else none
      body := body.push {line with content := .text words, resolvedCall}
  return { d with
    name := ownName
    params := []
    keyParams := []
    orderParams := []
    valueInputs := []
    stagedResults := []
    args := d.args.map concrete
    locals := locals
    labels := labels.reverse
    body := body }

end Vive.Core.KeyLower
