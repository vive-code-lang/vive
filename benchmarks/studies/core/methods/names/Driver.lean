import Vive.Values.AdmissionInstances

open Vive.Values Vive.Values.AdmissionInstances

@[extern "vive_aliases_start"] opaque beginNames (p : @& Checked) (instances : @& List ProcInstance) : IO Unit
@[extern "vive_aliases_end"] opaque endNames (names : @& List (ProcInstance × String)) : IO Unit

private def marks (count : Nat) := String.mk (List.replicate count '\'')
private def stub (name : String) : CheckedProc :=
  { decl := {(default : Proc) with name}, code := #[] }

def main (args : List String) : IO UInt32 := do
  let [mode,sizeText] := args | return 2
  let some size := sizeText.toNat? | return 2
  let word : ProcInstance := ⟨"step",[.word]⟩
  let base := "step<word>"
  let (existing,instances,wanted) := match mode with
    | "ordinary" =>
      let rows := (List.range size).map fun i => ("T"++toString i)
      ([stub "step"],rows.map (fun t => ⟨"step",[Ty.named t []]⟩),rows.map (fun t => "step<"++t++">"))
    | "reserved" =>
      let decls := (List.range size).map fun i => stub (base++marks i)
      let nominal : ProcInstance := ⟨"step",[.named "word" []]⟩
      (stub "step" :: decls,[word,nominal,word],(List.range 3).map (fun i => base++marks (size+i)))
    | "repeated" => ([stub "step"],List.replicate size word,(List.range size).map (fun i => base++marks i))
    | _ => ([],[],[])
  let p : Checked := {(default : Checked) with procs := existing}
  beginNames p instances
  let result := nameInstances p instances
  endNames result
  unless result.map Prod.snd == wanted do IO.eprintln "wrong symbol"; return 1
  IO.println s!"{mode} {size} {result.length} {wanted.getLast?.getD "<empty>"}"
  return 0
