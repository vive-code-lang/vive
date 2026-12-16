-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Tables
import Vive.Analysis.Worklist
import Vive.Core.CallEffects.Storage
import Vive.Core.StorageProvider
import Vive.Core.Requirements.Structural

namespace Vive.Core.DropEffects

/-- Bit zero means an unconditional effect. Bit i+1 means owned storage
    of parameter i can contribute an effect. Loans and phantom arguments
    contribute nothing. A summary is independent of the importing workers. -/
private abbrev Rows := Std.HashMap String Nat

private def project (rows : Rows) (formal : String → Nat) : Ty → Nat
  | .var n => formal n
  | .named n args =>
    let mask := rows.getD n 0
    if mask == 0 || mask.testBit 0 then mask &&& 1 else
      args.attach.zipIdx.foldl (fun out (arg,i) =>
        if mask.testBit (i+1) then out ||| project rows formal arg.val else out) 0
  | t => match _h : Ty.dropStepWith (fun _ => none) t with
    | some (.follow [e]) => project rows formal e
    | _ => 0
termination_by t => sizeOf t
decreasing_by
  · simp_wf
    have := List.sizeOf_lt_of_mem arg.property
    omega
  · cases t <;> simp_all [Ty.dropStepWith] <;> omega

/-- Revisit a containing declaration only when a dependency gains a bit.
    Recursive stores converge without expanding type applications. -/
private def summarize (records : List Record) : Except String Rows :=
  let decls := Record.byName records
  let users := (CallPolicy.Storage.edges records).foldl (init := ({} : Std.HashMap String (List String)))
    fun back (r,n) => back.alter n fun xs => some (r :: xs.getD [])
  let visit : Analysis.Worklist.Visitor String Rows := fun n pending rows =>
    let r := decls[n]!
    let old := rows.getD n 0
    let next :=
      if old.testBit 0 || r.disposer.any StorageProvider.clobbersFP then old ||| 1
      else if r.isResource || r.isHostOwned then old
      else
        let indices := Analysis.Indexed.positions r.params id
        let formal := fun k => 1 <<< (indices[k]! + 1)
        r.fields.foldl (fun mask f => mask ||| project rows formal f.ty) old
    if next == old then .ok (pending,rows)
    else .ok (users.getD n [] ++ pending,rows.insert n next)
  Analysis.Worklist.run (records.map (·.name)) {} visit

private def hasProvider (records : List Record) : Bool :=
  records.any fun r => r.disposer.any StorageProvider.clobbersFP

def index (records : List Record) : Option (Ty → Bool) :=
  if !hasProvider records then none else
  match summarize records with
  | .ok rows => some fun ty => (project rows (fun _ => 0) ty).testBit 0
  | .error _ => some (fun _ => true)

structure Headers where
  provider : Thunk Bool
  masks : Thunk (Option Rows)

def headers (records : List Record) : Headers :=
  ⟨Thunk.mk fun _ => hasProvider records, Thunk.mk fun _ => (summarize records).toOption⟩

/-- A downstream argument can introduce an effect even without a local provider. -/
def Headers.parameters? (h : Headers) (r : Record) : Option (List String) :=
  if r.params.isEmpty && !h.provider.get then none else
  let mask := (h.masks.get.map (·.getD r.name 0)).getD 1
  if mask == 0 then none else if mask.testBit 0 then some [] else
    some (r.params.zipIdx.filterMap fun (p,i) => if mask.testBit (i+1) then some p else none)

end Vive.Core.DropEffects
