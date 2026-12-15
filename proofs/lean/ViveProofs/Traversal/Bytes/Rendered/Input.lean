-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Frontend
import ViveProofs.Renderer.Views.ABI.Postcondition
import Vive.Core.Reference.Library.Bytes.Walk.Public.Reader

/-! The capture fixes the Surface documents, imports and
    selected entry. The contract and C artifact refer to the same
    successful compilation and public symbol. -/
namespace ViveProofs.Traversal.Bytes.Rendered
open Vive Vive.Core Reference Library.Bytes
open Renderer.Views
open C.Views (Kind Mode Descriptor)
open C.Views.Public (Wrapper)
open ABI (Caller)
open Walk (Request)

def signature := Kind.bytes true :: List.replicate 6 Kind.word

structure Certificate (s : Source.Files) (req : Compiler.Rendered.Request) (root : String) where
  source : ViveProofs.Surface.Translation s root
  artifact : Artifact req source.input root
  model : Walk.Public.Certificate source.input artifact.original
  args : artifact.header.wrapper.inputs.map Mode.kind = signature
  outputs : artifact.header.wrapper.outputs.length = 2
  plain : artifact.header.wrapper.errors = none
  bounds : artifact.header.wrapper.bounds = []

def certify (req : Compiler.Rendered.Request) (s : Source.Files) (root : String) : Result (Certificate s req root) := do
  let source ← ViveProofs.Surface.certify s root
  let a ← Renderer.Views.inspect req source.input root
  let some model := Walk.Public.certify? source.input a.original | throw "different traversal behavior"
  if shape : a.header.wrapper.inputs.map Mode.kind = signature ∧ a.header.wrapper.outputs.length = 2 ∧
      a.header.wrapper.errors = none ∧ a.header.wrapper.bounds = [] then
    return ⟨source,a,model,shape.1,shape.2.1,shape.2.2.1,shape.2.2.2⟩
  throw "different public byte traversal parameters"

abbrev Certificate.wrapper (c : Certificate snap req root) := c.artifact.header.wrapper

def words (x : Request) :=
  [x.first.val.toUInt64,x.count.val.toUInt64,x.stop.val.toUInt64,if x.refuse then 1 else 0,x.flow.val.toUInt64,x.guard.val.toUInt64]

def values (x : Request) (d : Descriptor) := C.Views.Value.view d :: (words x).map C.Views.Value.word

structure Input (h : Caller) (x : Request) (d : Descriptor) : Prop where
  passed : h.inputs = values x d
  location : ABI.viewOf d = x.view

variable {h : Caller} {x : Request} {d : Descriptor}
variable (c : Certificate snap req root)

theorem Input.view (args : Input h x d) : h.view 0 = d := by simp [Caller.view,args.passed,values]

theorem Input.logical (args : Input h x d) : h.logical c.wrapper.outputs.length = x.args := by
  rw [c.outputs]
  simp [Caller.logical,args.passed,values,words,ABI.logical,args.location,Request.args,Request.slots,Request.fields]

theorem Certificate.count : c.wrapper.inputs.length = 7 := by
  simpa [signature] using congrArg List.length c.args

theorem Certificate.arity : c.artifact.original.decl.args.length = 9 := by
  rw [(ABI.signature c.artifact.header.layout).arity,c.count,c.outputs]

theorem Certificate.member : C.Views.Region.view 0 true ∈ c.wrapper.regions := by
  apply ABI.member
  have known := congrArg (fun xs => xs[0]?) c.args
  simpa [signature] using known

theorem Input.valid (args : Input h x d) (adm : C.Views.Admitted h.addresses c.wrapper.regions) : ABI.Valid x.mem d := by
  have fit := adm.fits _ c.member
  rcases fit with empty | ⟨ptr,_⟩
  · left; simpa [C.Views.Region.range,Caller.addresses,args.view] using empty
  · right
    refine ⟨?_,args.location.symm ▸ x.valid⟩
    cases given : d.data
    · simp [C.Views.Region.range,Caller.addresses,args.view,Descriptor.address,given] at ptr
    · rfl

theorem Input.supplied (args : Input h x d) (adm : C.Views.Admitted h.addresses c.wrapper.regions)
    (objects : ABI.Destinations c.wrapper h x.mem.regions) : ABI.Supplied c.wrapper h x.mem := by
  refine ⟨⟨by simp [args.passed,values,words,c.count],?_⟩,objects,adm,by rw [c.bounds]; rfl⟩
  intro i mode v at_ hit
  have ty : signature[i]? = some mode.kind := by rw [←c.args]; simp [at_]
  rw [args.passed] at hit
  cases i with
  | zero =>
    cases Option.some.inj hit
    rw [←Option.some.inj ty]
    exact args.valid c adm
  | succ j =>
    simp only [values,List.getElem?_cons_succ,List.getElem?_map] at hit
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp hit
    change (List.replicate 6 Kind.word)[j]? = some mode.kind at ty
    rw [List.getElem?_replicate] at ty
    split at ty <;> try contradiction
    rw [←Option.some.inj ty]
    trivial

end ViveProofs.Traversal.Bytes.Rendered
