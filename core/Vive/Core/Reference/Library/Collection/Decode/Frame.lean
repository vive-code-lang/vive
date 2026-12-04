-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Decode.Assign

/-! Recognize a concrete public frame, recovering the named valuation
    of each scalar, product field and storage descriptor. Successful
    decoding proves exact reconstruction of the supplied slots. -/
namespace Vive.Core.Reference.Library.Collection

namespace Decode

def asStore? : (k : Form) → (v : Value) → Option {d : Store k // Store.raw d=v}
  | .buffer,.buffer n values => some ⟨(n,values),rfl⟩
  | .octetBuffer,.buffer n values =>
    if h : Octets.Valid values.toSubarray then some ⟨(n,⟨values,h⟩),rfl⟩ else none
  | .octetSlice,.slice data lo hi => do
    if h : lo ≤ hi ∧ hi ≤ data.size then
      let s : Subarray Value := ⟨data,lo,hi,h.1,h.2⟩
      if bytes : Octets.Valid s then some ⟨⟨s,bytes⟩,rfl⟩ else none
    else none
  | .sparse,.indexed n values =>
    if h : Store.count values=n then some ⟨values,by simp only [Store.raw,h]⟩ else none
  | .slice,.slice data lo hi =>
    if h : lo ≤ hi ∧ hi ≤ data.size then some ⟨⟨data,lo,hi,h.1,h.2⟩,rfl⟩ else none
  | .compact,.compact n state => some ⟨(n,state),rfl⟩
  | .owner,.owner id cells => some ⟨(id,cells),rfl⟩
  | .span,.span w => some ⟨w,rfl⟩
  | .bytes,.byteView s => some ⟨s,rfl⟩
  | _,_ => none

abbrev Read (t : Term) (v : Value) := Evidence (fun r => value r t=v)
private abbrev Members := Adapter.Fields Scalar Object
abbrev Reads (ts : Members) (vs : List Value) := Evidence (fun r => ts.values (base r)=vs)

mutual
def term? : (t : Term) → (v : Value) → Option (Read t v)
  | .word (.lit n),.word v => if h : n=v then some (.pure (fun _ => congrArg Value.word h)) else none
  | .word (.ref (.var (.arg n))),.word v => some ((Evidence.one (.word n) v).map (fun _ h => congrArg Value.word h))
  | .atom (.octet (.var (.arg n))),.octet b => some ((Evidence.one (.word n) b.toUInt64).map (fun r h => by
    change Value.octet (get r (.word n)).toUInt8=Value.octet b
    rw [h]; simp))
  | .atom (.arg n),v => some (Evidence.one (.object n) v)
  | .atom (.source s),v => do
    let ⟨x,h⟩ ← asStore? s.kind v
    return (Evidence.one (.store s) x).map fun _ e => (congrArg (Store.raw (f:=s.kind)) e).trans h
  | .ref t,.reference v => do return (← term? t v).map (fun _ h => congrArg Value.reference h)
  | .record ts,.record vs => do return (← members? ts vs).map (fun _ h => congrArg Value.record h)
  | _,_ => none
def members? : (ts : Members) → (vs : List Value) → Option (Reads ts vs)
  | .nil,[] => some (.pure (fun _ => rfl))
  | .cons t ts,v::vs => do
    let a ← term? t v
    let b ← members? ts vs
    return a.both b (fun _ h g => by change value _ t :: _ = _; rw [h,g])
  | _,_ => none
end

private def slot? : (t : Option Term) → (v : Option Value) → Option (Evidence (fun r => t.map (value r)=v))
  | some t,some v => do return (← term? t v).map (fun _ h => congrArg some h)
  | none,none => some (.pure (fun _ => rfl))
  | _,_ => none
def fields? : (ts : Fields) → (vs : List (Option Value)) →
    Option (Evidence (fun r => ts.map (Option.map (value r))=vs))
  | [],[] => some (.pure (fun _ => rfl))
  | t::ts,v::vs => do
    let a ← slot? t v
    let b ← fields? ts vs
    return a.both b (fun _ h g => by simp only [List.map_cons,h,g])
  | _,_ => none
end Decode

def Describes (c : Contract) (policy : RunPolicy) (mem : Memory) (args : Slots) (x : Input) :=
  let call := c.spec x
  call.args=args ∧ call.policy=policy ∧ call.initial=mem
def Contract.decode? (c : Contract) (policy : RunPolicy) (mem : Memory) (args : Slots) :
    Option {x // Describes c policy mem args x} := do
  let seen ← Decode.fields? c.input args.toList
  if h : Decode.fresh seen.bindings then
    let x := Decode.assign {policy,mem} seen.bindings
    return ⟨x,by
      refine ⟨?_,rfl,rfl⟩
      change interpret x c.input=args
      rw [interpret,seen.proof x (Decode.fits h),Array.toArray_toList]⟩
  none

end Vive.Core.Reference.Library.Collection
