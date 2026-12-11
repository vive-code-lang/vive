-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.Signature
import Vive.Core.Check.Contract

/-! Types, loan origins and physical homes determine a declaration's
    signature. Computing structural permissions and assigning byte-literal
    region indices leave the signature intact. -/
namespace Vive.Core.Typing.Signature

def source : ByteSource → ByteSource
  | .literal lit => .literal {lit with region := 0}
  | .input i => .input i

def descriptor (s : Slot) := {s with byteSource := s.byteSource.map source, derivedForget := none}

def frame (d : Proc) := {Admission.contract d with args := d.args.map descriptor,locals := d.locals.map descriptor}

theorem descriptor_uses : descriptor (Slot.resolveUses rs s) = descriptor s := rfl

theorem descriptor_unpool (s : Slot) : descriptor (Admission.unpool s) = descriptor s := by
  unfold Admission.unpool
  cases src : s.byteSource with
  | none => simp [Slot.byteLiteral,src]
  | some b => cases b <;> simp [Slot.byteLiteral,descriptor,source,src]

theorem frame_before (d : Proc) : frame (Admission.beforePromising d) = frame d := by
  simp only [frame,Admission.beforePromising,List.map_map,Function.comp_def,descriptor_unpool]
  rfl

private theorem slots (d : Proc) : (frame d).slots = d.slots.map descriptor := by
  simp [frame,Proc.slots]

private theorem named (xs : List Slot) (n : String) :
    (xs.map descriptor).find? (·.name == n) = (xs.find? (·.name == n)).map descriptor := by
  rw [List.find?_map]; rfl

private theorem anchor (d : Proc) (n : String) (t : Ty) :
    ((frame d).slots.find? (·.name == n)).any (·.ty == t.anchorView) =
      (d.slots.find? (·.name == n)).any (·.ty == t.anchorView) := by
  rw [slots,named]
  cases d.slots.find? (·.name == n) <;> rfl

private theorem lender (d : Proc) (n : String) (s : Slot) :
    Found ((frame d).args.find? (·.name == n)) (fun p => s.ty.acceptsLoanOrigin p.ty ∨ d.regionLender find s p) ↔
      Found (d.args.find? (·.name == n)) (fun p => s.ty.acceptsLoanOrigin p.ty ∨ d.regionLender find s p) := by
  rw [show (frame d).args = d.args.map descriptor from rfl,named]
  cases d.args.find? (·.name == n) <;> simp [Found,descriptor,Proc.regionLender,Slot.methodMode]

private theorem local_window (xs ys : List Slot) (s : Slot) :
    (descriptor s).localWindow (xs.map descriptor) (ys.map descriptor) = s.localWindow xs ys := by
  unfold Slot.localWindow Slot.sharedWindow
  have same (n : String) : ((xs.map descriptor).find? (·.name == n)).any
        (fun a => a.live && !a.ty.isExclusiveView && (descriptor s).ty.acceptsLoanOrigin a.ty) =
      (xs.find? (·.name == n)).any
        (fun a => a.live && !a.ty.isExclusiveView && s.ty.acceptsLoanOrigin a.ty) := by
    rw [named]
    cases xs.find? (·.name == n) <;> rfl
  simp only [same,List.any_map]
  rfl

private theorem matches_ (p : Checked) (d : Proc) (s : Slot) (plan) :
    RootsMatch (env p (frame d) plan) (descriptor s) = RootsMatch (env p d plan) s := by
  unfold RootsMatch
  have left : (descriptor s).ty.scopedRoots? (env p (frame d) plan).records = s.ty.scopedRoots? p.records := rfl
  have right : s.ty.scopedRoots? (env p d plan).records = s.ty.scopedRoots? p.records := rfl
  rw [left,right]
  cases s.ty.scopedRoots? p.records with
  | none =>
    change (s.origins.isSome → s.ty.isLoan ∧ !s.live ∧ s.productRoots?.isNone ∧
      (((s.name ∈ d.yes ∨ s.name ∈ d.no) ∧
        ∀ n ∈ s.roots, Found ((frame d).args.find? (·.name == n)) fun parent =>
          s.ty.acceptsLoanOrigin parent.ty ∨ d.regionLender (findDecl? p.records Record.name) s parent) ∨
       (descriptor s).localWindow (d.args.map descriptor) (d.locals.map descriptor))) = _
    simp only [lender,local_window]
    rfl
  | some roots =>
    cases roots with
    | single t =>
      refine congrArg (Found s.exactRoot?) ?_
      funext n
      exact congrArg (· = true) (anchor d n t)
    | pair l r =>
      refine congrArg (Found s.productRoots?) ?_
      funext ns
      exact congr (congrArg And (congrArg (· = true) (anchor d ns.1 l))) (congrArg (· = true) (anchor d ns.2 r))

private theorem admitted (xs : List Slot) (b : ByteSource) :
    (source b).admitted (xs.map descriptor) = b.admitted xs := by
  cases b with
  | literal _ => rfl
  | input i =>
    simp only [source,ByteSource.admitted,List.getElem?_map]
    cases xs[i]? <;> rfl

private theorem field (p : Checked) (d : Proc) (plan) :
    (env p (frame d) plan).projectField = (env p d plan).projectField := rfl

private theorem projected (p : Checked) (d : Proc) (plan) (i : Nat) (path) :
    (env p (frame d) plan).project i path = (env p d plan).project i path := by
  unfold Env.project
  rw [field]
  simp only [env,List.getElem?_toArray,slots,List.getElem?_map]
  cases d.slots[i]? <;> rfl

private theorem locals (s : Slot) (xs : List Slot) :
    ((descriptor s).byteSource.isSome = (descriptor s).live ∧
     ∀ b ∈ (descriptor s).byteSource.toList, b.admitted (xs.map descriptor) ∧ (descriptor s).ty.isByteView) ↔
    (s.byteSource.isSome = s.live ∧ ∀ b ∈ s.byteSource.toList, b.admitted xs ∧ s.ty.isByteView) := by
  cases h : s.byteSource <;> simp [descriptor,h,admitted]

private theorem exists_mem {xs : List α} {f : α → β} {P : β → Prop} :
    (∃ t ∈ xs.map f, P t) ↔ ∃ s ∈ xs, P (f s) := by
  constructor
  · rintro ⟨t,mem,ok⟩
    obtain ⟨s,hit,rfl⟩ := List.mem_map.mp mem
    exact ⟨s,hit,ok⟩
  rintro ⟨s,mem,ok⟩
  exact ⟨_,List.mem_map_of_mem mem,ok⟩

theorem frame_iff (p : Checked) (d : Proc) (plan) :
    Signature (env p (frame d) plan) ↔ Signature (env p d plan) := by
  have same : (env p (frame d) plan).slots.toList = d.slots.map descriptor := slots d
  have args : (env p (frame d) plan).caller.args = d.args.map descriptor := rfl
  unfold Signature
  dsimp only
  simp only [same,args,List.zipIdx_map,List.forall_mem_map,Prod.map,id_eq,List.length_map,matches_,projected,
    List.map_map,Function.comp_def,locals]
  simp only [exists_mem]
  rfl

theorem claims_frame (p : Checked) (d : Proc) (plan) :
    Claims (env p (frame d) plan) ↔ Claims (env p d plan) := by
  have a : (env p (frame d) plan).caller.args = d.args.map descriptor := rfl
  have l : (env p (frame d) plan).caller.locals = d.locals.map descriptor := rfl
  have s : (env p (frame d) plan).caller.slots = d.slots.map descriptor := slots d
  simp only [Claims,a,l,s,List.forall_mem_map,matches_,local_window,List.map_map,Function.comp_def]
  rfl

theorem homes_frame (p : Checked) (d : Proc) (plan) :
    Homes (env p (frame d) plan) ↔ Homes (env p d plan) := by
  have same : (env p (frame d) plan).slots.toList = d.slots.map descriptor := slots d
  unfold Homes
  simp only [same,List.zipIdx_map,List.forall_mem_map,Prod.map,id_eq,projected]
  rfl

theorem locals_size (d : Proc) : (frame d).locals.length = d.locals.length := List.length_map _

private def replace (d : Proc) (xs : List Slot) := {d with args := d.args.map descriptor,locals := xs.map descriptor}

private theorem from_declared (rs : List Record) (d : Proc) :
    replace (Admission.declaredContract rs d) (Admission.declaredLocals rs d) = frame d := by
  unfold Admission.declaredContract Admission.declaredLocals
  split
  · rfl
  · simp only [replace,Admission.contract,Admission.uses,List.map_map,Function.comp_def,descriptor_uses]
    rfl

theorem frame_eq (head : Admission.contract a = Admission.declaredContract rs b)
    (tail : a.locals = Admission.declaredLocals rs b) : frame a = frame b := by
  change replace (Admission.contract a) a.locals = _
  rw [head,tail,from_declared]

theorem frame_contract (d : Proc) : frame (Admission.frameContract d) = frame d := rfl

end Vive.Core.Typing.Signature

namespace Vive.Core.Admission
open Typing

/-- Every resolved worker has the original normalized frame or a strict
    increase in local slots from elaboration. -/
theorem resolve_frame (work : resolveBody p scope methods d = .ok b) :
    Signature.frame b.decl = Signature.frame d ∨ d.locals.length < b.decl.locals.length := by
  obtain ⟨head,tail|more⟩ := resolveBody_frame work
  · exact .inl (Signature.frame_eq head tail)
  · exact .inr more

theorem Origin.Frame.signature_frame {o : Origin} (same : o.Frame q (o.candidate b)) :
    Signature.frame q.decl = Signature.frame b.decl := by
  have left := congrArg Signature.frame same.decl
  have right := congrArg Signature.frame (b.elaborate_frame (callees := o.batch.callees) (quiet := o.batch.withoutErr))
  simp only [Signature.frame_before] at left
  simp only [Signature.frame_contract] at right
  exact left.trans right

theorem Origin.Frame.external {o : Origin} {scope : CallScope} {methods : MethodTable} (shape : o.Frame q (o.candidate b)) (ran : resolveBody p scope methods d = .ok b) :
    (q.decl.nativeLeaf.isSome || q.decl.isMethod) = (d.nativeLeaf.isSome || d.isMethod) := by
  let external_ := fun d : Proc => d.nativeLeaf.isSome || d.isMethod
  change external_ q.decl = external_ d
  have left := congrArg external_ shape.signature_frame
  have right := congrArg external_ (Admission.resolveBody_contract ran)
  change external_ q.decl = external_ b.decl at left
  rw [left]
  unfold Admission.declaredContract at right
  split at right <;> exact right

private theorem length_eq (same : Signature.frame a = Signature.frame b) : a.locals.length = b.locals.length := by
  simpa only [Signature.locals_size] using congrArg (fun d : Proc => d.locals.length) same

theorem Origin.Produces.source_frame {o : Origin} (ok : o.Produces program mode excluded p) (mem : q ∈ p.procs) :
    ∃ d ∈ o.source.procs, d.name = q.decl.name ∧
      (Signature.frame q.decl = Signature.frame d ∨ d.locals.length < q.decl.locals.length) := by
  obtain ⟨d,member,b,resolve,same⟩ := ok.frame mem
  have shape := same.signature_frame
  have header := congrArg Proc.name (resolveBody_contract resolve)
  have name : (declaredContract o.source.records d).name = d.name := by
    unfold declaredContract
    split <;> rfl
  have eq := congrArg Proc.name shape
  refine ⟨d,member,(eq.trans (header.trans name)).symm,?_⟩
  rcases resolve_frame resolve with holds|more
  · exact .inl (shape.trans holds)
  · rw [length_eq shape]
    exact .inr more

theorem Origin.Produces.signature_of_frame {o : Origin} (ok : o.Produces program mode excluded p)
    (d : Proc) (member : d ∈ o.source.procs) (equal : Signature.frame target = Signature.frame d)
    (homes : Signature.Homes (env p target plan)) : Signature (env p target plan) := by
  rw [←Signature.homes_frame,equal,Signature.homes_frame] at homes
  rw [←Signature.frame_iff,equal,Signature.frame_iff]
  have rs : o.raw.records = p.records := by
    rw [ok.image,Methods.inherit_records,ByteLiterals.intern_records]
  have source_ := ok.declarations
  rw [rs] at source_
  exact Check.declaration_signature source_ member homes

theorem Origin.Produces.signature_of_count {o : Origin} (ok : o.Produces program mode excluded p) (mem : q ∈ p.procs)
    (size : ∀ d ∈ o.source.procs, d.name = q.decl.name → q.decl.locals.length ≤ d.locals.length)
    (homes : Signature.Homes (env p q.decl plan)) : Signature (env p q.decl plan) := by
  obtain ⟨d,member,same,frame | growth⟩ := ok.source_frame mem
  · exact ok.signature_of_frame d member frame homes
  have bound := size d member same
  omega

end Vive.Core.Admission

namespace Vive.Core
open Typing
namespace Check

private def stored (d : Proc) := {Admission.contract d with locals := d.locals}

private theorem stored_frame (d : Proc) : Signature.frame (stored d) = Signature.frame d := rfl

private theorem issued_contract (p : Program) (d : Proc) (xs : List Slot) :
    checkIssued p (stored d) xs = checkIssued p d xs := rfl

private theorem issued_append (same : Admission.contract e = Admission.contract d) (tail : e.locals = d.locals ++ xs)
    (ok : checkIssued p e xs = .ok ()) :
    Signature.frame e = Signature.frame {d with locals := d.locals ++ xs} ∧
      checkIssued p {d with locals := d.locals ++ xs} xs = .ok () := by
  let ext := {d with locals := d.locals ++ xs}
  have eq : stored e = stored ext := by
    simp only [stored,same,tail]
    rfl
  rw [←issued_contract,eq,issued_contract] at ok
  have key := congrArg Signature.frame eq
  simp only [stored_frame] at key
  exact ⟨key,ok⟩

theorem issued_signature (checked : checkDeclarations p ds mode = .ok out.records)
    (member : d ∈ ds.getD p.procs) (same : Admission.contract e = Admission.contract d)
    (tail : e.locals = d.locals ++ xs) (ok : checkIssued p e xs = .ok ())
    (homes : Signature.Homes (env out e plan)) : Signature (env out e plan) := by
  obtain ⟨key,ok⟩ := issued_append same tail ok
  rw [←Signature.homes_frame,key,Signature.homes_frame] at homes
  rw [←Signature.frame_iff,key,Signature.frame_iff]
  exact signature_append checked member xs ok homes

end Check

theorem Admission.Origin.Produces.claims {o : Admission.Origin} (ok : o.Produces program mode excluded p)
    (mem : q ∈ p.procs) : Signature.Claims (env p q.decl plan) := by
  obtain ⟨d,member,b,resolve,same⟩ := ok.frame mem
  obtain ⟨ext,xs,head,tail,issue,ct,ls⟩ := resolveBody_issued resolve
  obtain ⟨key,issued⟩ := Check.issued_append head tail issue
  have shape := same.signature_frame.trans ((Signature.frame_eq ct ls).trans key)
  rw [←Signature.claims_frame,shape,Signature.claims_frame]
  have sources := ok.declarations
  have rs : o.raw.records = p.records := by rw [ok.image,Methods.inherit_records,ByteLiterals.intern_records]
  rw [rs] at sources
  exact Check.claims_append sources member xs issued

theorem Admission.Origin.Produces.signature {o : Admission.Origin} (ok : o.Produces program mode excluded p)
    (mem : q ∈ p.procs) (homes : Signature.Homes (env p q.decl plan)) : Signature (env p q.decl plan) := by
  obtain ⟨d,member,b,resolve,same⟩ := ok.frame mem
  obtain ⟨extended,xs,head,tail,issued,ct,ls⟩ := resolveBody_issued resolve
  have shape := same.signature_frame.trans (Signature.frame_eq ct ls)
  rw [←Signature.homes_frame,shape,Signature.homes_frame] at homes
  rw [←Signature.frame_iff,shape,Signature.frame_iff]
  have sources := ok.declarations
  have rs : o.raw.records = p.records := by rw [ok.image,Methods.inherit_records,ByteLiterals.intern_records]
  rw [rs] at sources
  exact Check.issued_signature sources member head tail issued homes

theorem check_signature (done : check program = .ok p) (mem : q ∈ p.procs)
    (homes : Signature.Homes (env p q.decl plan)) : Signature (env p q.decl plan) := by
  obtain ⟨_,src⟩ := check_bodies done
  exact src.signature mem homes

theorem KeyLower.ConcreteImage.recheck_signature {image : KeyLower.ConcreteImage} (done : image.recheck = .ok p)
    (mem : q ∈ p.procs) (homes : Signature.Homes (env p q.decl plan)) : Signature (env p q.decl plan) := by
  obtain ⟨_,src⟩ := image.recheck_bodies done
  exact src.signature mem homes

end Vive.Core
