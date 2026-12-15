-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Acquire.Reader
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply

/-! Certify the publication of a scoped iterator by the selected call.
    The two physical spans end at the call and its selected continuation. -/
namespace Vive.Core.Reference.Library.WordDeque.Acquire
open Adapter Collection.Dense.Edit

structure Arm (proc : CheckedProc) (q : Operation) where
  pc : Nat
  name : String
  types : List Ty
  actual : List Nat
  yes : Nat
  no : Nat
  slot : Nat
  selected : proc.code[pc]? = some (.step (.call name types actual []) yes no)
  placed : actual[q.arity.size+1]? = some slot

def Arm.enters (a : Arm proc q) (p : Checked) (input : Slots) (r : Request) (fuel : Nat) :=
  ∀ ks, ∃ i j before after, i+j ≤ fuel ∧
    let call := Machine.Next.next ⟨proc,a.pc,before⟩ ks r.mem
    let exit := if (q.role r).isSome then a.yes else a.no
    Machine.Span p r.policy i (.next (Machine.frame proc input) ks r.mem) call ∧
    Machine.Span p r.policy j call (.next ⟨proc,exit,after⟩ ks r.mem) ∧
    before[a.slot]? = some none ∧ after[a.slot]? = some (q.result r) ∧ Prefix (q.args r).pop after

theorem carries (x : Input UInt64 s) (a : Arm proc q) (t : Frame)
    (h : t[a.slot]? = some (if s.ok q then .object (token q) else .vacant)) (v : Prefix (args q).pop t) :
    ((env x).slots t)[a.slot]? = some (q.result x.val) ∧
    Prefix (q.args x.val).pop ((env x).slots t) := by
  refine ⟨?_,?_⟩
  · simp only [Env.slots,Array.getElem?_map,h,Option.map_some,Operation.result,Operation.role,eligible x q]
    cases s.ok q
    · rfl
    · exact congrArg (some ∘ some) (role x q)
  cases q <;> exact (env x).prefix v

abbrev seen (f : Option Format) (q : Operation) :=
  f.elim (q.spec (α:=UInt64) false) (fun tag => tag.returned ∘ q.spec false)

private def check [DecidableEq Instr] (p : Checked) (l : Option Format) (a : Arm proc q) (s : Case) :
    Option (Plan (fun _ fuel => ∀ x : Input UInt64 s, a.enters p (seen l q x.val).args x.val fuel)) := do
  let reader := (cases_ (α:=UInt64) p q false).reader s
  let root := if l = some .pair then (args q).push .vacant else args q
  let pre ← reader.prelude? proc a.pc root
  match found : Machine.findProc p a.name with
  | .error _ => none
  | .ok target =>
    let b := Binding.whole (env (α:=UInt64) (s:=s)) pre.out a.actual
    let w ← reader.summarize? target b.passed pre.final
    let next := b.resumed w.out
    if h : target.decl.nativeLeaf.isSome = false ∧ a.actual.length ≤ w.out.size ∧
        w.ok = s.ok q ∧ pre.out[a.slot]? = some .vacant ∧
        next[a.slot]? = some (if s.ok q then .object (token q) else .vacant) ∧
        Prefix (args q).pop next then
      return ⟨pre.cost.call w.cost,fun n fuel limit x ks => by
        obtain ⟨plain,enough,ok,fresh,wrote,kept⟩ := h
        obtain ⟨i,hi,path⟩ := pre.path.span x ks
        obtain ⟨j,hj,run⟩ := Machine.Span.call (f:=site env proc a.pc pre.out x) (ks:=ks)
          a.selected (b.prepare x) found plain (w.returns x) (b.resume x w.out enough)
        have eq : (env x).slots root = (seen l q x.val).args := by
          unfold root
          rcases l with _ | (_ | _ | _) <;> cases q <;> rfl
        have status : w.ok = (q.role x.val).isSome := by
          exact ok.trans (Bool.eq_iff_iff.mpr ((eligible x q).symm.trans (accepted q x.val).symm))
        rw [←eq]
        refine ⟨i,j,_,_,?_,path,?_,?_,carries x a next wrote kept⟩
        · rw [Cost.call_bound] at limit
          change i ≤ pre.cost.fixed at hi
          change j ≤ w.cost.fixed+1 at hj
          unfold Cost.bound at limit
          omega
        · rw [← status]; exact run
        · simp [Env.slots,fresh,Env.value]⟩
    none

structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) where
  layout : Option Format
  arm : Arm proc q
  observer : Implementation (seen layout q) p proc
  plan : Plan (fun _ fuel => ∀ s (x : Input UInt64 s), arm.enters p (seen layout q x.val).args x.val fuel)

theorem Certificate.entered (c : Certificate p proc q) (r : Request) :
    c.arm.enters p (seen c.layout q r).args r c.plan.cost.fixed :=
  c.plan.proves 0 _ (Nat.le_refl _) (classify r) ⟨r,rfl⟩

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) :
    Option (Certificate p proc q) := do
  let n := q.arity.size+1
  let l : Option Format ← match (proc.decl.args.drop n).map (·.ty) with
    | [Ty.word] => some none
    | [Ty.named name _] => if Format.sum? p name = some .result then some (some .result) else none
    | [Ty.word,.word] => some (some .pair)
    | _ => none
  let cfg := cases_ (α:=UInt64) p q false
  let observe : (form : Option Format) → Option (Implementation (seen form q) p proc)
    | none => cfg.certify? proc
    | some t => t.read? cfg (fun _ _ => ⟨_,rfl⟩) proc
  let pc ← proc.code.findIdx? fun op => op matches .step (.call ..) ..
  match h : proc.code[pc]? with
  | some (.step (.call name ts actual []) y no) =>
    match k : actual[n]? with
    | none => none
    | some i =>
      let arm : Arm proc q := ⟨pc,name,ts,actual,y,no,i,h,k⟩
      return ⟨l,arm,← observe l,← Plan.partition cfg.all cfg.covers (check p l arm)⟩
  | _ => none

end Vive.Core.Reference.Library.WordDeque.Acquire
