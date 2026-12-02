-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Annotation.Expressions

namespace Vive.Surface.Annotation

def Ascribed (env : TypeEnv) (annotation : Option Token) (ty : Ty) : Prop :=
  Elaboration.Storable ty ∧ (annotation.map (fun t => env.annotation t.text)).getD ty = ty

instance : Decidable (Ascribed env ann ty) := by unfold Ascribed; infer_instance

abbrev Count (c : Context) (ty : Ty) :=
  (c.env.domain ty).any (fun d => d.lower == 0 && d.upper ≤ 2^64-1) = true

abbrev StmtArm := Token × Array Token × Array Stmt

/-- A launch is syntax around one worker call. The elaborator records
    the call's type and uses it as the payload of the observation. -/
def launch? : Expr → Option (Token × Expr)
  | .propagate _ (.spawn group workers) =>
    match workers.toList with
    | [.ret _ (some (.call t args))] => some (group,.call t args)
    | _ => none
  | _ => none

def parent (env : TypeEnv) : Ty → Bool
  | .result _ err => (env.domain err).any fun d => d.lower == 0 && d.upper == 0
  | _ => false

def owner? (env : TypeEnv) : Ty → Option Ty
  | .result t _ => if env.isResource t then some t else none
  | _ => none

abbrev Launch (c : Context) (vars : Locals) (decl : Option Token) (target : Token) (call : Expr) :=
  decl.isNone ∧ vars.group = some target.text ∧ (c.label call matches some (some (.procedure _)))

inductive Block (c : Context) : Locals → List Stmt → Prop where
  | empty : Block c vars []
  | refuse : Block c vars [.ret site none]
  | ret (value : Typed c vars e) (result : c.type e = c.fn.result) :
      Block c vars [.ret site (some e)]
  | task (valid : parent c.env c.fn.result)
      (body : Block c {vars with group := some name.text} nested.toList) (rest : Block c vars xs) :
      Block c vars (.taskScope name nested :: xs)
  | launch (worker : launch? e = some (target,call)) (valid : Launch c vars decl target call)
      (payload : Typed c vars call) (rest : Block c (vars.insert n (c.type call) true) xs) :
      Block c vars (.bind n decl e :: xs)
  | capture (value : Typed c vars e) (bound : Binding c n (c.type e))
      (host : c.type e matches .host _ | .hostSlice _) (rest : Block c (vars.insert n (c.type e)) xs) :
      Block c vars (.capture n e :: xs)
  | owner (value : Typed c vars e) (output : owner? c.env (c.type e) = some ty)
      (bound : Binding c n ty) (rest : Block c (vars.insert n ty) xs) :
      Block c vars (.usingOwner policy n e :: xs)
  | bind (simple : launch? e = none) (value : Typed c vars e) (bound : Binding c n (c.type e))
      (ann : Ascribed c.env decl (c.type e)) (rest : Block c (vars.insert n (c.type e)) xs) :
      Block c vars (.bind n decl e :: xs)
  | assign (value : Typed c vars e) (bound : Binding c n (c.type e))
      (same : Elaboration.Storable (c.type e) ∧ Refers c vars n (c.type e)) (rest : Block c vars xs) :
      Block c vars (.assign n e :: xs)
  | branch (condition : Typed c vars e) (bool : c.type e = boolean)
      (left : Block c vars yes.toList) (right : Block c vars no.toList) (rest : Block c vars xs) :
      Block c vars (.branch e yes no :: xs)
  | loop (condition : Typed c vars e) (bool : c.type e = boolean)
      (nested : Block c vars body.toList) (rest : Block c vars xs) :
      Block c vars (.loop e body :: xs)
  | count (limit : Typed c vars e) (range : Count c (c.type e)) (index : Binding c n (c.type e))
      (nested : Block c (vars.insert n (c.type e)) body.toList) (rest : Block c vars xs) :
      Block c vars (.count n e body :: xs)
  | transfer : Block c vars [.transfer t]
  | matchValue (input : Typed c vars e) (all : c.Exhaustive (c.type e) (arms.map (·.1.text)))
      (patterns : ∀ a : StmtArm, a ∈ arms.toList → Pattern c (c.type e) a.1 a.2.1)
      (bodies : ∀ a : StmtArm, a ∈ arms.toList →
        Block c (bindings vars a.2.1 (c.payload (c.type e) a.1)) a.2.2.toList)
      (rest : Block c vars xs) :
      Block c vars (.matchValue t e arms :: xs)
  | patternBind (input : Typed c vars e) (pattern : Pattern c (c.type e) t ns)
      (fail : Block c vars otherwise.toList) (rest : Block c (bindings vars ns (c.payload (c.type e) t)) xs) :
      Block c vars (.patternBind t ns e otherwise :: xs)
  | unpack (input : Typed c vars e) (record : c.env.isRecord (c.type e))
      (fields : Binds c ns ((c.env.fields (c.type e)).map (·.2)))
      (rest : Block c (bindings vars ns ((c.env.fields (c.type e)).map (·.2))) xs) :
      Block c vars (.unpack t ns e :: xs)
  | assignField (value : Typed c vars e) (bound : Binding c n ty) (found : Refers c vars n ty)
      (record : c.env.isRecord ty) (field : field? c.env ty t.text = some (c.type e)) (rest : Block c vars xs) :
      Block c vars (.assignField n t e :: xs)
  | store (index : Typed c vars i) (value : Typed c vars e)
      (bound : Binding c n (.view .mutableBytes)) (found : Refers c vars n (.view .mutableBytes))
      (pos : Numeric c.env (c.type i) ∨ c.type i = .rawWord)
      (num : Numeric c.env (c.type e) ∨ c.type e = .rawWord) (rest : Block c vars xs) :
      Block c vars (.store n i e :: xs)

private theorem listSize (xs : Array Stmt) : sizeOf xs.toList < sizeOf xs := by cases xs; simp

def block (c : Context) (vars : Locals) (stmts : List Stmt) : Check (Block c vars stmts) := do
  match stmts with
  | [] => return ⟨.empty⟩
  | [.ret _ none] => return ⟨.refuse⟩
  | [.ret s (some e)] =>
    let value ← derive c vars e
    let result ← require s "wrong return type" (c.type e = c.fn.result)
    return ⟨.ret value.down result.down⟩
  | .taskScope name nested :: xs =>
    let valid ← require name.toSite "scope requires a Result with a singleton-zero error" (parent c.env c.fn.result)
    let body ← block c {vars with group := some name.text} nested.toList
    let rest ← block c vars xs
    return ⟨.task valid.down body.down rest.down⟩
  | .capture n e :: xs =>
    let value ← derive c vars e
    let ok ← require n.toSite "capture must preserve the host path type"
      (Binding c n (c.type e) ∧ (c.type e matches .host _ | .hostSlice _))
    let rest ← block c (vars.insert n (c.type e)) xs
    return ⟨.capture value.down ok.down.1 ok.down.2 rest.down⟩
  | .usingOwner _ n e :: xs =>
    let value ← derive c vars e
    match owner : owner? c.env (c.type e) with
    | none => throw ⟨n.toSite,"expected a Result with a resource payload"⟩
    | some ty =>
      let bound ← require n.toSite "wrong owner binding" (Binding c n ty)
      let rest ← block c (vars.insert n ty) xs
      return ⟨.owner value.down owner bound.down rest.down⟩
  | .bind n ann e :: xs =>
    match worker : launch? e with
    | some (target,call) =>
      let valid ← require n.toSite "launch must call a worker in the enclosing scope" (Launch c vars ann target call)
      let payload ← derive c vars call
      let rest ← block c (vars.insert n (c.type call) true) xs
      return ⟨.launch worker valid.down payload.down rest.down⟩
    | none =>
      let value ← derive c vars e
      let bound ← require n.toSite "binding disagrees with its value or declared type"
        (Binding c n (c.type e) ∧ Ascribed c.env ann (c.type e))
      let rest ← block c (vars.insert n (c.type e)) xs
      return ⟨.bind worker value.down bound.down.1 bound.down.2 rest.down⟩
  | .assign n e :: xs =>
    let value ← derive c vars e
    let same ← require n.toSite "assignment changes the nominal type"
      (Binding c n (c.type e) ∧ Elaboration.Storable (c.type e) ∧ Refers c vars n (c.type e))
    let rest ← block c vars xs
    return ⟨.assign value.down same.down.1 same.down.2 rest.down⟩
  | .branch e yes no :: xs =>
    let condition ← derive c vars e
    let bool ← require e.site "branch requires Bool" (c.type e = boolean)
    let left ← block c vars yes.toList
    let right ← block c vars no.toList
    let rest ← block c vars xs
    return ⟨.branch condition.down bool.down left.down right.down rest.down⟩
  | .loop e body :: xs =>
    let condition ← derive c vars e
    let bool ← require e.site "loop requires Bool" (c.type e = boolean)
    let nested ← block c vars body.toList
    let rest ← block c vars xs
    return ⟨.loop condition.down bool.down nested.down rest.down⟩
  | .count n e body :: xs =>
    let limit ← derive c vars e
    let index ← require n.toSite "invalid iteration domain" (Count c (c.type e) ∧ Binding c n (c.type e))
    let nested ← block c (vars.insert n (c.type e)) body.toList
    let rest ← block c vars xs
    return ⟨.count limit.down index.down.1 index.down.2 nested.down rest.down⟩
  | [.transfer _] => return ⟨.transfer⟩
  | .matchValue t e arms :: xs =>
    let input ← derive c vars e
    let all ← require t.toSite "match does not cover each alternative once" (c.Exhaustive (c.type e) (arms.map (·.1.text)))
    let patterns ← each arms.toList fun arm _ =>
      require arm.1.toSite "wrong match payload" (Pattern c (c.type e) arm.1 arm.2.1)
    let bodies ← each arms.toList fun arm _m =>
      block c (bindings vars arm.2.1 (c.payload (c.type e) arm.1)) arm.2.2.toList
    let rest ← block c vars xs
    return ⟨.matchValue input.down all.down patterns.down bodies.down rest.down⟩
  | .patternBind t ns e otherwise :: xs =>
    let input ← derive c vars e
    let pattern ← require t.toSite "wrong pattern payload" (Pattern c (c.type e) t ns)
    let fail ← block c vars otherwise.toList
    let rest ← block c (bindings vars ns (c.payload (c.type e) t)) xs
    return ⟨.patternBind input.down pattern.down fail.down rest.down⟩
  | .unpack t ns e :: xs =>
    let input ← derive c vars e
    let fields := (c.env.fields (c.type e)).map (·.2)
    let unpack ← require t.toSite "wrong record bindings" (c.env.isRecord (c.type e) ∧ Binds c ns fields)
    let rest ← block c (bindings vars ns fields) xs
    return ⟨.unpack input.down unpack.down.1 unpack.down.2 rest.down⟩
  | .assignField n t e :: xs =>
    let value ← derive c vars e
    match found : c.fn.bindings[n.toSite.key]? with
    | none => throw ⟨n.toSite,"no record to update"⟩
    | some ty =>
      let valid ← require t.toSite "wrong field type" (Refers c vars n ty ∧ c.env.isRecord ty ∧ field? c.env ty t.text = some (c.type e))
      let rest ← block c vars xs
      return ⟨.assignField value.down found valid.down.1 valid.down.2.1 valid.down.2.2 rest.down⟩
  | .store n i e :: xs =>
    let index ← derive c vars i
    let value ← derive c vars e
    let target ← require n.toSite "store requires edit Bytes"
      (Binding c n (.view .mutableBytes) ∧ Refers c vars n (.view .mutableBytes))
    let pos ← require i.site "invalid store index" (Numeric c.env (c.type i) ∨ c.type i = .rawWord)
    let num ← require e.site "invalid store value" (Numeric c.env (c.type e) ∨ c.type e = .rawWord)
    let rest ← block c vars xs
    return ⟨.store index.down value.down target.down.1 target.down.2 pos.down num.down rest.down⟩
  | st :: _ => throw ⟨st.site,"statement outside the value typing rules"⟩
termination_by sizeOf stmts
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals first
    | have := listSize yes; omega
    | have := listSize no; omega
    | have := listSize body; omega
    | have := listSize nested; omega
    | have := listSize otherwise; omega
    | have := listSize arm.2.2
      have sm := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp _m)
      rcases arm with ⟨_,_,_⟩
      simp at sm this ⊢
      omega

end Vive.Surface.Annotation
