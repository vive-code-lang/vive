-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Qualified
import ViveProofs.CoreSyntax.Decode.Words

/-! Qualified operations of the three standard libraries select
    their protocol reader in the actual Core decoder. Integer,
    lane and float dispatch occupy disjoint name prefixes. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Core
open Vive.Std (Library)
open Vive.Std.Primitives (lower)

private theorem initial (lib : Library) (name : String) :
    ∃ c ∈ ['c','p','t'], (qualified lib name).toList.head? = some c := by
  cases lib
  · exact ⟨'c',by simp,rfl⟩
  · exact ⟨'p',by simp,rfl⟩
  · exact ⟨'t',by simp,rfl⟩

private theorem other (lib : Library) (name : String) (out : c ∉ ['c','p','t']) :
    (qualified lib name).toList.head? ≠ some c := by
  obtain ⟨x,mem,e⟩ := initial lib name
  intro bad
  exact out (Option.some.inj (e.symm.trans bad) ▸ mem)

private theorem integer (lib : Library) (name : String) : IntFn.parse? (qualified lib name) = none := by
  have starts (w : String) (op : IntFn) (h : IntFn.parse? w = some op) : w.toList.head? = some 'i' := by
    unfold IntFn.parse? at h
    split at h <;> first | rfl | contradiction
  cases parsed : IntFn.parse? (qualified lib name)
  · rfl
  · exact False.elim (other lib name (by decide) (starts _ _ parsed))

private theorem lane (lib : Library) (name : String) : IR.LaneOp.parse? (qualified lib name) = none := by
  cases parsed : IR.LaneOp.parse? (qualified lib name)
  · rfl
  exfalso
  apply other lib name (c := 'l') (by decide)
  rw [(IR.LaneOp.parse?_iff ..).mp parsed]
  rfl

private theorem float (lib : Library) (name : String) : (qualified lib name).startsWith "fp." = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨rest,eq⟩ := (Text.startsWith_iff ..).mp yes
  apply other lib name (c := 'f') (by decide)
  rw [eq]; rfl

theorem namespace_ (lib : Library) (tail : String) : ((qualified lib tail).splitOn ".").head! = lib.name := by
  have plain : ∀ c ∈ lib.name.toList, c != '.' := fun c mem => bne_iff_ne.mpr (fun eq => lib_plain lib (eq ▸ mem))
  rw [show ((qualified lib tail).splitOn ".").head! = _ from Text.splitOn_head _ '.']
  have eq : (qualified lib tail).toList = lib.name.toList ++ '.'::tail.toList := by simp [qualified]
  rw [eq,List.takeWhile_append_of_pos plain]
  simp

theorem reader (lib : Library) (verb : String) (args : List String) (p : Program) (s : Check.OperandScope) :
    Check.resolveOp p s (qualified lib verb::args) =
      (do let op ← lower s.decl.imports (s.decl.slots.map (·.name)) (qualified lib verb::args); return Op.protocol op) := by
  have dot : (qualified lib verb).contains '.' := by rw [Text.contains_iff]; simp [qualified]
  have found : Library.resolve lib.name = .ok lib := library_iff.mpr rfl
  cases args <;> simp [Check.resolveOp,integer,lane,float,namespace_,dot,found,Except.isOk,Except.toBool]

theorem resolve_iff (lib : Library) : Check.resolveOp p s (qualified lib verb::args) = .ok out ↔
    ∃ op, Command (s.decl.slots.map (·.name)) (qualified lib verb::args) op ∧ op.library ∈ s.decl.imports ∧
      out = Op.protocol op := by
  rw [reader,Header.bind_iff]
  simp only [lower_iff,pure,Except.pure,Except.ok.injEq]
  simp only [and_assoc,eq_comm]

theorem admitted {s : Check.OperandScope} (original : Primitive (s.decl.slots.map (·.name)) lib (verb::args) op) :
    Check.resolveOp p s (qualified lib verb::args) = .ok (.protocol op) ↔ lib ∈ s.decl.imports := by
  rw [resolve_iff]
  constructor
  · rintro ⟨_,_,imp,eq⟩
    cases eq
    rwa [original.library] at imp
  · intro h
    exact ⟨op,⟨lib,verb,args,rfl,original⟩,by rwa [original.library],rfl⟩

private theorem not_direct (prefix_ : ws = qualified lib verb :: tail) : ¬Decode.Direct ws := by
  have dot : '.' ∈ (ws.headD "").toList := by rw [prefix_]; simp [qualified]
  rintro ⟨_,d⟩
  have off : '.' ∉ (ws.headD "").toList := by cases d <;> simp only [List.headD_cons] <;> decide
  exact off dot

theorem instruction_iff (cut : CoreSyntax.Cut Decode.operand line.words (qualified lib verb::args) edge.words)
    (source : line.literalTable = none) :
    Check.resolveLine p s labels size pc line none = .ok ins ↔
      ∃ op, Command (s.decl.slots.map (·.name)) (qualified lib verb::args) op ∧ op.library ∈ s.decl.imports ∧
        Decode.Connected labels size pc (.protocol op) edge ins := by
  have plain := not_direct (ws := line.words) cut.source
  rw [Decode.operand_iff plain cut]
  have off : ¬Decode.Layout (qualified lib verb::args) := by
    rintro ⟨q,_,_,eq⟩
    have ns := namespace_ lib verb
    rw [(List.cons.inj eq).1,show (q.op.splitOn ".").head! = _ from Text.splitOn_head _ '.'] at ns
    cases lib <;> cases q <;> exact absurd ns (by decide)
  simp only [source,Decode.Primitive,Decode.ordinary off,resolve_iff]
  constructor
  · rintro ⟨_,⟨_,input,scope,rfl⟩,link⟩
    exact ⟨_,input,scope,link⟩
  · rintro ⟨_,input,scope,link⟩
    exact ⟨_,⟨_,input,scope,rfl⟩,link⟩

end ViveProofs.CoreSyntax.Protocol

