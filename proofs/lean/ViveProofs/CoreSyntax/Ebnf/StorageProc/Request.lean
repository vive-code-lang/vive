-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Shapes
import ViveProofs.CoreSyntax.Ebnf.System

/-! The storage syntax for bank and channel requests accepts
    a whole slot or a projected field at each place operand.
    A numeric bank operand is a bounded decimal word. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageProc.Request
open CoreSyntax.StorageOp (Place)
open Ebnf.StorageOp (Single)
open SystemOp (Decimal)

def Input (w : String) := Place w ∨ Decimal w

inductive Form : List String → Prop where
  | copy (d : Place dst) (a : Input left) (s : Place src) (b : Input right) (n : Input len) :
      Form ["copy",dst,left,src,right,len]
  | save (d : Place dst) (a : Input word) : Form ["save",dst,word]
  | restore (d : Place dst) (s : Place src) : Form ["restore",dst,src]
  | view (d : Place dst) (tree : View.Form ws prog) : Form ("views"::dst::ws)
  | channel (known : key ∈ Protocol.slotCommands) (src : Place w) : Form [key,w]
  | layout (known : key ∈ queries) (out : Place dst) (typed : Types.Form ty tree) : Form [key,dst,ty]

private theorem place (s : StorageProc.Link g) : Single g reg Place := s.values.single .place

private theorem bank (s : StorageProc.Link g) : Single g arg Input := by
  apply Single.select (s.forms "storage-bank-operand" operand (by simp [shapes]))
  exact Single.union (place s) (fun _ => SystemRules.decimal_iff)

private theorem first (h : Single g key p) :
    Accepts g (.seq key next) ws ↔ ∃ x rest, ws = x::rest ∧ p x ∧ Accepts g next rest := by
  rw [sequence]
  constructor
  · rintro ⟨_,rest,rfl,word,more⟩
    obtain ⟨x,rfl,xs⟩ := (h _).mp word
    exact ⟨x,rest,rfl,xs,more⟩
  · rintro ⟨x,t,rfl,one,more⟩
    exact ⟨[x],t,rfl,(h _).mpr ⟨x,rfl,one⟩,more⟩

theorem form_iff (s : StorageProc.Link g) (v : Views g) : Accepts g (.ref "storage-request") ws ↔ Form ws := by
  rw [reference (s.forms "storage-request" syntax_ (by simp [shapes]))]
  have reg_ := place s
  have arg_ := bank s
  have verbs := Ebnf.StorageOp.verbs (g := g) (vs := Protocol.slotCommands) (ne := by decide)
  have keys := Ebnf.StorageOp.verbs (g := g) (vs := queries) (ne := by decide)
  have ty : Single g (.token "TYPE-ARG") (fun w => ∃ tree, Types.Form w tree) := by
    intro words
    simp only [token_iff,vocabulary,isOk_iff,Types.read_iff]
  simp only [syntax_,choice,copy,save,restore,view,channel,layout,keyword,first reg_,first arg_,first verbs,first keys,reg_ _,arg_ _,ty _]
  constructor
  · rintro (a|b|c|d|e|f)
    · obtain ⟨_,rfl,_,_,rfl,x,_,_,rfl,y,_,_,rfl,z,_,_,rfl,w,_,rfl,n⟩ := a
      exact .copy x y z w n
    · obtain ⟨_,rfl,_,_,rfl,x,_,rfl,y⟩ := b
      exact .save x y
    · obtain ⟨_,rfl,_,_,rfl,x,_,rfl,y⟩ := c
      exact .restore x y
    · obtain ⟨_,rfl,_,_,rfl,x,tree⟩ := d
      obtain ⟨_,t⟩ := v.form tree
      exact .view x t
    · obtain ⟨_,_,rfl,k,_,rfl,x⟩ := e
      exact .channel k x
    · obtain ⟨_,_,rfl,k,_,_,rfl,x,_,rfl,_,term⟩ := f
      exact .layout k x term
  · intro h
    cases h with
    | view x t => exact .inr (.inr (.inr (.inl ⟨_,rfl,_,_,rfl,x,v.derive t⟩)))
    | layout k x term => exact .inr (.inr (.inr (.inr (.inr ⟨_,_,rfl,k,_,_,rfl,x,_,rfl,_,term⟩))))
    | copy | save | restore | channel => simp_all [and_assoc]

end ViveProofs.CoreSyntax.Ebnf.StorageProc.Request
