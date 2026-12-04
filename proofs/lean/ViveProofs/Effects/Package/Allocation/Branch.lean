-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Allocation.Payload

/-! Both emitted exit projections, live vectors and range rows
    refer to the final frame. Earlier positions survive all later
    allocation, including reuse in the second exit. -/
namespace ViveProofs.Effects.Package.Allocation
open Vive.Surface Vive.Surface.Package.Allocation
open Vive.Core.Result (bind_ok)

open Vive.Surface.Layout (Field)
open Vive.Surface.Package.Plan (Output Both)
open ViveProofs.Parser.Declarations (Covers spellings)
open Vive.Surface.Package (ranges)
open Vive.Compiler.Package (WordContract)
def CompleteExits (exits : Array ExitDecl) := ∀ x ∈ exits, Covers x.live x.payload

structure Image where
  source : ExitDecl
  arm : Layout.Arm
  table : Table

def Image.args (h : Image) := (h.source.payload.zip h.arm.fields).toList

def Image.live (h : Image) := groupNames h.table h.source.live.toList

def Image.constraints (h : Image) (env : TypeEnv) (edge : String) :=
  requirements env edge h.table h.args

def Image.projection (h : Image) (edge : String) : ExitProjection :=
  ⟨edge == "ok", h.arm.ordinal, (groupNames h.table h.source.payload.toList).toArray⟩

def Wire.attach (w : Wire) (env : TypeEnv) (edge : String) (h : Image) : Wire :=
  {yes := if edge == "ok" then h.live else w.yes
   no := if edge == "err" then h.live else w.no
   projections := w.projections ++ [h.projection edge]
   rows := w.rows ++ h.constraints env edge}

structure Deployed (e : TypeEnv) (s : Slots) (edge : String) (exits : Array ExitDecl)
    (arms : Array Layout.Arm) (image : Image) : Prop where
  chosen : exits.find? (·.edge.text == edge) = some image.source
  tag : arms.find? (·.tag == image.source.tag.text) = some image.arm
  count : image.source.payload.size = image.arm.fields.size
  placed : Placed e s image.table image.args

theorem Deployed.kept (h : Deployed e s edge xs arms image) (more : Retained s t) :
    Deployed e t edge xs arms image := ⟨h.chosen,h.tag,h.count,h.placed.kept more⟩

theorem deploy (h : Stock e p) (cover : CompleteExits xs)
    (ok : Package.Plan.branch e site xs arms p edge = .ok q) :
    Stock e q ∧ Retained p.result.slots q.result.slots ∧ ∃ g, Deployed e q.result.slots edge xs arms g ∧
      wire q.result = (wire p.result).attach e edge g := by
  unfold Package.Plan.branch at ok
  cases found : xs.find? (·.edge.text == edge) <;> rw [found] at ok
  · cases ok
  rename_i x
  dsimp only at ok
  cases choice : arms.find? (·.tag == x.tag.text) <;> rw [choice] at ok
  · cases ok
  rename_i a
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i count
  have size : x.payload.size = a.fields.size := by simpa using count
  simp only [pure_bind] at ok
  obtain ⟨fs,fields,ok⟩ := bind_ok ok
  obtain ⟨⟨plan,ns⟩,slots,ok⟩ := bind_ok ok
  obtain ⟨⟨lens,checks⟩,req,ok⟩ := bind_ok ok
  cases ok
  rw [←Array.foldlM_toList] at slots
  obtain ⟨supply,active,ls⟩ := members_issued _ h slots
  let g : Image := ⟨x,a,plan.assigned⟩
  have fits := fitted (cover x (Array.mem_of_find?_eq_some found)) size fields active
  refine ⟨⟨supply.stock.homes,supply.stock.assigned⟩,supply.slots,g,⟨found,choice,size,supply.stock.placed fits⟩,?_⟩
  obtain ⟨ns',requirements_⟩ := payload_rows req
  dsimp only at ns' requirements_ ls supply
  rw [Array.toList_zip,List.map_fst_zip (by simp [size])] at ns'
  have saved : lens = (groupNames plan.assigned x.payload.toList).toArray := by
    rw [←ns',Array.toArray_toList]
  have ln : ns.toList = groupNames plan.assigned x.live.toList := ls
  rw [←supply.pending]
  simp only [wire,Wire.attach,Image.live,Image.projection,Image.constraints,Image.args,g,
    Array.toList_append,Array.push_toList,requirements_,saved]
  split <;> split <;> simp [ln]

structure Manifest (e : TypeEnv) (s : Slots) (t : Ty) (xs : Array ExitDecl) (yes no : Image) : Prop where
  ok : Deployed e s "ok" xs (Layout.arms e t) yes
  err : Deployed e s "err" xs (Layout.arms e t) no

def paired (e : TypeEnv) (yes no : Image) : Wire :=
  ⟨yes.live,no.live,[yes.projection "ok",no.projection "err"],yes.constraints e "ok" ++ no.constraints e "err"⟩

theorem split_layout (cover : CompleteExits xs) (ok : Package.Plan.split e t site xs s = .ok r) :
    ∃ yes no, Manifest e r.slots t xs yes no ∧ wire r = paired e yes no := by
  unfold Package.Plan.split at ok
  dsimp only at ok
  split at ok <;> try contradiction
  simp only [pure_bind] at ok
  obtain ⟨p,one,ok⟩ := bind_ok ok
  obtain ⟨q,two,ok⟩ := bind_ok ok
  cases ok
  obtain ⟨first,_,x,left,earlier⟩ := deploy (Stock.empty s) cover one
  obtain ⟨_,more,y,right,later⟩ := deploy first cover two
  refine ⟨x,y,⟨left.kept more,right⟩,?_⟩
  rw [later,earlier]
  rfl

end ViveProofs.Effects.Package.Allocation
