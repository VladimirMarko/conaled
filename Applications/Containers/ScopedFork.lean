import SquareKit.DependentTheoryMaps.PairEdit
import Applications.Containers.Junction

/-! Project two scoped paths for the generic longest prefix and layer cost. -/
namespace SquareKit.DependentTheoryMaps.Site
open Applications.Containers Applications.Containers.Path

set_option autoImplicit false
set_option warningAsError true

variable {S : Signature} {V : Type} {t : Expr S V} {x y : V}

def shape (S : Signature) : Container := ⟨S.Symbol,fun s => Fin (S.arity s)⟩

def frames : {V : Type} → {t : Expr S V} → {x : V} →
    Site S t x → List (Frame (shape S) Unit)
  | _, _, _, .here _ => []
  | _, .app s _, _, .child i p => ⟨⟨s,i⟩,fun _ => ()⟩ :: frames p

def trace (p : Site S t x) := p.frames.map address

theorem addresses (p : Site S t x) : p.trace.map (fun z => z.2.val) = p.path := by
  induction p with
  | here => rfl
  | child i p ih => exact congrArg (i.val :: ·) ih

theorem fork (p : Site S t x) (q : Site S t y) (h : p.path ≠ q.path) :
    ∃ f : Fork (shape S) Unit, f.first = p.trace ∧ f.second = q.trace := by
  induction p with
  | here => cases q; exact (h rfl).elim
  | @child V s xs x i p ih =>
    cases q with
    | child j q =>
      by_cases e : i = j
      · subst j
        obtain ⟨f,l,r⟩ := ih q (fun eq => h (congrArg (i.val :: ·) eq))
        refine ⟨{ f with stem := ⟨⟨s,i⟩,fun _ => ()⟩ :: f.stem },?_,?_⟩
        · exact congrArg ((⟨s,i⟩ : (shape S).Idx) :: ·) l
        · exact congrArg ((⟨s,i⟩ : (shape S).Idx) :: ·) r
      · exact ⟨⟨[],s,i,j,e,fun _ => (),p.frames,q.frames⟩,rfl,rfl⟩

end SquareKit.DependentTheoryMaps.Site

namespace SquareKit.DependentTheoryMaps.Site
open Applications.Containers Applications.Containers.Path

set_option autoImplicit false
set_option warningAsError true

variable {S : Signature} {V : Type} {t : Expr S V} {x y : V}

def copies : List Nat → List Nat → Nat
  | i :: l, j :: r => if i = j then copies l r + 1 else l.length + r.length + 1
  | _, _ => 0

theorem savings (p : Site S t x) (q : Site S t y) (h : p.path ≠ q.path) :
    ∃ f : Fork (shape S) Unit, f.first = p.trace ∧ f.second = q.trace ∧
      (∀ xs, xs <+: p.trace → xs <+: q.trace → xs <+: f.stem.map address) ∧
      copies p.path q.path + (f.stem.length + 1) = p.path.length + q.path.length := by
  obtain ⟨f,l,r⟩ := fork p q h
  refine ⟨f,l,r,fun xs u v => f.longest (l.symm ▸ u) (r.symm ▸ v),?_⟩
  rw [← addresses p,← addresses q,← l,← r,List.length_map,List.length_map]
  have g := (f.savings (fun _ => ()) () ()).2
  rw [← g]
  congr 1
  rw [Fork.first,Fork.second,List.map_append,List.map_append]
  have ne : f.i.val ≠ f.j.val := fun eq => f.ne (Fin.ext eq)
  rw [Fork.measuredBuild, Fork.measured_eq, Fork.measured_eq, Fork.measured_eq]
  dsimp only
  induction f.stem with
  | nil =>
    simp only [List.map_nil,List.nil_append]
    erw [List.map_cons,List.map_cons,copies,ite_eq_right ne]
    simp
  | cons z zs ih =>
    simp only [List.map_cons,List.cons_append,copies,↓reduceIte,List.length_cons]
    rw [ih]; omega

end SquareKit.DependentTheoryMaps.Site
