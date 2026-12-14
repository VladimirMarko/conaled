import Examples.PacketOrigin

/-! For a marked terminal selection, discard both old selectors. -/
namespace SquareKit.FinalPacket.Origin
open FirstOrderCompiler LanguagePacket PacketInteraction
open OpenPacket (Index)

variable {Γ : Ctx}

structure Only where
  Carrier : Ctx → Type
  request : ∀ {Γ}, Index Γ → Carrier Γ
  bind : ∀ {Γ}, Index Γ → Carrier (.base :: Γ) → Carrier Γ

def Only.fill (M : Only) : Algebra := ⟨M.Carrier,M.request,M.request,M.bind⟩
def restrict (E : Extended) : Only := ⟨E.Carrier,E.request,E.bind⟩

theorem no_host (E : Extended) (t : Tree Γ) (h : fold endsExtra t = true) :
    fold (restrict E).fill t = fold { E.toAlgebra with extra := E.request } t := by
  induction t with
  | host => cases h
  | extra => rfl
  | bind x b ih => exact congrArg (E.bind x) (ih h)

def runOnly (p : Source Γ) (_ : p.requested = true) (M : Only) : M.Carrier Γ :=
  p.erase.run M.fill

theorem runOnly_eq (p : Source Γ) (h : p.requested = true) (E : Extended) :
    runOnly p h (restrict E) = p.run E := by
  have f := (uniform_iff p.erase.run).mp p.erase.uniform
  unfold runOnly Source.run
  rw [ite_eq_left h, ← f, ← f { E.toAlgebra with extra := E.request }]
  exact no_host E _ ((f endsExtra).trans (p.legal h))

theorem runOnly_map {M N : Only} (map : ∀ {Γ}, M.Carrier Γ → N.Carrier Γ)
    (request : ∀ {Γ} (x : Index Γ), map (M.request x) = N.request x)
    (bind : ∀ {Γ} (x : Index Γ) b, map (M.bind x b) = N.bind x (map b))
    (p : Source Γ) (h : p.requested = true) :
    map (runOnly p h M) = runOnly p h N :=
  p.erase.uniform (show Hom M.fill N.fill from ⟨map,request,request,bind⟩)

end SquareKit.FinalPacket.Origin
