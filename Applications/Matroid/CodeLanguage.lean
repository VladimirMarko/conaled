import Applications.Languages.Machines
import Applications.Matroid.CodeTrellis
import Applications.Matroid.SyndromeDecoder

/-! # Derivatives of a linear block language in a prescribed order -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker.CodeLanguage
open LanguageDerivatives SyndromeDecoder
variable {E : Type} {n : ℕ} (e : Fin n ≃ E) (C : Submodule Bit (E → Bit))

def word (x : E → Bit) := List.ofFn (x ∘ e)
def language : Language Bit := {w | ∃ c : C, word e c.val = w}
def after (u : List Bit) := residualWord u (language e C)
def pre (i : Fin (n+1)) (x : E → Bit) := (word e x).take i.val
def post (i : Fin (n+1)) (x : E → Bit) := (word e x).drop i.val

@[simp] theorem length_word (x) : (word e x).length = n := List.length_ofFn

theorem word_injective : Function.Injective (word e) := by
  intro x y h
  have he : x ∘ e = y ∘ e := List.ofFn_injective h
  exact funext fun i => by simpa using congrFun he (e.symm i)

theorem mem_language (x) : word e x ∈ language e C ↔ x ∈ C := by
  constructor
  · rintro ⟨c,h⟩
    exact word_injective e h ▸ c.property
  exact fun h => ⟨⟨x,h⟩,rfl⟩

theorem length_after {u s} (h : s ∈ after e C u) : u.length + s.length = n := by
  obtain ⟨c,hc⟩ := h
  simpa using congrArg List.length hc.symm

variable (i : Fin (n+1))

@[simp] theorem length_pre (x) : (pre e i x).length = i.val := by
  simp [pre,Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)]

theorem pre_succ (j : Fin n) (x) :
    pre e j.succ x = pre e j.castSucc x ++ [x (e j)] := by
  have h : j.val < (word e x).length := by simp
  simpa [pre,word] using (List.take_append_getElem h).symm

theorem pre_post (x y) :
    pre e i x ++ post e i y = word e (spliceWord (beforeCut e i) x y) := by
  apply List.ext_getElem (by simp [post]; omega)
  intro j h h'
  have hj : j < n := by simpa using h'
  by_cases he : j < i.val
  · rw [List.getElem_append_left (by simpa using he)]
    simp only [pre,word,List.getElem_take,List.getElem_ofFn,Function.comp_apply]
    exact (spliceWord_of_mem (beforeCut e i) _ _ (by simpa [beforeCut] using he)).symm
  rw [List.getElem_append_right (by rw [length_pre]; omega)]
  simp only [post,word,List.getElem_drop,List.getElem_ofFn,Function.comp_apply,length_pre]
  have hi : i.val + (j - i.val) = j := by omega
  rw [spliceWord_of_notMem (beforeCut e i) _ _ (by simpa [beforeCut] using he)]
  exact congrArg (fun a => y (e a)) (Fin.ext hi)

theorem accepts_cross (x y : C) :
    post e i y.val ∈ after e C (pre e i x.val) ↔
      codeState C (beforeCut e i) x = codeState C (beforeCut e i) y := by
  change pre e i x.val ++ post e i y.val ∈ language e C ↔ _
  rw [pre_post,mem_language,codeState_eq_iff]

theorem after_iff (x : C) (s : List Bit) :
    s ∈ after e C (pre e i x.val) ↔ ∃ y : C,
      codeState C (beforeCut e i) x = codeState C (beforeCut e i) y ∧ post e i y.val = s := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := h
    have he : post e i y.val = s := by
      rw [post,hy]
      exact (length_pre e i x.val) ▸ List.drop_left
    refine ⟨y,(accepts_cross e C i x y).mp ?_,he⟩
    rw [he]
    exact ⟨y,hy⟩
  rintro ⟨y,h,rfl⟩
  exact (accepts_cross e C i x y).mpr h

theorem after_eq_iff (x y : C) :
    after e C (pre e i x.val) = after e C (pre e i y.val) ↔
      codeState C (beforeCut e i) x = codeState C (beforeCut e i) y := by
  constructor
  · intro h
    rw [← accepts_cross,h,accepts_cross]
  intro h
  exact Language.ext fun s => by rw [after_iff,after_iff,h]

end Applications.Matroid.FieldPlucker.CodeLanguage
