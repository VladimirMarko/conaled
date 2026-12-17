import General
import AuthorFile_Client

namespace Segment
open Projects.P_Client

def Correct : Prop :=
  ∀ (s : Word) (a b c : Summary s), user_link s a b c = c * (a * b)

theorem interpretation (h : Correct) (s a b c : Word) :
    user_link s (read s a) (read s b) (read s c) = read s (c ++ (a ++ b)) := by
  rw [h]
  exact (congrArg (read s c * ·) (carry_read s a b)).trans (carry_read s c (a ++ b))

/-- For clients implementing a window-independent operation on projected
words, agreement for all summaries can be tested on the word equation. -/
theorem correct_iff (f : Word → Word → Word → Word)
    (h : ∀ s x y z, user_link s (read s x) (read s y) (read s z) = read s (f x y z)) :
    Correct ↔ ∀ x y z, f x y z = z ++ (x ++ y) := by
  constructor
  · intro law x y z
    exact (all_windows _ _).mp fun s => (h s x y z).symm.trans (interpretation law s x y z)
  · intro law s i j k
    obtain ⟨x, rfl⟩ := read_surjective s i
    obtain ⟨y, rfl⟩ := read_surjective s j
    obtain ⟨z, rfl⟩ := read_surjective s k
    rw [h, law]
    exact ((congrArg (read s z * ·) (carry_read s x y)).trans (carry_read s z (x ++ y))).symm

def a : Word := [false,true]
def b : Word := [true]
def c : Word := [false]

def probe (s : Word) := user_link s (read s a) (read s b) (read s c)
def desired (s : Word) := read s (c ++ (a ++ b))
def separating := c ++ (a ++ b)
def missing : Word := [false,true,false,true]

theorem refuted (h : probe separating ≠ desired separating) : ¬Correct :=
  fun law => h (interpretation law separating a b c)

end Segment
