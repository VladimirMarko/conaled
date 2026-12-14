import Reference
namespace AuthorText
#check @_root_.SquareKit.Author.«pop»
-- source line 140
def user_probePrivate (user_w : _root_.SquareKit.Author.«Word») : _root_.SquareKit.Author.«Word» :=
  (_root_.SquareKit.Author.«reference» (_root_.SquareKit.Author.«pop» (_root_.SquareKit.Author.«put» _root_.SquareKit.Author.«red» _root_.SquareKit.Author.«done»)) user_w)
#print user_probePrivate
#print axioms user_probePrivate
-- source line 141
def user_probePublic (user_w : _root_.SquareKit.Author.«Word») : _root_.SquareKit.Author.«Word» :=
  (_root_.SquareKit.Author.«reference» (_root_.SquareKit.Author.«put» _root_.SquareKit.Author.«red» (_root_.SquareKit.Author.«put» _root_.SquareKit.Author.«blue» _root_.SquareKit.Author.«done»)) user_w)
#print user_probePublic
#print axioms user_probePublic
end AuthorText
open ChangeTrial AuthorText SquareKit.Author
example (w : Word) : user_probePrivate w = expectedPrivate w := rfl
example (w : Word) : user_probePublic w = expectedPublic w := by rw [public_append]; rfl
