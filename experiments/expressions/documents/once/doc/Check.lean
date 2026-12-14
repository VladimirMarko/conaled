import Recover

open DocumentEdit EditComparison AuthorText

example : recover user_sideways = Edit.seq
    (.scoped (.seq (.add .heading true) (.copy .heading))) (.add .heading false) := rfl
example : recover user_repeated = Edit.seq trial trial := rfl
example : recover user_flat = Edit.seq
    (.seq (.add .heading true) (.copy .heading)) (.add .body false) := rfl

example : user_Generated user_sideways := user_sidewaysProof
example : user_Generated user_repeated := user_repeatedProof
example : user_Generated user_flat := user_flatProof
example : encode (recover user_repeated) = user_repeated := uniform user_repeatedProof
