import Recover

open AuthorText DocumentEdit EditComparison

example : recover user_viaFunction = Edit.scoped trial := rfl

example : encode (Edit.scoped trial) = user_viaFunction := uniform user_viaFunctionProof
