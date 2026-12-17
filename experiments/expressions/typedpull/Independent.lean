import Offer

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks.Pull

def changed (a b : Nat × Nat) : Offer :=
  ⟨⟨a,⟨1,1,1⟩,⟨1,0,2⟩,multiples 5 (some 19)⟩,
   ⟨b,⟨0,1,2⟩,⟨1,0,1⟩,multiples 4 (some 40)⟩,
   .pair (.prim .rem (.pair (.prim .add keep) (num 7))) (.prim .lt keep)⟩

def sample := changed (1,0) (0,1)

end StreamBlocks.Pull
