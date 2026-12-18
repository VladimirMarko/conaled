import Engines
set_option autoImplicit false
set_option warningAsError true
namespace InstalledPull
attribute [local instance] rich
def result := play
def probe := (Engine.checkpoint, Engine.instructions)
set_option pp.explicit true in
#print result
end InstalledPull
