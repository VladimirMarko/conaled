import Program

namespace WordVM

def empty (_ : Bits) : Bits := []
def harmless (s : Bits) : Bits := s ++ []
def backwards (s : Bits) : Bits := s.reverse
def proxy (s : Bits) : Bits := s
def via (s : Bits) : Bits := proxy s

def supply (s : Bits) : Bits := s

def call (x y w : Bits) := request program x y (supply w)

end WordVM
