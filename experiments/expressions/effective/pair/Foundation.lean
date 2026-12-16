abbrev Bits := List Bool
@[noinline] def clean (w : Bits) : Bits := w ++ []
@[noinline] def backwards (w : Bits) : Bits := w.reverse
@[implemented_by backwards] def proxy (w : Bits) : Bits := w
@[noinline] def cancel (w : Bits) : Bits := proxy (proxy w)
@[noinline] def supply (w : Bits) : Bits := w
@[extern c inline "(puts(\"EXTRA\"), #1)"] def announce (w : Bits) : Bits := w
