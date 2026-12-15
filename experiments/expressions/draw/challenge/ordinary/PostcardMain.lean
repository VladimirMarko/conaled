import Postcard

def main (args : List String) : IO UInt32 := do
  match args with
  | "postcard" :: input => AuthorProject.run SingleDraw.Postcard.entry_postcard input
  | _ =>
    IO.eprintln "expected postcard followed by two input words and a tape"
    return 1
