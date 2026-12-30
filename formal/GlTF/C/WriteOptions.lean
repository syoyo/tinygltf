import GlTF.C.Semantics
import GlTF.Write

namespace GlTF.C.WriteOptions

/-- The LP64 layout for writer options with no callbacks, no image
    embedding, and the library's default memory configuration. -/
def bytes (opt : Write.Options) : Block :=
  let flag := fun (b : Bool) => encodeLE 4 b.toNat
  flag opt.pretty ++ flag opt.binary ++ flag opt.glb64 ++ encodeLE 4 0 ++
    flag opt.embed ++ flag opt.defaults ++ encodeLE 80 0 ++
    encodeLE 8 (2^30) ++ encodeLE 8 0 ++ encodeLE 4 (256*1024) ++ encodeLE 36 0

end GlTF.C.WriteOptions
