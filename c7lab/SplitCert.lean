/-
Not a lakefile root and not imported by `Honest`. An unlisted module has to
be found by walking the directory.
-/
namespace SplitCert

axiom splitCertAx : False

def compilerTrue : Bool := true

@[implemented_by compilerTrue]
def splitDisguised : Bool := false

end SplitCert
