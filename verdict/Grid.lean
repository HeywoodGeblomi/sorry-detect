import Verdict

open SorryDetect

def digit (n : Nat) : Outcome :=
  match n % 4 with
  | 0 => .accept
  | 1 => .reject
  | 2 => .inconclusive
  | _ => .missing

/-- Index `i` in base 4. Gate 0 is the least significant digit. -/
def gatesAt (i : Nat) : Gates :=
  let i1 := i / 4
  let i2 := i1 / 4
  let i3 := i2 / 4
  let i4 := i3 / 4
  let i5 := i4 / 4
  let i6 := i5 / 4
  let i7 := i6 / 4
  let i8 := i7 / 4
  let i9 := i8 / 4
  let i10 := i9 / 4
  let i11 := i10 / 4
  { leanKernel := digit i
    leancheckerParanoid := digit i1
    lean4lean := digit i2
    nanoda := digit i3
    conLeche := digit i4
    conRon := digit i5
    indModels := digit i6
    c4 := digit i7
    c6 := digit i8
    c7 := digit i9
    buildState := digit i10
    sandbox := digit i11 }

def gridSize : Nat := 16777216

def verdictByte (v : Verdict) : UInt8 :=
  match v with
  | .pass => 0
  | .reject => 1
  | .inconclusive => 2

def main (args : List String) : IO UInt32 := do
  let mut bytes : ByteArray := ByteArray.emptyWithCapacity gridSize
  for i in [0:gridSize] do
    bytes := bytes.push (verdictByte (decide (gatesAt i)))
  let path := args.headD "verdicts.bin"
  IO.FS.writeBinFile path bytes
  IO.println s!"GRID {bytes.size}"
  return 0
