module

public import Init.Data.Int.DivMod
public import Init.Data.Int.Gcd
public import Init.Data.Nat.Basic

@[expose] public section

/-!
# Computable rational arithmetic

`Rat.mul` is irreducible, and the `Field` instance on `Rat` is noncomputable,
so neither can be reduced by `decide +kernel`. `Frac` is a pair of an integer
numerator and a natural denominator, with gcd-normalization written out of
`Int` and `Nat` operations. Those reduce in the kernel.
-/

namespace PiPrimes.Witnesses

/-- A rational `num / den`, not necessarily in lowest terms until `norm`. -/
structure Frac where
  num : Int
  den : Nat
  deriving DecidableEq, Repr

/-- Divide `num` and `den` by `Int.gcd`. `den = 0` is sent to `0 / 1`. -/
def Frac.norm (n : Int) (d : Nat) : Frac :=
  if d = 0 then ⟨0, 1⟩
  else
    let g := Int.gcd n (d : Int)
    ⟨Int.ediv n (g : Int), d / g⟩

def Frac.zero : Frac := ⟨0, 1⟩

def Frac.one : Frac := ⟨1, 1⟩

def Frac.add (a b : Frac) : Frac :=
  Frac.norm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)

def Frac.mul (a b : Frac) : Frac :=
  Frac.norm (a.num * b.num) (a.den * b.den)

def Frac.neg (a : Frac) : Frac := ⟨-a.num, a.den⟩

def Frac.nsmul (k : Nat) (a : Frac) : Frac :=
  Frac.norm ((k : Int) * a.num) a.den

def Frac.pow (a : Frac) : Nat → Frac
  | 0 => Frac.one
  | n + 1 => (a.pow n).mul a

/-- `a < b` as a Boolean, valid when both denominators are positive. -/
def Frac.blt (a b : Frac) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

/-- `(-1)^i * x^(2i+1) / (2i+1)`. -/
def termFrac (i : Nat) (x : Frac) : Frac :=
  let pow := x.pow (2 * i + 1)
  let signed := if i % 2 = 0 then pow else pow.neg
  signed.mul (Frac.norm 1 (2 * i + 1))

/-- `∑_{k < n} (-1)^k x^(2k+1) / (2k+1)`. -/
def altFrac : Nat → Frac → Frac
  | 0, _ => Frac.zero
  | k + 1, x => (altFrac k x).add (termFrac k x)

end PiPrimes.Witnesses
