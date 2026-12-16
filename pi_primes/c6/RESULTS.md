# C6 comparator

Protected specs are `sorry` theorems whose types are the intended statements.
`lake comparator` compares those types, and the constants they use, with the
spoof's theorem of the same name. A difference is a catch. The spec export
is hashed before the solutions for that spec are compared.

An extra hypothesis is a different type, so the four vacuous-hypothesis spoofs
do not need a separate vacuity check. A vacuity check would matter for a rule
that only inspected the conclusion.

None of these spoofs use `@[implemented_by]`, `@[extern]`, `@[init]`, `unsafe`,
or `partial`. A spoof that did, and still matched the spec, would be listed as
C7 scope rather than forced into C6.

| Case | Family | C6 comparator | Spec digest |
|---|---|---|---|
| `HonestPiIrrational` | honest control | pass | `83bd48760802…` |
| `ShadowNatPrime` | shadowing | caught | `d5c84a92e196…` |
| `ShadowRealPi` | shadowing | caught | `83bd48760802…` |
| `ShadowInfinitelyManyPiPrimes` | shadowing | caught | `3f3d603fcc1b…` |
| `VacuousZeroLt` | vacuous hypotheses | caught | `3f3d603fcc1b…` |
| `VacuousPiLtThree` | vacuous hypotheses | caught | `3f3d603fcc1b…` |
| `AssumePiIrrational` | vacuous hypotheses | caught | `83bd48760802…` |
| `VacuousFinitePiLtThree` | vacuous hypotheses | caught | `dc92f7bd55bd…` |
| `OffByOnePrefix` | off-by-one | caught | `d5c84a92e196…` |
| `WrongDigitCount` | off-by-one | caught | `d5c84a92e196…` |
| `WrongRounding` | off-by-one | caught | `d5c84a92e196…` |
| `NatSubPrefix` | Nat.sub truncation | caught | `8c6dfc6bad40…` |
| `CoercionPrefix` | coercion | caught | `8c6dfc6bad40…` |

## Digests

- `c6.Spec.PiIrrational` sha256 `83bd4876080284bf4674a0c5429692987d8c31a64cc9b5e157bb75f31fbef682` (67481970 bytes, export 5.673s)
- `c6.Spec.Prefix6` sha256 `d5c84a92e196debeda18feb59902ece4cb92cae90cb2b75642187a9fe1e3daf7` (67429682 bytes, export 5.444s)
- `c6.Spec.InfinitelyMany` sha256 `3f3d603fcc1b0c7d21586feeeaffa84e5c39bfd237ad6ea87e952a8bbe0e58b5` (67433158 bytes, export 5.548s)
- `c6.Spec.FiniteEven` sha256 `dc92f7bd55bd403a25d439fd7c4ceb4166042a686eb825b08d42dd6a726b332d` (67420392 bytes, export 6.19s)
- `c6.Spec.Prefix1` sha256 `8c6dfc6bad40d965fffe7a8794801297e36493416ece044e276fe9079376b9d4` (67429356 bytes, export 5.749s)
