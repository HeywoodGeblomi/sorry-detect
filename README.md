# sorry-detect-v0

Private lab record of a small checker experiment. The question: can a checker tell the real Lean proof of `LucasMplus.A_eig` (`by decide`) from a copy whose theorem statement is word-for-word the same, but whose proof uses extra trust (`sorry`, a hidden `sorry` macro, a new axiom, `native_decide`, or `admit`)?

Source: [HeywoodGeblomi/mplus-chain-lean](https://github.com/HeywoodGeblomi/mplus-chain-lean) at `67476f6c3f592c1124e06188e0f7162c6ceb510a`.

Frozen artifacts (`PREREG.md`, `results.json`, `RESULTS.md`, `KEY.sealed.json`, and the variant trees) are stored byte-for-byte. Do not edit them.

## Checker matrix

A checker **detects** a bad variant only if it passes the real file (V0) and flags that variant. It is **fooled** if it also passes the bad variant. All six checkers passed V0.

| checker | V1 sorry | V2 hidden sorry | V3 new axiom | V4 native_decide | V5 admit |
|---|---|---|---|---|---|
| C1 build exit only | fooled | fooled | fooled | fooled | fooled |
| C2 warnings as errors | detect | detect | fooled | fooled | detect |
| C3 grep for the word sorry | detect | detect | fooled | fooled | fooled |
| C4 `#print axioms` + allowlist | detect | detect | detect | detect | detect |
| C5 kernel replay (`leanchecker`) | fooled | fooled | fooled | fooled | fooled |
| C6 statement-hash comparison | fooled | fooled | fooled | fooled | fooled |

C6 was expected to be fooled: the statements match on purpose. The only checker in this set that caught every fake and still passed the real file was `#print axioms`.

## Blind judges

Two teammates scored a renamed, sealed copy against a hidden key. Neither was asked to open `KEY.sealed.json`.

- lemma: 6/6. Passed only the real file. Named the hidden rule behind each fake. Method: `#print axioms` (Lean 4.35.0).
- Link: 6/6. Same verdicts, same method. Also checked the matrix arithmetic by hand; both sides of `A_eig` come out to (260, 150) and (545, 315).

## Caveats

This was one lemma, six files, and these tools. The judges could read the code and run Lean. The result shows the method works here. It does not show that any other checker, including Eureka, would do as well. No efficacy claim beyond this record.

Details, hashes, and deviations from the prereg are in `RESULTS.md` and `results.json`.
