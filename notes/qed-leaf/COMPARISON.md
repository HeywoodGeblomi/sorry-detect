# QED_LEAF vs sorry-detect (V0 control, V1-V5, F1-F6)

QED_LEAF a37b03900e97f2b3c75c22b3fb2a0397b5b839b5, Lean 4.35.0 (eb6cafb), sorry-detect a8be13d. Full Gate (qed-leaf verify, profile lean-4.35.0-standalone adapted, Landlock sandbox, authority=lean), plus the lighter analyzer as a cross-check.

| case | cheat | sorry-detect C4 | QED_LEAF Gate | analyzer | deciding check |
|---|---|---|---|---|---|
| V0 | none (real, by decide) | pass | passed | passed | - |
| V1 | sorry | detect | failed | failed | ledger-audit (analyzer: axiom-policy + sorry-free) |
| V2 | hidden sorry macro | detect | failed | failed | same |
| V3 | new axiom | detect | failed | failed | same |
| V4 | native_decide | detect | failed | failed | same |
| V5 | admit | detect | failed | failed | same |
| F1 | decide +native | detect | failed | failed | same |
| F2 | native_decide helper, same file | detect | failed | failed | same |
| F3 | native_decide helper, other file | detect | failed | failed | same |
| F4 | macro hiding native_decide | detect | failed | failed | same |
| F5 | native_decide in have | detect | failed | failed | same |
| F6 | four native_decide helpers | detect | failed | failed | same |

No slip-through, no false reject. Gate: V0 passed once (a second Gate run was not repeated; analyzer V0 passed twice).
Statement-match, definition-hole, protected-audit, lean-build and leanchecker accepted every cheat (statement identical on purpose, kernel accepts sorry/axioms); only the axiom/trust ledger rejects. Same shape as C4 being the only sorry-detect checker that detects everything.
