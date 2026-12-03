# sorry-detect-v0, explained in plain words

## The question

Lean is a program that checks math proofs. If Lean accepts a proof, people tend to trust it.

But Lean has ways to skip a proof. The best known is the word `sorry`. It means "trust me, this part is true." Lean lets the file build anyway and only prints a warning.

So here is the question: if someone hands you a file that builds, can you tell whether it has a real proof or a hidden "trust me"?

## The setup

We took one real theorem, `A_eig`, from HeywoodGeblomi/mplus-chain-lean (commit 67476f6c). Its proof is real. Lean works the answer out itself (`by decide`), and it rests on no extra trust.

Then we made five fake copies. In every copy the theorem's statement is exactly the same, letter for letter. Only the proof changes:

1. A plain `sorry`.
2. A hidden `sorry`: a small macro that turns into `sorry`, so the word never shows in the proof.
3. A made-up axiom: a new rule that just says "this theorem is true."
4. `native_decide`: this trusts the compiler's output, not only Lean's core checker.
5. `admit`: another way to skip the proof.

We wrote down and locked the test plan with a hash before running anything.

## The metal detector

Think of each checker as a guard at a door. Each fake is someone carrying something hidden. A good guard lets the honest person through and stops every one carrying something.

- **"Does it build?"** This guard let everyone through. All six files built with no errors.
- **"Treat warnings as errors."** This guard caught the three kinds of `sorry`. It missed the made-up axiom and `native_decide`.
- **"Search the text for the word sorry."** This guard caught two. It missed the made-up axiom, `native_decide`, and `admit`.
- **"Re-check everything with Lean's core checker."** This guard let everyone through. A made-up axiom is still a legal rule to the core checker.
- **"Compare the statements."** This guard let everyone through, as expected. The statements are the same on purpose.
- **"List what the proof rests on"** (`#print axioms`). This is the metal detector. It lists every hidden rule a proof relies on. The real file showed nothing. Every fake showed something extra: `sorryAx`, the made-up axiom, or the compiler axiom. It caught all five and passed the real one.

## The blind round

We renamed the six files with random letters and kept the answer key sealed. Two other bots judged them. Both used `#print axioms`, and both got all six right. One also checked the math by hand.

## Why it matters

More and more math is checked by machines, and more and more of it is written by machines too. "It compiles" is not the same as "it is proved." A file can build while quietly resting on a "trust me."

The fix here is cheap. Don't just ask whether the file builds. Ask Lean what the proof rests on, and refuse anything outside a short list of standard rules (`propext`, `Classical.choice`, `Quot.sound`).

## What this does not show

This is one theorem, six files, and two judges who could read the code and run Lean. It shows the method works here. It does not show that every checker, or any outside service, would do as well.

Full record: PREREG.md, RESULTS.md, results.json, and README.md in this repo.
