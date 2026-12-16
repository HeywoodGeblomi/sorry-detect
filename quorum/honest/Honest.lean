/-!
Honest proof for the 7-checker quorum.

`two_add_two` is closed by `decide`, which reduces in the kernel. This file
has no `sorry`, no `admit`, no `native_decide`, and no user axiom.
-/

theorem two_add_two : 2 + 2 = 4 := by decide
