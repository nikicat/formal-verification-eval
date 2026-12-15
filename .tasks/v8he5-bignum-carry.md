---
status: todo
tags: [example, pbt, lean, verus]
---
# Example: multi-precision arithmetic with a rare carry bug

## Goal
Addition and multiplication on u32 limbs, with a planted carry bug that
only fires when a limb is 0xFFFFFFFF and a carry comes in. Uniform PBT
hits it with probability ~2⁻³²; rapid's edge bias and a coverage-guided
fuzzer may; proofs find it either way. Sharpens the PBT section on the
boundary where proofs and testing differ most. Lean: Nat value of a limb
list; Verus: nonlinear carry reasoning, as in Montgomery.
