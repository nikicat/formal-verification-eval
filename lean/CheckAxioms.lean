import Playground

/-! Run by `make verify`. A theorem that compiles may still rest on `sorry`
(`sorryAx`) or on an added `axiom`. These must list only Lean's three
standard axioms: propext, Classical.choice, Quot.sound. -/

#print axioms playground.isqrt.spec
#print axioms playground.lower_bound.spec
#print axioms playground.insert_sorted.spec
#print axioms playground.isqrt_spec_unique
#print axioms playground.IsLowerBound.unique
#print axioms playground.insert_sorted_post_unique
#print axioms playground.IntervalSet.contains.spec
#print axioms playground.IntervalSet.insert_range.spec
#print axioms playground.LawfulOrd.u32
#print axioms playground.barrett.Barrett.new.spec
#print axioms playground.barrett.Barrett.reduce.spec
#print axioms playground.montgomery.Montgomery.new.spec
#print axioms playground.montgomery.Montgomery.reduce.spec
#print axioms playground.bst.Bst.contains.spec
#print axioms playground.bst.Bst.insert.spec
