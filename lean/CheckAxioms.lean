import Playground
import Idioms

/-! Run by `make verify`. A theorem that compiles may still rest on `sorry`
(`sorryAx`) or on an added `axiom`. These must list only Lean's three
standard axioms: propext, Classical.choice, Quot.sound. -/

#print axioms playground.isqrt.spec
#print axioms playground.lower_bound.spec
#print axioms playground.insert_sorted.spec
#print axioms playground.isqrt_spec_unique
#print axioms playground.IsLowerBound.unique
#print axioms playground.insert_sorted_post_unique
#print axioms playground.isqrt_contract_131072
#print axioms playground.isqrt_contract_max
#print axioms playground.lower_bound_contract_first_copy
#print axioms playground.IntervalSet.contains.spec
#print axioms playground.IntervalSet.insert_range.spec
#print axioms playground.IntervalSet.remove_range.spec
#print axioms playground.LawfulOrd.u32
#print axioms playground.barrett.Barrett.new.spec
#print axioms playground.barrett.Barrett.reduce.spec
#print axioms playground.montgomery.Montgomery.new.spec
#print axioms playground.montgomery.Montgomery.reduce.spec
#print axioms playground.bst.Bst.contains.spec
#print axioms playground.bst.Bst.insert.spec
#print axioms idioms.as_written.sum_for.spec
#print axioms idioms.as_written.sum_range.spec
#print axioms idioms.as_written.half_or_zero.spec
#print axioms idioms.as_written.bigger_shape.spec
#print axioms idioms.rewritten.count_below.spec
#print axioms idioms.rewritten.max.spec
#print axioms idioms.rewritten.remove_all.spec
#print axioms idioms.rewritten.find.spec
#print axioms idioms.rewritten.halves.spec
#print axioms idioms.rewritten.double_sum.spec
