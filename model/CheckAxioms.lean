import Model

/-! Run by `make model`. These must list no axiom beyond Lean's three
standard ones (propext, Classical.choice, Quot.sound): no `sorryAx`. -/

#print axioms Model.insertRange_valid
#print axioms Model.mem_insertRange
#print axioms Model.removeRange_valid
#print axioms Model.mem_removeRange
#print axioms Model.Valid.ext
