/-!
# A model of `IntervalSet`, written to be read

The executable model of `src/interval_set.rs`, in the style of AWS Cedar:
plain recursive functions over a list, written for clarity rather than
speed, with the properties proved about the model and not about the Rust
code. `tests/differential.rs` ties the model to the Rust code by running
both on random operations and comparing the ranges after every one.

Values are `Nat`: the Rust code only compares values, never computes with
them, so any `u32` behaves the same in both.
-/

namespace Model

/-- The ranges `[lo, hi)`, in order. -/
abbrev Ranges := List (Nat × Nat)

/-- The three invariants of the Rust type: every range is non-empty, and each
ends before the next one starts (sorted, and neither overlapping nor
touching). -/
def Valid : Ranges → Prop
  | [] => True
  | [(lo, hi)] => lo < hi
  | (lo, hi) :: (lo', hi') :: t => lo < hi ∧ hi < lo' ∧ Valid ((lo', hi') :: t)

/-- Whether `x` is in one of the ranges. Also the model of `contains`. -/
def mem (s : Ranges) (x : Nat) : Bool :=
  s.any fun (lo, hi) => lo ≤ x && x < hi

/-- Adds `[a, b)` for `a < b`: keep the ranges that end before `a`, merge
those that overlap or touch, stop at the first that starts after `b`. -/
def insert (a b : Nat) : Ranges → Ranges
  | [] => [(a, b)]
  | (lo, hi) :: t =>
    if hi < a then (lo, hi) :: insert a b t
    else if b < lo then (a, b) :: (lo, hi) :: t
    else insert (min a lo) (max b hi) t

def insertRange (a b : Nat) (s : Ranges) : Ranges :=
  if a < b then insert a b s else s

/-- Removes `[a, b)` for `a < b`: each range becomes what is left of it
below `a` and from `b` on. -/
def remove (a b : Nat) : Ranges → Ranges
  | [] => []
  | (lo, hi) :: t =>
    (if lo < min hi a then [(lo, min hi a)] else []) ++
    (if max lo b < hi then [(max lo b, hi)] else []) ++
    remove a b t

def removeRange (a b : Nat) (s : Ranges) : Ranges :=
  if a < b then remove a b s else s

/-! ## Proofs -/

/-- Every range of `s` starts after `n`. -/
def Above (n : Nat) (s : Ranges) : Prop := ∀ r ∈ s, n < r.1

theorem Valid.tail {r : Nat × Nat} {t : Ranges} (h : Valid (r :: t)) : Valid t := by
  match t, h with
  | [], _ => trivial
  | _ :: _, h => exact h.2.2

theorem Valid.head {lo hi : Nat} {t : Ranges} (h : Valid ((lo, hi) :: t)) : lo < hi := by
  match t, h with
  | [], h => exact h
  | _ :: _, h => exact h.1

/-- In a valid list, every later range starts after a range's end. -/
theorem Valid.above {lo hi : Nat} {t : Ranges} (h : Valid ((lo, hi) :: t)) : Above hi t := by
  induction t generalizing lo hi with
  | nil => intro r hr; simp at hr
  | cons r t ih =>
    obtain ⟨lo', hi'⟩ := r
    have h1 : hi < lo' := h.2.1
    have h2 : lo' < hi' := h.2.2.head
    have ht := ih h.2.2
    intro r hr
    simp at hr
    rcases hr with hr | hr
    · subst hr; exact h1
    · have := ht r hr; omega

/-- `Valid` from its parts: a non-empty range followed by a valid list that
starts after it. -/
theorem Valid.cons {lo hi : Nat} {t : Ranges} (h : lo < hi) (ht : Valid t) (ha : Above hi t) :
    Valid ((lo, hi) :: t) := by
  match t, ht, ha with
  | [], _, _ => exact h
  | (lo', hi') :: _, ht, ha => exact ⟨h, ha (lo', hi') List.mem_cons_self, ht⟩

theorem mem_cons {lo hi x : Nat} {t : Ranges} :
    mem ((lo, hi) :: t) x = true ↔ (lo ≤ x ∧ x < hi) ∨ mem t x = true := by
  simp [mem]

theorem mem_append {s t : Ranges} {x : Nat} :
    mem (s ++ t) x = true ↔ mem s x = true ∨ mem t x = true := by
  simp [mem, List.any_append]

theorem Above.mono {m n : Nat} {s : Ranges} (h : Above n s) (hmn : m ≤ n) : Above m s :=
  fun r hr => Nat.lt_of_le_of_lt hmn (h r hr)

theorem Above.tail {n : Nat} {r : Nat × Nat} {t : Ranges} (h : Above n (r :: t)) : Above n t :=
  fun r' hr => h r' (List.mem_cons_of_mem _ hr)

theorem Above.head {n lo hi : Nat} {t : Ranges} (h : Above n ((lo, hi) :: t)) : n < lo :=
  h (lo, hi) List.mem_cons_self

theorem Above.not_mem {n x : Nat} {s : Ranges} (h : Above n s) (hx : x ≤ n) : mem s x = false := by
  induction s with
  | nil => rfl
  | cons r t ih =>
    obtain ⟨lo, hi⟩ := r
    have := h.head
    have ht := ih h.tail
    simp only [mem, List.any_cons] at ht ⊢
    rw [ht]; simp; omega

/-! ### `insert` -/

theorem insert_above {n a b : Nat} {s : Ranges} (hv : Valid s) (hab : a < b) (hn : n < a)
    (hs : Above n s) : Above n (insert a b s) := by
  induction s generalizing a b with
  | nil => intro r hr; simp [insert] at hr; subst hr; exact hn
  | cons r t ih =>
    obtain ⟨lo, hi⟩ := r
    have hlo := hs.head
    have ht := hs.tail
    unfold insert
    split
    · intro r hr; simp at hr
      rcases hr with hr | hr
      · subst hr; exact hlo
      · exact ih hv.tail hab hn ht r hr
    · split
      · intro r hr; simp at hr
        rcases hr with hr | hr | hr
        · subst hr; exact hn
        · subst hr; exact hlo
        · exact ht r hr
      · have := hv.head
        exact ih hv.tail (by omega) (by omega) ht

theorem insert_valid {a b : Nat} {s : Ranges} (hv : Valid s) (hab : a < b) :
    Valid (insert a b s) := by
  induction s generalizing a b with
  | nil => exact hab
  | cons r t ih =>
    obtain ⟨lo, hi⟩ := r
    have hlohi := hv.head
    have habove := hv.above
    unfold insert
    split
    · exact Valid.cons hlohi (ih hv.tail hab) (insert_above hv.tail hab (by omega) habove)
    · split
      · exact Valid.cons hab hv (fun r hr => by
          simp at hr
          rcases hr with hr | hr
          · subst hr; simp; omega
          · have := habove r hr; omega)
      · exact ih hv.tail (by omega)

theorem mem_insert {a b x : Nat} {s : Ranges} (hv : Valid s) (hab : a < b) :
    mem (insert a b s) x = true ↔ mem s x = true ∨ (a ≤ x ∧ x < b) := by
  induction s generalizing a b with
  | nil => simp [insert, mem]
  | cons r t ih =>
    obtain ⟨lo, hi⟩ := r
    have hlohi := hv.head
    have habove := hv.above
    unfold insert
    split
    · rw [mem_cons, ih hv.tail hab, mem_cons]
      by_cases hm : mem t x = true <;> simp [hm] <;> omega
    · split
      · simp only [mem_cons]
        by_cases hm : mem t x = true <;> simp [hm] <;> omega
      · rw [ih hv.tail (by omega), mem_cons]
        -- A value of `t` is above `hi`, so the merged range only adds `[a, b)`.
        by_cases hx : x ≤ hi
        · rw [habove.not_mem hx]; simp; omega
        · by_cases hm : mem t x = true <;> simp [hm] <;> omega

theorem insertRange_valid {a b : Nat} {s : Ranges} (hv : Valid s) :
    Valid (insertRange a b s) := by
  unfold insertRange; split
  · exact insert_valid hv (by assumption)
  · exact hv

/-- The spec of the Rust `insert_range`: it adds every value of `[a, b)`. -/
theorem mem_insertRange {a b x : Nat} {s : Ranges} (hv : Valid s) :
    mem (insertRange a b s) x = true ↔ mem s x = true ∨ (a ≤ x ∧ x < b) := by
  unfold insertRange; split
  · exact mem_insert hv (by assumption)
  · constructor
    · exact .inl
    · intro h; rcases h with h | h
      · exact h
      · omega

/-! ### `remove` -/

/-- What `remove` makes of one range: nothing, or pieces of it, in order. -/
def pieces (a b lo hi : Nat) : Ranges :=
  (if lo < min hi a then [(lo, min hi a)] else []) ++
  (if max lo b < hi then [(max lo b, hi)] else [])

theorem remove_cons (a b lo hi : Nat) (t : Ranges) :
    remove a b ((lo, hi) :: t) = pieces a b lo hi ++ remove a b t := by
  simp [remove, pieces]

theorem mem_pieces {a b lo hi x : Nat} (hab : a < b) :
    mem (pieces a b lo hi) x = true ↔ (lo ≤ x ∧ x < hi) ∧ ¬(a ≤ x ∧ x < b) := by
  unfold pieces
  by_cases h1 : lo < min hi a <;> by_cases h2 : max lo b < hi <;>
    simp only [h1, h2, ite_true, ite_false] <;> simp [mem] <;> omega

theorem pieces_above {n a b lo hi : Nat} (h : n < lo) : Above n (pieces a b lo hi) := by
  intro r hr
  unfold pieces at hr
  rw [List.mem_append] at hr
  rcases hr with hr | hr <;> split at hr <;> simp at hr <;> (subst hr; simp; omega)

theorem remove_above {n a b : Nat} {s : Ranges} (hs : Above n s) : Above n (remove a b s) := by
  induction s with
  | nil => intro r hr; simp [remove] at hr
  | cons r t ih =>
    obtain ⟨lo, hi⟩ := r
    rw [remove_cons]
    intro r hr
    rw [List.mem_append] at hr
    rcases hr with hr | hr
    · exact pieces_above hs.head r hr
    · exact ih hs.tail r hr

/-- The pieces of a range, followed by a valid list that starts after the
range, are valid. -/
theorem Valid.append_pieces {a b lo hi : Nat} {t : Ranges} (hab : a < b) (hlohi : lo < hi)
    (ht : Valid t) (hta : Above hi t) : Valid (pieces a b lo hi ++ t) := by
  unfold pieces
  by_cases h1 : lo < min hi a <;> by_cases h2 : max lo b < hi <;>
    simp only [h1, h2, ite_true, ite_false, List.nil_append, List.cons_append]
  · exact Valid.cons h1 (Valid.cons h2 ht hta) (fun r hr => by
      simp at hr
      rcases hr with hr | hr
      · subst hr; simp; omega
      · have := hta r hr; omega)
  · exact Valid.cons h1 ht (hta.mono (by omega))
  · exact Valid.cons h2 ht hta
  · exact ht

theorem remove_valid {a b : Nat} {s : Ranges} (hv : Valid s) (hab : a < b) :
    Valid (remove a b s) := by
  induction s with
  | nil => trivial
  | cons r t ih =>
    obtain ⟨lo, hi⟩ := r
    rw [remove_cons]
    exact Valid.append_pieces hab hv.head (ih hv.tail) (remove_above hv.above)

theorem mem_remove {a b x : Nat} {s : Ranges} (hab : a < b) :
    mem (remove a b s) x = true ↔ mem s x = true ∧ ¬(a ≤ x ∧ x < b) := by
  induction s with
  | nil => simp [remove, mem]
  | cons r t ih =>
    obtain ⟨lo, hi⟩ := r
    rw [remove_cons, mem_append, ih, mem_cons, mem_pieces hab]
    by_cases hm : mem t x = true <;> simp [hm] <;> omega

theorem removeRange_valid {a b : Nat} {s : Ranges} (hv : Valid s) :
    Valid (removeRange a b s) := by
  unfold removeRange; split
  · exact remove_valid hv (by assumption)
  · exact hv

/-- The spec of the Rust `remove_range`: it removes every value of `[a, b)`. -/
theorem mem_removeRange {a b x : Nat} {s : Ranges} :
    mem (removeRange a b s) x = true ↔ mem s x = true ∧ ¬(a ≤ x ∧ x < b) := by
  unfold removeRange; split
  · exact mem_remove (by assumption)
  · constructor
    · intro h; exact ⟨h, by omega⟩
    · exact And.left

/-! ### One representation per set

Two valid lists with the same values are equal. This is what lets the
differential test compare the ranges themselves, which is stronger than
comparing `contains`: if the Rust ranges differ from the model's, either
the Rust set has the wrong values or its ranges break an invariant. -/

theorem Valid.ext {s t : Ranges} (hs : Valid s) (ht : Valid t)
    (h : ∀ x, mem s x = true ↔ mem t x = true) : s = t := by
  induction s generalizing t with
  | nil =>
    match t, ht with
    | [], _ => rfl
    | (lo, hi) :: _, ht =>
      have := ht.head
      have := (h lo).mpr (mem_cons.mpr (.inl ⟨Nat.le_refl _, by omega⟩))
      simp [mem] at this
  | cons r s ih =>
    obtain ⟨lo, hi⟩ := r
    match t, ht with
    | [], _ =>
      have := hs.head
      have := (h lo).mp (mem_cons.mpr (.inl ⟨Nat.le_refl _, by omega⟩))
      simp [mem] at this
    | (lo', hi') :: t, ht =>
      have h1 := hs.head; have h2 := ht.head
      have a1 := hs.above; have a2 := ht.above
      -- Up to the end of either first range, only the first ranges count.
      have key : ∀ x, x ≤ hi → x ≤ hi' → ((lo ≤ x ∧ x < hi) ↔ (lo' ≤ x ∧ x < hi')) := by
        intro x hx hx'
        have e := h x
        rw [mem_cons, mem_cons, a1.not_mem hx, a2.not_mem hx'] at e
        simpa using e
      have hlo : lo = lo' := by
        have := key (min lo lo') (by omega) (by omega)
        omega
      have hhi : hi = hi' := by
        have := key (min hi hi') (by omega) (by omega)
        omega
      subst hlo; subst hhi
      rw [ih hs.tail ht.tail (fun x => by
        have e := h x
        rw [mem_cons, mem_cons] at e
        by_cases hx : x ≤ hi
        · rw [a1.not_mem hx, a2.not_mem hx]
        · simpa [show ¬ x < hi by omega] using e)]

theorem valid_nil : Valid [] := trivial

end Model
