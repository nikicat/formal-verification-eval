/-
Proofs of `go/sorted` (`Isqrt`, `LowerBound`, `InsertAt`, `InsertSorted`,
and `SortedSet` behind its `sync.Mutex`), about goose's translation in
`FvEval/Code`. The specs are those of `go/sorted/sorted.go`'s Gobra
contracts. Perennial's triples are partial correctness: they say nothing
about termination, which Gobra (`decreases`) proves.
-/
module

public import FvEval.GeneratedProof.github_com.nikicat.formal_verification_eval.go.sorted
public import Perennial.Proof.sync

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

namespace github_com.nikicat.formal_verification_eval.go.sorted

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.nikicat.formal_verification_eval.go.sorted.Assumptions]

local notation "pkg" => pkg_id.github_com.nikicat.formal_verification_eval.go.sorted

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg := define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg := build_get_is_pkg_init_wf

/-- The midpoint of `Isqrt`'s loop, `hi - (hi - lo) / 2`, does not wrap. -/
theorem isqrt_mid {lo hi : w32} (h : uint.Z lo < uint.Z hi) :
    uint.nat (hi - (hi - lo) / W32 2) = uint.nat hi - (uint.nat hi - uint.nat lo) / 2 := by
  word

theorem nat_udiv (a b : w32) : uint.nat (a / b) = uint.nat a / uint.nat b := by
  word

theorem wp_Isqrt (n : w32) :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (@! Isqrt)) (Val #n))
    {{ (r : w32), RET #r;
        ⌜uint.nat r * uint.nat r ≤ uint.nat n ∧ uint.nat n < (uint.nat r + 1) * (uint.nat r + 1)⌝ }} := by
  wp_start
  wp_auto
  ihave HI : (∃ lo hi : w32,
      "lo" ∷ lo_ptr ↦ lo ∗ "hi" ∷ hi_ptr ↦ hi ∗
      "%Hinv" ∷ ⌜uint.nat lo ≤ uint.nat hi ∧ uint.nat lo * uint.nat lo ≤ uint.nat n ∧
        uint.nat n < (uint.nat hi + 1) * (uint.nat hi + 1)⌝ : IProp GF) $$ [lo hi]
  · iexists W32 0, n
    iframe
    ipureintro
    refine ⟨by word, by word, ?_⟩
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_self _)
  wp_for HI
  wp_if_destruct
  · have hm := isqrt_mid Hif
    have hm0 : ¬ uint.Z (hi - (hi - lo) / W32 2) = 0 := by word
    simp only [hm0, ↓reduceIte]
    wp_auto
    have hM : 0 < uint.nat (hi - (hi - lo) / W32 2) := by word
    wp_if_destruct
    · -- `mid <= n/mid`: `lo = mid`, and `mid * mid <= n`.
      have h1 : uint.nat (hi - (hi - lo) / W32 2) ≤ uint.nat n / uint.nat (hi - (hi - lo) / W32 2) := by
        rw [← nat_udiv]; word
      have hsq := (Nat.le_div_iff_mul_le hM).mp h1
      wp_for_post
      iframe
      iexists hi - (hi - lo) / W32 2, hi
      iframe
      ipureintro
      exact ⟨by omega, hsq, Hinv.2.2⟩
    · -- `mid > n/mid`: `hi = mid - 1`, and `n < mid * mid`.
      have h1 : uint.nat n / uint.nat (hi - (hi - lo) / W32 2) < uint.nat (hi - (hi - lo) / W32 2) := by
        rw [← nat_udiv]; word
      have hlt := (Nat.div_lt_iff_lt_mul hM).mp h1
      have hsub : uint.nat (hi - (hi - lo) / W32 2 - W32 1) = uint.nat (hi - (hi - lo) / W32 2) - 1 := by
        word
      wp_for_post
      iframe
      iexists lo, hi - (hi - lo) / W32 2 - W32 1
      iframe
      ipureintro
      have hL : uint.nat lo < uint.nat hi := by word
      refine ⟨by omega, Hinv.2.1, ?_⟩
      rw [hsub, Nat.sub_add_cancel hM]
      exact hlt
  · iapply HΦ
    ipureintro
    have : uint.nat lo = uint.nat hi := by word
    rw [this]
    exact ⟨by rw [← this]; exact Hinv.2.1, Hinv.2.2⟩

/-- `vs` is sorted. -/
def Sorted (vs : List w32) : Prop :=
  ∀ (i j : Nat) (a b : w32), i ≤ j → vs[i]? = some a → vs[j]? = some b → uint.nat a ≤ uint.nat b

/-- `r` is the lower bound of `x` in `vs`: everything before it is `< x`, and
everything from it on is `≥ x`. -/
def IsLowerBound (vs : List w32) (x : w32) (r : Nat) : Prop :=
  r ≤ vs.length ∧
  (∀ (i : Nat) (v : w32), i < r → vs[i]? = some v → uint.nat v < uint.nat x) ∧
  (∀ (i : Nat) (v : w32), r ≤ i → vs[i]? = some v → uint.nat x ≤ uint.nat v)

/-- `sint.nat` and `sint.Z` agree on nonnegative words, for `omega`. -/
theorem snat_eq {x : w64} (h : 0 ≤ sint.Z x) : (sint.nat x : Int) = sint.Z x :=
  Int.toNat_of_nonneg h

/-- In a sorted list, everything up to an element `< x` is `< x`. -/
theorem Sorted.lt_upto {vs : List w32} (hs : Sorted vs) {m : Nat} {w x : w32}
    (hw : vs[m]? = some w) (hlt : uint.nat w < uint.nat x) :
    ∀ (i : Nat) (u : w32), i ≤ m → vs[i]? = some u → uint.nat u < uint.nat x :=
  fun i u hi hu => Nat.lt_of_le_of_lt (hs i m u w hi hu hw) hlt

/-- In a sorted list, everything from an element `≥ x` on is `≥ x`. -/
theorem Sorted.ge_from {vs : List w32} (hs : Sorted vs) {m : Nat} {w x : w32}
    (hw : vs[m]? = some w) (hge : uint.nat x ≤ uint.nat w) :
    ∀ (i : Nat) (u : w32), m ≤ i → vs[i]? = some u → uint.nat x ≤ uint.nat u :=
  fun i u hi hu => Nat.le_trans hge (hs m i w u hi hw hu)

theorem wp_LowerBound (s : GoSlice) (vs : List w32) (dq : DFrac) (x : w32) (hs : Sorted vs) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ s ↦*{dq} vs }}
      (App (App (Val (@! LowerBound)) (Val #s)) (Val #x))
    {{ (r : w64), RET #r; s ↦*{dq} vs ∗ ⌜0 ≤ sint.Z r ∧ IsLowerBound vs x (sint.nat r)⌝ }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave HI : (∃ lo hi : w64,
      "lo" ∷ lo_ptr ↦ lo ∗ "hi" ∷ hi_ptr ↦ hi ∗
      "%Hinv" ∷ ⌜0 ≤ sint.Z lo ∧ sint.Z lo ≤ sint.Z hi ∧ sint.Z hi ≤ sint.Z s.len ∧
        (∀ (i : Nat) (v : w32), i < sint.nat lo → vs[i]? = some v → uint.nat v < uint.nat x) ∧
        (∀ (i : Nat) (v : w32), sint.nat hi ≤ i → vs[i]? = some v → uint.nat x ≤ uint.nat v)⌝
      : IProp GF) $$ [lo hi]
  · iexists W64 0, s.len
    iframe
    ipureintro
    refine ⟨by word, by word, by word, ?_, ?_⟩
    · intro i v hi; simp only [show sint.nat (W64 0) = 0 by word] at hi; omega
    · intro i v hi hv
      have : vs.length ≤ i := by omega
      simp [List.getElem?_eq_none this] at hv
  wp_for HI
  wp_if_destruct
  · have hlt : sint.Z lo < sint.Z hi := Hif
    have hm : sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2)) = sint.Z lo + (sint.Z hi - sint.Z lo) / 2 := by
      word
    have hb1 : 0 ≤ sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2)) := by omega
    have hb2 : sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2)) < sint.Z s.len := by omega
    simp only [hb1, hb2, _root_.and_self, ↓reduceIte]
    list_elem vs (sint.nat (lo + BitVec.sdiv (hi - lo) (W64 2))) as v
    wp_apply wp_load_slice_index s (sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2))) vs _ v hb1 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hv_lookup
    generalize hmdef : lo + BitVec.sdiv (hi - lo) (W64 2) = m at *
    have hmlo : sint.Z lo ≤ sint.Z m := by omega
    have hmhi : sint.Z m < sint.Z hi := by omega
    have hmn := snat_eq (x := m) (by omega)
    have hlen' := snat_eq (x := s.len) Hlen.2
    have hlon := snat_eq (x := lo) Hinv.1
    have hhin := snat_eq (x := hi) (by omega)
    wp_if_destruct
    · -- `v == x`
      have hvx := Hif
      wp_if_destruct
      · -- `mid == 0`: return it
        wp_for_post
        iapply HΦ
        iframe
        ipureintro
        have h0 : sint.nat (W64 0) = 0 := by word
        rw [h0] at Hv_lookup ⊢
        refine ⟨by word, Nat.zero_le _, fun i u hi _ => absurd hi (Nat.not_lt_zero _), ?_⟩
        exact hs.ge_from Hv_lookup (by rw [hvx]; exact Nat.le_refl _)
      · have hm0 : sint.Z m ≠ 0 := fun h => Hif (by word)
        have hm1 : sint.Z (m - W64 1) = sint.Z m - 1 := by word
        have hc1 : 0 ≤ sint.Z (m - W64 1) := by omega
        have hc2 : sint.Z (m - W64 1) < sint.Z s.len := by omega
        have hm1n := snat_eq (x := m - W64 1) hc1
        simp only [hc1, hc2, _root_.and_self, ↓reduceIte]
        list_elem vs (sint.nat (m - W64 1)) as w
        wp_apply wp_load_slice_index s (sint.Z (m - W64 1)) vs _ w hc1 $$ [Hs] with Hs
        · iframe; ipureintro; exact Hw_lookup
        wp_if_destruct
        · -- `a[mid-1] < x`: return mid
          have hwx := Hif
          wp_for_post
          iapply HΦ
          iframe
          ipureintro
          refine ⟨by omega, by omega, ?_, hs.ge_from Hv_lookup (by rw [hvx]; exact Nat.le_refl _)⟩
          intro i u hi hu
          exact hs.lt_upto Hw_lookup (by word) i u (by omega) hu
        · -- not the first copy of `x`: `hi = mid`
          wp_if_destruct
          · exfalso; rw [hvx] at Hif; omega
          · wp_for_post
            iframe
            iexists lo, m
            iframe
            ipureintro
            exact ⟨Hinv.1, hmlo, by omega, Hinv.2.2.2.1, hs.ge_from Hv_lookup (by rw [hvx]; exact Nat.le_refl _)⟩
    · -- `v != x`
      have hvx := Hif
      wp_if_destruct
      · -- `v < x`: `lo = mid + 1`
        have hm1 : sint.Z (m + W64 1) = sint.Z m + 1 := by word
        have hm1n := snat_eq (x := m + W64 1) (by omega)
        wp_for_post
        iframe
        iexists m + W64 1, hi
        iframe
        ipureintro
        refine ⟨by omega, by omega, Hinv.2.2.1, ?_, Hinv.2.2.2.2⟩
        intro i u hi hu
        exact hs.lt_upto Hv_lookup (by word) i u (by omega) hu
      · -- `v > x`: `hi = mid`
        wp_for_post
        iframe
        iexists lo, m
        iframe
        ipureintro
        exact ⟨Hinv.1, hmlo, by omega, Hinv.2.2.2.1, hs.ge_from Hv_lookup (by word)⟩
  · -- the loop ends at `lo = hi`
    iapply HΦ
    iframe
    ipureintro
    have hlon := snat_eq (x := lo) Hinv.1
    have hhin := snat_eq (x := hi) (by omega)
    have hlen' := snat_eq (x := s.len) Hlen.2
    refine ⟨Hinv.1, by omega, Hinv.2.2.2.1, fun i u hi hu => Hinv.2.2.2.2 i u (by omega) hu⟩

/-- Indexing `vs` with `x` inserted at `p`. -/
theorem getElem?_insertAt (vs : List w32) (x : w32) {p : Nat} (hp : p ≤ vs.length) (j : Nat) :
    (vs.take p ++ x :: vs.drop p)[j]? =
      if j < p then vs[j]? else if j = p then some x else vs[j - 1]? := by
  have htl : (vs.take p).length = p := by simp; omega
  by_cases h1 : j < p
  · rw [List.getElem?_append_left (by omega), List.getElem?_take]; simp [h1]
  · rw [List.getElem?_append_right (by omega), htl]
    by_cases h2 : j = p
    · subst h2; simp
    · simp only [h1, h2, if_false]
      rw [show j - p = (j - p - 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop]
      congr 1; omega

theorem wp_InsertAt (v : GoSlice) (vs : List w32) (dq : DFrac) (pos : w64) (x : w32)
    (hpos : 0 ≤ sint.Z pos ∧ sint.Z pos ≤ sint.Z v.len) (hmax : sint.Z v.len < 2 ^ 40) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ v ↦*{dq} vs }}
      (App (App (App (Val (@! InsertAt)) (Val #v)) (Val #pos)) (Val #x))
    {{ (res : GoSlice), RET #res;
        v ↦*{dq} vs ∗ res ↦* (vs.take (sint.nat pos) ++ x :: vs.drop (sint.nat pos)) }} := by
  wp_start as Hv
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hv
  wp_apply (wp_slice_make2 (V := w32) (v.len + W64 1)) as %sl ⟨Hsl, -⟩
  · ipureintro; word
  have hlen' := snat_eq (x := v.len) Hlen.2
  have hposn := snat_eq (x := pos) hpos.1
  have hsl1 : sint.nat (v.len + W64 1) = vs.length + 1 := by
    have := snat_eq (x := v.len + W64 1) (by word)
    have : sint.Z (v.len + W64 1) = sint.Z v.len + 1 := by word
    omega
  rw [hsl1]
  -- First loop: `res[i] = v[i]` for `i < pos`.
  ihave HI : (∃ (i : w64) (ws : List w32),
      "i" ∷ i_ptr ↦ i ∗ "Hsl" ∷ sl ↦* ws ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z pos ∧ ws.length = vs.length + 1 ∧
        ∀ j : Nat, j < sint.nat i → ws[j]? = vs[j]?⌝ : IProp GF) $$ [i Hsl]
  · iexists W64 0, _
    iframe
    ipureintro
    refine ⟨by word, hpos.1, by simp, fun j hj => ?_⟩
    simp only [show sint.nat (W64 0) = 0 by word] at hj; omega
  wp_for HI
  wp_if_destruct
  · have hin := snat_eq (x := i) Hi.1
    have hb1 : sint.Z i < sint.Z v.len := by omega
    simp only [Hi.1, hb1, _root_.and_self, ↓reduceIte]
    list_elem vs (sint.nat i) as a
    wp_apply wp_load_slice_index v (sint.Z i) vs dq a Hi.1 $$ [Hv] with Hv
    · iframe; ipureintro; exact Ha_lookup
    ihave %Hws := ownSlice_len _ _ _ $$ Hsl
    have hb2 : sint.Z i < sint.Z sl.len := by
      have := snat_eq (x := sl.len) Hws.2; omega
    simp only [Hi.1, hb2, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index sl (sint.Z i) ws a $$ [Hsl] with Hsl
    · iframe; ipureintro; omega
    wp_for_post
    iframe
    iexists i + W64 1, ws.set (sint.nat i) a
    iframe
    ipureintro
    have hi1 : sint.Z (i + W64 1) = sint.Z i + 1 := by word
    have hi1n := snat_eq (x := i + W64 1) (by omega)
    refine ⟨by omega, by omega, by simp [Hi.2.2.1], fun j hj => ?_⟩
    rw [List.getElem?_set]
    by_cases hj' : sint.nat i = j
    · subst hj'; simp [Ha_lookup]; omega
    · simp only [hj', if_false]; exact Hi.2.2.2 j (by omega)
  · -- `res[pos] = x`
    have hin := snat_eq (x := i) Hi.1
    ihave %Hws := ownSlice_len _ _ _ $$ Hsl
    have hb : sint.Z pos < sint.Z sl.len := by
      have := snat_eq (x := sl.len) Hws.2; omega
    simp only [hpos.1, hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index sl (sint.Z pos) ws x $$ [Hsl] with Hsl
    · iframe; ipureintro; omega
    -- Second loop: `res[i+1] = v[i]` for `pos <= i < len(v)`.
    ihave HI : (∃ (i : w64) (ws : List w32),
        "i" ∷ i_ptr ↦ i ∗ "Hsl" ∷ sl ↦* ws ∗
        "%Hi" ∷ ⌜sint.Z pos ≤ sint.Z i ∧ sint.Z i ≤ sint.Z v.len ∧ ws.length = vs.length + 1 ∧
          (∀ j : Nat, j < sint.nat pos → ws[j]? = vs[j]?) ∧ ws[sint.nat pos]? = some x ∧
          ∀ j : Nat, sint.nat pos < j → j ≤ sint.nat i → ws[j]? = vs[j - 1]?⌝ : IProp GF) $$ [i Hsl]
    · iexists pos, _
      iframe
      ipureintro
      refine ⟨Int.le_refl _, hpos.2, by simp [Hi.2.2.1], fun j hj => ?_, ?_, fun j h1 h2 => by omega⟩
      · rw [List.getElem?_set_ne (by omega)]; exact Hi.2.2.2 j (by omega)
      · rw [List.getElem?_set_self (by omega)]
    wp_for HI
    wp_if_destruct
    · have hin := snat_eq (x := i) (by omega)
      simp only [show 0 ≤ sint.Z i by omega, Hif, _root_.and_self, ↓reduceIte]
      list_elem vs (sint.nat i) as a
      wp_apply wp_load_slice_index v (sint.Z i) vs dq a (by omega) $$ [Hv] with Hv
      · iframe; ipureintro; exact Ha_lookup
      ihave %Hws := ownSlice_len _ _ _ $$ Hsl
      have hi1 : sint.Z (i + W64 1) = sint.Z i + 1 := by word
      have hi1n := snat_eq (x := i + W64 1) (by omega)
      have hb2 : sint.Z (i + W64 1) < sint.Z sl.len := by
        have := snat_eq (x := sl.len) Hws.2; omega
      simp only [show 0 ≤ sint.Z (i + W64 1) by omega, hb2, _root_.and_self, ↓reduceIte]
      wp_apply wp_store_slice_index sl (sint.Z (i + W64 1)) ws a $$ [Hsl] with Hsl
      · iframe; ipureintro; omega
      wp_for_post
      iframe
      iexists i + W64 1, ws.set (sint.nat (i + W64 1)) a
      iframe
      ipureintro
      refine ⟨by omega, by omega, by simp [Hi.2.2.1], fun j hj => ?_, ?_, fun j h1 h2 => ?_⟩
      · rw [List.getElem?_set_ne (by omega)]; exact Hi.2.2.2.1 j hj
      · rw [List.getElem?_set_ne (by omega)]; exact Hi.2.2.2.2.1
      · rw [List.getElem?_set]
        by_cases hj : sint.nat (i + W64 1) = j
        · subst hj
          rw [if_pos rfl, if_pos (by omega), show sint.nat (i + W64 1) - 1 = sint.nat i by omega,
            Ha_lookup]
        · simp only [hj, if_false]; exact Hi.2.2.2.2.2 j h1 (by omega)
    · -- `i = len(v)`: `res` is `v` with `x` inserted at `pos`
      have hin := snat_eq (x := i) (by omega)
      iapply HΦ
      iframe
      have heq : ws = vs.take (sint.nat pos) ++ x :: vs.drop (sint.nat pos) := by
        apply List.ext_getElem?
        intro j
        rw [getElem?_insertAt vs x (by omega) j]
        by_cases h1 : j < sint.nat pos
        · simp [h1, Hi.2.2.2.1 j h1]
        · by_cases h2 : j = sint.nat pos
          · subst h2; simp [Hi.2.2.2.2.1]
          · simp only [h1, h2, if_false]
            by_cases h3 : j ≤ sint.nat i
            · exact Hi.2.2.2.2.2 j (by omega) h3
            · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      rw [heq]
      iframe

/-- Inserting `x` at its lower bound keeps a list sorted. -/
theorem Sorted.insertAt {vs : List w32} (hs : Sorted vs) {x : w32} {k : Nat}
    (hlb : IsLowerBound vs x k) : Sorted (vs.take k ++ x :: vs.drop k) := by
  intro i j a b hij ha hb
  rw [getElem?_insertAt vs x hlb.1] at ha hb
  by_cases hi : i < k
  · simp only [hi, ite_true] at ha
    by_cases hj : j < k
    · simp only [hj, ite_true] at hb; exact hs i j a b hij ha hb
    · by_cases hj' : j = k
      · rw [hj'] at hb; simp at hb
        subst hb; exact Nat.le_of_lt (hlb.2.1 i a hi ha)
      · simp only [hj, hj', ite_false] at hb; exact hs i (j - 1) a b (by omega) ha hb
  · by_cases hi' : i = k
    · rw [hi'] at ha; simp at ha; subst ha
      by_cases hj' : j = k
      · rw [hj'] at hb; simp at hb; subst hb; exact Nat.le_refl _
      · simp only [show ¬ j < k by omega, hj', ite_false] at hb
        exact hlb.2.2 (j - 1) b (by omega) hb
    · simp only [hi, hi', ite_false] at ha
      simp only [show ¬ j < k by omega, show ¬ j = k by omega, ite_false] at hb
      exact hs (i - 1) (j - 1) a b (by omega) ha hb

theorem wp_InsertSorted (v : GoSlice) (vs : List w32) (dq : DFrac) (x : w32) (hs : Sorted vs)
    (hmax : sint.Z v.len < 2 ^ 40) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ v ↦*{dq} vs }}
      (App (App (Val (@! InsertSorted)) (Val #v)) (Val #x))
    {{ (res : GoSlice), RET #res;
        v ↦*{dq} vs ∗ ∃ k : Nat, res ↦* (vs.take k ++ x :: vs.drop k) ∗
          ⌜IsLowerBound vs x k ∧ Sorted (vs.take k ++ x :: vs.drop k)⌝ }} := by
  wp_start as Hv
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hv
  wp_apply wp_LowerBound v vs dq x hs $$ [$Hv] as %r ⟨Hv, %Hr⟩
  have hlen' := snat_eq (x := v.len) Hlen.2
  have hrn := snat_eq (x := r) Hr.1
  wp_apply wp_InsertAt v vs dq r x ⟨Hr.1, by have := Hr.2.1; omega⟩ hmax $$ [$Hv] as %res ⟨Hv, Hres⟩
  iapply HΦ
  iframe
  ipureintro
  exact ⟨Hr.2, hs.insertAt Hr.2⟩

/-! ## `SortedSet`: a sorted slice behind a `sync.Mutex` -/

/-- The lock invariant, as in Gobra's `sortedInv`: the slice in `s.data` is
sorted, and no longer than `MaxLen`. -/
def sortedInv (s : Loc) : IProp GF :=
  iprop(∃ (sl : GoSlice) (vs : List w32),
    "data" ∷ (s.[SortedSet, go!"data"] ↦ sl : IProp GF) ∗ "Hsl" ∷ sl ↦* vs ∗
    "%Hs" ∷ ⌜Sorted vs ∧ vs.length ≤ 2 ^ 40⌝)

theorem wp_NewSortedSet [sync.Assumptions] :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (@! NewSortedSet)) (Val #()))
    {{ (s : Loc) (γ : internal.sync.LockNames), RET #s;
        sync.isMutex γ (s.[SortedSet, go!"mu"]) (sortedInv s) }} := by
  wp_start
  iapply wp_fupd
  wp_auto
  iStructNamed «$r0»
  ihave Hnil := ownSlice_nil (V := w32) (DFrac.own 1)
  imod sync.init_Mutex (sortedInv «$r0_ptr») ⊤ («$r0_ptr».[SortedSet, go!"mu"]) $$ mu [data Hnil] with ⟨%γ, #Hlock⟩
  · inext
    unfold sortedInv
    iexists slice.nil, []
    iframe
    isplitr
    · iexact Hnil
    · ipureintro
      exact ⟨fun i j a b _ ha => by simp at ha, by simp⟩
  imodintro
  iapply HΦ
  iexact Hlock

theorem wp_SortedSet_Insert [sync.Assumptions] (s : Loc) (γ : internal.sync.LockNames) (x : w32) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ sync.isMutex γ (s.[SortedSet, go!"mu"]) (sortedInv s) }}
      (App (Val (s @!! go.GoType.PointerType SortedSet.ty @!! go!"Insert")) (Val #x))
    {{ (b : Bool), RET #b; True }} := by
  wp_start as #Hmu
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  unfold sortedInv
  icases Hinv with ⟨%sl, %vs, data, Hsl, %Hs⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  wp_auto
  wp_if_destruct
  · have hmax : sint.Z sl.len < 2 ^ 40 := by
      have : sint.Z (W64 1099511627776) = 2 ^ 40 := by word
      omega
    wp_apply wp_InsertSorted sl vs (DFrac.own 1) x Hs.1 hmax $$ [$Hsl] as %res ⟨-, %k, Hres, %Hk⟩
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked data Hres]
    · inext
      iexists res, _
      iframe
      ipureintro
      refine ⟨Hk.2, ?_⟩
      have := snat_eq (x := sl.len) Hlen.2
      have := Hk.1.1
      simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]
      omega
    iapply HΦ
    itrivial
  · wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked data Hsl]
    · inext
      iexists sl, vs
      iframe
      ipureintro
      exact Hs
    iapply HΦ
    itrivial

theorem wp_SortedSet_Snapshot [sync.Assumptions] (s : Loc) (γ : internal.sync.LockNames) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ sync.isMutex γ (s.[SortedSet, go!"mu"]) (sortedInv s) }}
      (App (Val (s @!! go.GoType.PointerType SortedSet.ty @!! go!"Snapshot")) (Val #()))
    {{ (res : GoSlice), RET #res; ∃ ws : List w32, res ↦* ws ∗ ⌜Sorted ws⌝ }} := by
  wp_start as #Hmu
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  unfold sortedInv
  icases Hinv with ⟨%sl, %vs, data, Hsl, %Hs⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  wp_auto
  wp_apply (wp_slice_make2 (V := w32) sl.len) as %rs ⟨Hrs, -⟩
  · ipureintro; exact Hlen.2
  have hlen' := snat_eq (x := sl.len) Hlen.2
  ihave %Hrl := ownSlice_len _ _ _ $$ Hrs
  have hrl' := snat_eq (x := rs.len) Hrl.2
  simp only [List.length_replicate] at Hrl
  ihave HI : (∃ (i : w64) (ws : List w32),
      "i" ∷ i_ptr ↦ i ∗ "Hrs" ∷ rs ↦* ws ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z rs.len ∧ ws.length = vs.length ∧
        ∀ j : Nat, j < sint.nat i → ws[j]? = vs[j]?⌝ : IProp GF) $$ [i Hrs]
  · iexists W64 0, _
    iframe
    ipureintro
    refine ⟨by word, Hrl.2, by simp; omega, fun j hj => ?_⟩
    simp only [show sint.nat (W64 0) = 0 by word] at hj; omega
  wp_for HI
  wp_if_destruct
  · have hin := snat_eq (x := i) Hi.1
    have hb1 : sint.Z i < sint.Z sl.len := by omega
    simp only [Hi.1, hb1, _root_.and_self, ↓reduceIte]
    list_elem vs (sint.nat i) as a
    wp_apply wp_load_slice_index sl (sint.Z i) vs _ a Hi.1 $$ [Hsl] with Hsl
    · iframe; ipureintro; exact Ha_lookup
    simp only [Hi.1, Hif, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index rs (sint.Z i) ws a $$ [Hrs] with Hrs
    · iframe; ipureintro; omega
    wp_for_post
    iframe
    iexists i + W64 1, ws.set (sint.nat i) a
    iframe
    ipureintro
    have hi1 : sint.Z (i + W64 1) = sint.Z i + 1 := by word
    have hi1n := snat_eq (x := i + W64 1) (by omega)
    refine ⟨by omega, by omega, by simp [Hi.2.2.1], fun j hj => ?_⟩
    rw [List.getElem?_set]
    by_cases hj' : sint.nat i = j
    · subst hj'; simp [Ha_lookup]; omega
    · simp only [hj', ite_false]; exact Hi.2.2.2 j (by omega)
  · -- the copy is complete: `ws = vs`
    have hin := snat_eq (x := i) Hi.1
    have heq : ws = vs := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < sint.nat i
      · exact Hi.2.2.2 j hj
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    subst heq
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked data Hsl]
    · inext
      iexists sl, ws
      iframe
      ipureintro
      exact Hs
    iapply HΦ
    iexists ws
    iframe
    ipureintro
    exact Hs.1

end wps

end github_com.nikicat.formal_verification_eval.go.sorted

end Perennial
