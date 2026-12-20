/-
The planted bug of `go/demo/intervalset`: `InsertRange`'s merge loop runs
while `rs[j0].Lo < b`, not `<= b`, so a range starting right where `[a, b)`
ends is not merged. Under the spec of `FvEval/Proof/IntervalSet.lean`,
EXPECTED TO FAIL, once: the planted code is the fixed one but for that
character, and the attempt is the fixed proof, with its pure lemmas. It
fails where the loop's exit must give `b < rs[j0].Lo` (`hend` of
`merge_correct`); `counterexample` shows the result is then invalid.
-/
module
public import FvEval.GeneratedProof.github_com.nikicat.formal_verification_eval.go.demo.intervalset
public import FvEval.Proof.IntervalSet

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE
namespace github_com.nikicat.formal_verification_eval.go.demo.intervalset

open github_com.nikicat.formal_verification_eval.go.intervalset (Range Valid Mem MergeInv
  merge_init merge_step merge_correct sint_shift getElem?_merge snat_eq
  wp_load_elem_Lo wp_load_elem_Hi)

/-- The planted `InsertRange` of `[0, 5)` into `[5, 10)` keeps both ranges,
side by side: `[0, 5), [5, 10)`, which is not valid. -/
theorem counterexample [GooseExts] :
    ¬ Valid [(⟨W32 0, W32 5⟩ : Range), ⟨W32 5, W32 10⟩] := by
  intro hv
  have := hv.2 0 1 ⟨W32 0, W32 5⟩ ⟨W32 5, W32 10⟩ (by decide) rfl rfl
  simp at this

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.nikicat.formal_verification_eval.go.demo.intervalset.Assumptions]

local notation "pkg" => pkg_id.github_com.nikicat.formal_verification_eval.go.demo.intervalset

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg := define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg := build_get_is_pkg_init_wf

-- From here on, the fixed version's proof, but for one line, marked below.

theorem wp_firstEndingAtOrAfter (s : GoSlice) (rs : List Range) (dq : DFrac) (x : w32)
    (hv : Valid rs) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ s ↦*{dq} rs }}
      (App (App (Val (@! firstEndingAtOrAfter)) (Val #s)) (Val #x))
    {{ (r : w64), RET #r; s ↦*{dq} rs ∗
        ⌜0 ≤ sint.Z r ∧ sint.nat r ≤ rs.length ∧
          (∀ (k : Nat) (q : Range), k < sint.nat r → rs[k]? = some q → uint.nat q.Hi' < uint.nat x) ∧
          (∀ (k : Nat) (q : Range), sint.nat r ≤ k → rs[k]? = some q → uint.nat x ≤ uint.nat q.Hi')⌝ }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hlen' := snat_eq (x := s.len) Hlen.2
  ihave HI : (∃ lo hi : w64, "lo" ∷ lo_ptr ↦ lo ∗ "hi" ∷ hi_ptr ↦ hi ∗
      "%Hinv" ∷ ⌜0 ≤ sint.Z lo ∧ sint.Z lo ≤ sint.Z hi ∧ sint.Z hi ≤ sint.Z s.len ∧
        (∀ (k : Nat) (q : Range), k < sint.nat lo → rs[k]? = some q → uint.nat q.Hi' < uint.nat x) ∧
        (∀ (k : Nat) (q : Range), sint.nat hi ≤ k → rs[k]? = some q → uint.nat x ≤ uint.nat q.Hi')⌝
      : IProp GF) $$ [lo hi]
  · iexists W64 0, s.len; iframe; ipureintro
    refine ⟨by word, by word, by word, ?_, ?_⟩
    · intro k q hk; simp only [show sint.nat (W64 0) = 0 by word] at hk; omega
    · intro k q hk hq
      simp [List.getElem?_eq_none (show rs.length ≤ k by omega)] at hq
  wp_for HI
  wp_if_destruct
  · have hlt : sint.Z lo < sint.Z hi := Hif
    have hm : sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2)) = sint.Z lo + (sint.Z hi - sint.Z lo) / 2 := by word
    generalize hmdef : lo + BitVec.sdiv (hi - lo) (W64 2) = m at *
    have hb1 : 0 ≤ sint.Z m := by omega
    have hb2 : sint.Z m < sint.Z s.len := by omega
    have hmn := snat_eq (x := m) hb1
    have hlon := snat_eq (x := lo) Hinv.1
    have hhin := snat_eq (x := hi) (by omega)
    simp only [hb1, hb2, _root_.and_self, ↓reduceIte]
    list_elem rs (sint.nat m) as q
    wp_pure
    wp_apply wp_load_elem_Hi s (sint.Z m) rs dq q hb1 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hq_lookup
    wp_if_destruct
    · -- `rs[mid].Hi < x`: `lo = mid + 1`
      have hm1 : sint.Z (m + W64 1) = sint.Z m + 1 := by word
      have hm1n := snat_eq (x := m + W64 1) (by omega)
      wp_for_post
      iframe
      iexists m + W64 1, hi
      iframe
      ipureintro
      refine ⟨by omega, by omega, Hinv.2.2.1, fun k q' hk hq' => ?_, Hinv.2.2.2.2⟩
      have := hv.hi_mono (show k ≤ sint.nat m by omega) hq' Hq_lookup
      have : uint.nat q.Hi' < uint.nat x := by word
      omega
    · -- `rs[mid].Hi >= x`: `hi = mid`
      wp_for_post
      iframe
      iexists lo, m
      iframe
      ipureintro
      refine ⟨Hinv.1, by omega, by omega, Hinv.2.2.2.1, fun k q' hk hq' => ?_⟩
      have := hv.hi_mono hk Hq_lookup hq'
      have : uint.nat x ≤ uint.nat q.Hi' := by word
      omega
  · -- the loop ends at `lo = hi`
    iapply HΦ
    iframe
    ipureintro
    have hlon := snat_eq (x := lo) Hinv.1
    have hhin := snat_eq (x := hi) (by omega)
    refine ⟨Hinv.1, by omega, Hinv.2.2.2.1, fun k q hk hq => Hinv.2.2.2.2 k q (by omega) hq⟩

/-! ## `splice`: `rs[:i] ++ mid ++ rs[j:]` -/

/-- `splice`'s length, `i + len(mid) + len(rs) - j`, without overflow. -/
theorem sint_splice_len {i l n j : w64} (h1 : 0 ≤ sint.Z i) (h2 : sint.Z i ≤ sint.Z j)
    (h3 : sint.Z j ≤ sint.Z n) (h4 : sint.Z n < 2 ^ 40) (h5 : 0 ≤ sint.Z l) (h6 : sint.Z l < 2 ^ 40) :
    sint.Z (i + l + n - j) = sint.Z i + sint.Z l + sint.Z n - sint.Z j := by word

/-- The middle copy loop's index `i + k`, without overflow. -/
theorem sint_add_idx {i k : w64} (h1 : 0 ≤ sint.Z i) (h2 : sint.Z i < 2 ^ 40)
    (h3 : 0 ≤ sint.Z k) (h4 : sint.Z k < 2 ^ 40) :
    sint.Z (i + k) = sint.Z i + sint.Z k := by word

/-- The last copy loop's index `k - j + i + len(mid)`, without overflow. -/
theorem sint_shift_by {k j i l : w64} (h1 : 0 ≤ sint.Z i) (h2 : sint.Z i ≤ sint.Z j)
    (h3 : sint.Z j ≤ sint.Z k) (h4 : sint.Z k < 2 ^ 40) (h5 : 0 ≤ sint.Z l) (h6 : sint.Z l < 2 ^ 40) :
    sint.Z (k - j + i + l) = sint.Z k - sint.Z j + sint.Z i + sint.Z l := by word

/-- Indexing `rs[:i] ++ ms ++ rs[j:]`. -/
theorem getElem?_splice (rs ms : List Range) {i : Nat} (j : Nat) (hi : i ≤ rs.length) (n : Nat) :
    (rs.take i ++ ms ++ rs.drop j)[n]? =
      if n < i then rs[n]? else if n < i + ms.length then ms[n - i]? else rs[n - i - ms.length + j]? := by
  have htl : (rs.take i).length = i := by simp; omega
  by_cases h1 : n < i
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take]; simp [h1]
  · rw [List.append_assoc, List.getElem?_append_right (by omega), htl]
    by_cases h2 : n < i + ms.length
    · rw [List.getElem?_append_left (by omega)]; simp [h1, h2]
    · rw [List.getElem?_append_right (by omega), List.getElem?_drop]; simp only [h1, h2, ite_false]
      congr 1; omega

theorem wp_splice (s : GoSlice) (rs : List Range) (dq : DFrac) (m : GoSlice) (ms : List Range)
    (dm : DFrac) (i j : w64) (hi : 0 ≤ sint.Z i) (hij : sint.Z i ≤ sint.Z j)
    (hj : sint.Z j ≤ sint.Z s.len) (hmax : sint.Z s.len < 2 ^ 40) (hms : ms.length < 2 ^ 40) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ s ↦*{dq} rs ∗ m ↦*{dm} ms }}
      (App (App (App (App (Val (@! splice)) (Val #s)) (Val #i)) (Val #m)) (Val #j))
    {{ (res : GoSlice), RET #res; s ↦*{dq} rs ∗ m ↦*{dm} ms ∗
        res ↦* (rs.take (sint.nat i) ++ ms ++ rs.drop (sint.nat j)) }} := by
  wp_start as ⟨Hs, Hm⟩
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hmlen := ownSlice_len _ _ _ $$ Hm
  have hlen' := snat_eq (x := s.len) Hlen.2
  have hmlen' := snat_eq (x := m.len) Hmlen.2
  have hml : sint.Z m.len < 2 ^ 40 := by omega
  have hin := snat_eq (x := i) hi
  have hjn := snat_eq (x := j) (by omega)
  have hn := sint_splice_len (l := m.len) hi hij hj hmax Hmlen.2 hml
  wp_apply (wp_slice_make2 (V := Range) (i + m.len + s.len - j)) as %res ⟨Hres, -⟩
  · ipureintro; omega
  have hnn := snat_eq (x := i + m.len + s.len - j) (by omega)
  -- First loop: `res[k] = rs[k]` for `k < i`.
  ihave HI : (∃ (k : w64) (ws : List Range),
      "k" ∷ k_ptr ↦ k ∗ "Hres" ∷ res ↦* ws ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z i ∧
        ws.length = sint.nat i + ms.length + rs.length - sint.nat j ∧
        ∀ x : Nat, x < sint.nat k → ws[x]? = rs[x]?⌝ : IProp GF) $$ [k Hres]
  · iexists W64 0, _
    iframe
    ipureintro
    refine ⟨by word, hi, by rw [List.length_replicate]; omega, fun x hx => ?_⟩
    simp only [show sint.nat (W64 0) = 0 by word] at hx; omega
  wp_for HI
  wp_if_destruct
  · have hkn := snat_eq (x := k) Hk.1
    have hki : sint.Z k < sint.Z i := by
      first
      | (guard_hyp Hif :ₐ sint.Z k < sint.Z i; exact Hif)
      | exact of_decide_eq_true (go.intoVal_inj Hif)
    have hb1 : sint.Z k < sint.Z s.len := by omega
    simp only [Hk.1, hb1, _root_.and_self, ↓reduceIte]
    list_elem rs (sint.nat k) as q
    wp_apply wp_load_slice_index s (sint.Z k) rs dq q Hk.1 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hq_lookup
    ihave %Hws := ownSlice_len _ _ _ $$ Hres
    have hb2 : sint.Z k < sint.Z res.len := by have := snat_eq (x := res.len) Hws.2; omega
    simp only [Hk.1, hb2, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index res (sint.Z k) ws q $$ [Hres] with Hres
    · iframe; ipureintro; omega
    wp_for_post
    iframe
    iexists k + W64 1, ws.set (sint.nat k) q
    iframe
    ipureintro
    have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
    have hk1n := snat_eq (x := k + W64 1) (by omega)
    refine ⟨by omega, by omega, by simp [Hk.2.2.1], fun x hx => ?_⟩
    rw [List.getElem?_set]
    by_cases hx' : sint.nat k = x
    · subst hx'; simp [Hq_lookup]; omega
    · simp only [hx', ite_false]; exact Hk.2.2.2 x (by omega)
  · have hkn := snat_eq (x := k) Hk.1
    have hki : ¬ sint.Z k < sint.Z i := by
      first
      | (guard_hyp Hif :ₐ ¬ sint.Z k < sint.Z i; exact Hif)
      | exact fun h => Hif (by rw [decide_eq_true h])
    try (simp only [hki, decide_false, ↓reduceIte, _root_.decide_true]; wp_auto)
    have hki' : sint.Z k = sint.Z i := by omega
    -- Second loop: `res[i + k] = mid[k]` for `k < len(mid)`.
    ihave HI : (∃ (k : w64) (ws : List Range),
        "k" ∷ k_ptr ↦ k ∗ "Hres" ∷ res ↦* ws ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z m.len ∧
          ws.length = sint.nat i + ms.length + rs.length - sint.nat j ∧
          (∀ x : Nat, x < sint.nat i → ws[x]? = rs[x]?) ∧
          ∀ x : Nat, x < sint.nat k → ws[sint.nat i + x]? = ms[x]?⌝ : IProp GF) $$ [k Hres]
    · iexists W64 0, _
      iframe
      ipureintro
      refine ⟨by word, Hmlen.2, Hk.2.2.1, fun x hx => Hk.2.2.2 x (by omega), fun x hx => ?_⟩
      simp only [show sint.nat (W64 0) = 0 by word] at hx; omega
    wp_for HI
    wp_if_destruct
    · have hkn := snat_eq (x := k) Hk.1
      have hkm : sint.Z k < sint.Z m.len := by
        first
        | (guard_hyp Hif :ₐ sint.Z k < sint.Z m.len; exact Hif)
        | exact of_decide_eq_true (go.intoVal_inj Hif)
      simp only [Hk.1, hkm, _root_.and_self, ↓reduceIte]
      list_elem ms (sint.nat k) as q
      wp_apply wp_load_slice_index m (sint.Z k) ms dm q Hk.1 $$ [Hm] with Hm
      · iframe; ipureintro; exact Hq_lookup
      ihave %Hws := ownSlice_len _ _ _ $$ Hres
      have hd := sint_add_idx (i := i) (k := k) hi (by omega) Hk.1 (by omega)
      have hdn := snat_eq (x := i + k) (by omega)
      have hb2 : sint.Z (i + k) < sint.Z res.len := by
        have := snat_eq (x := res.len) Hws.2; omega
      simp only [show 0 ≤ sint.Z (i + k) by omega, hb2, _root_.and_self, ↓reduceIte]
      wp_apply wp_store_slice_index res (sint.Z (i + k)) ws q $$ [Hres] with Hres
      · iframe; ipureintro; omega
      wp_for_post
      iframe
      iexists k + W64 1, ws.set (sint.nat (i + k)) q
      iframe
      ipureintro
      have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
      have hk1n := snat_eq (x := k + W64 1) (by omega)
      refine ⟨by omega, by omega, by simp [Hk.2.2.1], fun x hx => ?_, fun x hx => ?_⟩
      · rw [List.getElem?_set_ne (by omega)]; exact Hk.2.2.2.1 x hx
      · by_cases hx' : x = sint.nat k
        · subst hx'
          rw [show sint.nat i + sint.nat k = sint.nat (i + k) by omega,
            List.getElem?_set_self (by omega), Hq_lookup]
        · rw [List.getElem?_set_ne (by omega)]; exact Hk.2.2.2.2 x (by omega)
    · have hkn := snat_eq (x := k) Hk.1
      have hkm : ¬ sint.Z k < sint.Z m.len := by
        first
        | (guard_hyp Hif :ₐ ¬ sint.Z k < sint.Z m.len; exact Hif)
        | exact fun h => Hif (by rw [decide_eq_true h])
      try (simp only [hkm, decide_false, ↓reduceIte, _root_.decide_true]; wp_auto)
      have hkm' : sint.Z k = sint.Z m.len := by omega
      -- Third loop: `res[k - j + i + len(mid)] = rs[k]` for `j <= k < len(rs)`.
      ihave HI : (∃ (k : w64) (ws : List Range),
          "k" ∷ k_ptr ↦ k ∗ "Hres" ∷ res ↦* ws ∗
          "%Hk" ∷ ⌜sint.Z j ≤ sint.Z k ∧ sint.Z k ≤ sint.Z s.len ∧
            ws.length = sint.nat i + ms.length + rs.length - sint.nat j ∧
            (∀ x : Nat, x < sint.nat i → ws[x]? = rs[x]?) ∧
            (∀ x : Nat, x < ms.length → ws[sint.nat i + x]? = ms[x]?) ∧
            ∀ x : Nat, sint.nat j ≤ x → x < sint.nat k →
              ws[x - sint.nat j + sint.nat i + ms.length]? = rs[x]?⌝ : IProp GF) $$ [k Hres]
      · iexists j, _
        iframe
        ipureintro
        refine ⟨Int.le_refl _, hj, Hk.2.2.1, Hk.2.2.2.1, fun x hx => Hk.2.2.2.2 x (by omega),
          fun x h1 h2 => by omega⟩
      wp_for HI
      have hkn := snat_eq (x := k) (by omega)
      wp_if_destruct
      · have hkl : sint.Z k < sint.Z s.len := by
          first
          | (guard_hyp Hif :ₐ sint.Z k < sint.Z s.len; exact Hif)
          | exact of_decide_eq_true (go.intoVal_inj Hif)
        simp only [show 0 ≤ sint.Z k by omega, hkl, _root_.and_self, ↓reduceIte]
        list_elem rs (sint.nat k) as q
        wp_apply wp_load_slice_index s (sint.Z k) rs dq q (by omega) $$ [Hs] with Hs
        · iframe; ipureintro; exact Hq_lookup
        ihave %Hws := ownSlice_len _ _ _ $$ Hres
        have hd := sint_shift_by (k := k) (j := j) (i := i) (l := m.len) hi hij Hk.1 (by omega)
          Hmlen.2 hml
        have hdn := snat_eq (x := k - j + i + m.len) (by omega)
        have hb2 : sint.Z (k - j + i + m.len) < sint.Z res.len := by
          have := snat_eq (x := res.len) Hws.2; omega
        simp only [show 0 ≤ sint.Z (k - j + i + m.len) by omega, hb2, _root_.and_self, ↓reduceIte]
        wp_apply wp_store_slice_index res (sint.Z (k - j + i + m.len)) ws q $$ [Hres] with Hres
        · iframe; ipureintro; omega
        wp_for_post
        iframe
        iexists k + W64 1, ws.set (sint.nat (k - j + i + m.len)) q
        iframe
        ipureintro
        have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
        have hk1n := snat_eq (x := k + W64 1) (by omega)
        refine ⟨by omega, by omega, by simp [Hk.2.2.1], fun x hx => ?_, fun x hx => ?_,
          fun x h1 h2 => ?_⟩
        · rw [List.getElem?_set_ne (by omega)]; exact Hk.2.2.2.1 x hx
        · rw [List.getElem?_set_ne (by omega)]; exact Hk.2.2.2.2.1 x hx
        · by_cases hx : x = sint.nat k
          · subst hx
            rw [show sint.nat k - sint.nat j + sint.nat i + ms.length = sint.nat (k - j + i + m.len) by omega,
              List.getElem?_set_self (by omega), Hq_lookup]
          · rw [List.getElem?_set_ne (by omega)]; exact Hk.2.2.2.2.2 x h1 (by omega)
      · have hkl : ¬ sint.Z k < sint.Z s.len := by
          first
          | (guard_hyp Hif :ₐ ¬ sint.Z k < sint.Z s.len; exact Hif)
          | exact fun h => Hif (by rw [decide_eq_true h])
        have heq : ws = rs.take (sint.nat i) ++ ms ++ rs.drop (sint.nat j) := by
          apply List.ext_getElem?
          intro n
          rw [getElem?_splice rs ms (sint.nat j) (by omega) n]
          by_cases h1 : n < sint.nat i
          · rw [if_pos h1]; exact Hk.2.2.2.1 n h1
          · rw [if_neg h1]
            by_cases h2 : n < sint.nat i + ms.length
            · rw [if_pos h2]
              have := Hk.2.2.2.2.1 (n - sint.nat i) (by omega)
              rwa [show sint.nat i + (n - sint.nat i) = n by omega] at this
            · rw [if_neg h2]
              by_cases h3 : n - sint.nat i - ms.length + sint.nat j < rs.length
              · have := Hk.2.2.2.2.2 (n - sint.nat i - ms.length + sint.nat j) (by omega) (by omega)
                rwa [show n - sint.nat i - ms.length + sint.nat j - sint.nat j + sint.nat i
                    + ms.length = n by omega] at this
              · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        subst heq
        try (simp only [hkl, decide_false, ↓reduceIte, _root_.decide_true]; wp_auto)
        iapply HΦ
        iframe

-- Load `rs[j0].Lo` (or `.Hi`) in `InsertRange`'s merge loop: discharge the
-- bounds check with `Hm` and `hjl`, compute the field address, load.
set_option hygiene false in
local macro "load_j0_Lo" : tactic => `(tactic| (
  simp only [Hm.1, hjl, _root_.and_self, ↓reduceIte]; wp_pure
  wp_apply wp_load_elem_Lo s (sint.Z j0) rs dq q Hm.1 $$ [Hs] with Hs
  (iframe; ipureintro; exact Hq_lookup)))
set_option hygiene false in
local macro "load_j0_Hi" : tactic => `(tactic| (
  simp only [Hm.1, hjl, _root_.and_self, ↓reduceIte]; wp_pure
  wp_apply wp_load_elem_Hi s (sint.Z j0) rs dq q Hm.1 $$ [Hs] with Hs
  (iframe; ipureintro; exact Hq_lookup)))

-- The rest of `InsertRange` after its merge loop, the same from both of the
-- loop's exits: `hend` says no range kept after `j0` starts at or before `b`.
set_option hygiene false in
local macro "post_merge" : tactic => `(tactic| (
  obtain ⟨hij, hjlen, -⟩ := Hm.2
  wp_apply wp_slice_literal (V := Range) [⟨lo, hi⟩]
  isplitr
  · ipureintro; rfl
  iintro %ml ⟨Hml, -⟩
  try wp_auto
  wp_apply wp_splice s rs dq _ [⟨lo, hi⟩] (DFrac.own 1) i0 j0 Hi.1 (by omega) (by omega) hmax
    (by simp) $$ [Hs Hml] as %res ⟨Hs, Hml, Hres⟩
  · iframe
  iapply HΦ
  iframe
  ipureintro
  have := merge_correct hv hab Hi.2.2.1 Hi.2.2.2 Hm.2 hend
  simpa only [List.append_assoc, List.singleton_append] using this
  done))

theorem wp_InsertRange (s : GoSlice) (rs : List Range) (dq : DFrac) (a b : w32) (hv : Valid rs)
    (hab : uint.nat a < uint.nat b) (hmax : sint.Z s.len < 2 ^ 40) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ s ↦*{dq} rs }}
      (App (App (App (Val (@! InsertRange)) (Val #s)) (Val #a)) (Val #b))
    {{ (res : GoSlice), RET #res; s ↦*{dq} rs ∗ ∃ rs' : List Range, res ↦* rs' ∗
        ⌜Valid rs' ∧ ∀ y, Mem rs' y ↔ Mem rs y ∨ (uint.nat a ≤ y ∧ y < uint.nat b)⌝ }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hlen' := snat_eq (x := s.len) Hlen.2
  wp_apply wp_firstEndingAtOrAfter s rs dq a hv $$ [$Hs] as %i0 ⟨Hs, %Hi⟩
  have hi0n := snat_eq (x := i0) Hi.1
  ihave HI : (∃ (j0 : w64) (lo hi : w32),
      "j0" ∷ j0_ptr ↦ j0 ∗ "lo" ∷ lo_ptr ↦ lo ∗ "hi" ∷ hi_ptr ↦ hi ∗
      "%Hm" ∷ ⌜0 ≤ sint.Z j0 ∧ MergeInv rs a b (sint.nat i0) (sint.nat j0) lo hi⌝ : IProp GF)
      $$ [j0 lo hi]
  · iexists i0, a, b
    iframe
    ipureintro
    exact ⟨Hi.1, merge_init rs a b Hi.2.1⟩
  wp_for HI
  have hj0n := snat_eq (x := j0) Hm.1
  wp_if_destruct
  · have hjl := Hif
    simp only [Hm.1, hjl, _root_.and_self, ↓reduceIte]
    list_elem rs (sint.nat j0) as q
    wp_pure
    wp_apply wp_load_elem_Lo s (sint.Z j0) rs dq q Hm.1 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hq_lookup
    wp_if_destruct
    · have hqb : uint.nat q.Lo' ≤ uint.nat b := by
        have := of_decide_eq_true (go.intoVal_inj Hif); word
      have hj1 : sint.Z (j0 + W64 1) = sint.Z j0 + 1 := by word
      have hj1n := snat_eq (x := j0 + W64 1) (by omega)
      load_j0_Lo
      wp_if_destruct
      all_goals (try load_j0_Lo)
      all_goals load_j0_Hi
      all_goals wp_if_destruct
      all_goals (try load_j0_Hi)
      all_goals (
        wp_for_post
        iframe
        iexists j0 + W64 1, _, _
        iframe
        ipureintro
        refine ⟨by omega, ?_⟩
        rw [show sint.nat (j0 + W64 1) = sint.nat j0 + 1 by omega]
        exact merge_step hv Hm.2 Hq_lookup hqb
          (by first | exact Or.inl ⟨rfl, by word⟩ | exact Or.inr ⟨rfl, by word⟩)
          (by first | exact Or.inl ⟨rfl, by word⟩ | exact Or.inr ⟨rfl, by word⟩))
    · -- the loop stops at a range starting at or after `b`
      have hend : ∀ q', rs[sint.nat j0]? = some q' → uint.nat b < uint.nat q'.Lo' := by
        intro q' hq'
        rw [Hq_lookup] at hq'; cases hq'
        have : ¬ uint.Z q.Lo' < uint.Z b := fun h => Hif (by rw [decide_eq_true h])
        -- the bug: the planted loop stops at `b <= rs[j0].Lo`, so the kept
        -- range may start right where the merged one ends
        word -- ✗
      have hnot : ¬ uint.Z q.Lo' < uint.Z b := fun h => Hif (by rw [decide_eq_true h])
      simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      post_merge
  · -- the loop stops at the end of `rs`
    have hend : ∀ q', rs[sint.nat j0]? = some q' → uint.nat b < uint.nat q'.Lo' := by
      intro q' hq'
      simp [List.getElem?_eq_none (show rs.length ≤ sint.nat j0 by omega)] at hq'
    post_merge

end wps
end github_com.nikicat.formal_verification_eval.go.demo.intervalset
end Perennial
