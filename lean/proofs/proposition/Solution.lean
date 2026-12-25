import Target
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.ProdSigma

abbrev SunFifthCounts.Pair := Nat × Nat
abbrev SunFifthCounts.Quad := Nat × Nat × Nat × Nat

def SunFifthCounts.score (p : SunFifthCounts.Pair) : Nat := p.1 ^ 4 + p.2 ^ 2

def SunFifthCounts.left : List SunFifthCounts.Pair :=
  ((List.range 4) ×ˢ (List.range 11)).filter fun p => decide (SunFifthCounts.score p ≤ 100)

def SunFifthCounts.right : List SunFifthCounts.Pair :=
  ((List.range 5) ×ˢ (List.range 23)).filter fun p =>
    decide (SunFifthCounts.score p ≤ 500 ∧ SunFifthCounts.score p % 5 = 0)

def SunFifthCounts.combine (p : SunFifthCounts.Pair × SunFifthCounts.Pair) : SunFifthCounts.Quad :=
  (p.1.1, p.1.2, p.2.1, p.2.2)

theorem SunFifthCounts.combine_injective : Function.Injective SunFifthCounts.combine := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h
  simp only [SunFifthCounts.combine, Prod.mk.injEq] at h ⊢
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

def SunFifthCounts.entries (n : Nat) : List SunFifthCounts.Quad :=
  ((SunFifthCounts.left ×ˢ SunFifthCounts.right).filter fun p => decide (5 * n = 5 * SunFifthCounts.score p.1 + SunFifthCounts.score p.2)).map SunFifthCounts.combine

theorem SunFifthCounts.entries_nodup (n : Nat) : (SunFifthCounts.entries n).Nodup := by
  apply List.Nodup.map SunFifthCounts.combine_injective
  apply List.Nodup.filter
  exact List.Nodup.product
    (List.Nodup.filter _ (List.Nodup.product List.nodup_range List.nodup_range))
    (List.Nodup.filter _ (List.Nodup.product List.nodup_range List.nodup_range))

theorem SunFifthCounts.mem_entries {n : Nat} (hn : n ≤ 100) (t : SunFifthCounts.Quad) :
    t ∈ SunFifthCounts.entries n ↔ sunFifthPair n t := by
  rcases t with ⟨a, b, c, d⟩
  constructor
  · intro h
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp h
    have same : p = ((a,b),(c,d)) := SunFifthCounts.combine_injective eq
    subst p
    simpa only [sunFifthPair, SunFifthCounts.score, Nat.add_assoc] using of_decide_eq_true (List.mem_filter.mp hp).2
  · intro h
    change 5 * n = 5 * (a ^ 4 + b ^ 2) + c ^ 4 + d ^ 2 at h
    have l : a ^ 4 + b ^ 2 ≤ 100 := by omega
    have r : c ^ 4 + d ^ 2 ≤ 500 := by omega
    have divisibility : (c ^ 4 + d ^ 2) % 5 = 0 := by omega
    have ha : a < 4 := by
      by_contra! large
      have hp := Nat.pow_le_pow_left large 4
      omega
    have hb : b < 11 := by
      by_contra! large
      have hp := Nat.pow_le_pow_left large 2
      omega
    have hc : c < 5 := by
      by_contra! large
      have hp := Nat.pow_le_pow_left large 4
      omega
    have hd : d < 23 := by
      by_contra! large
      have hp := Nat.pow_le_pow_left large 2
      omega
    refine List.mem_map.mpr ⟨((a,b), (c,d)), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · simp only [SunFifthCounts.left, SunFifthCounts.right, List.mem_product, List.mem_filter, List.mem_range,
        SunFifthCounts.score]
      exact ⟨⟨⟨ha, hb⟩, decide_eq_true l⟩, ⟨⟨hc, hd⟩, decide_eq_true ⟨r, divisibility⟩⟩⟩
    · apply decide_eq_true
      simpa only [SunFifthCounts.score, Nat.add_assoc] using h

def SunFifthCounts.counts : List Nat :=
  [1,3,4,3,3,6,7,3,1,4,5,4,2,3,8,5,3,9,10,6,7,11,10,3,2,6,8,9,3,9,16,5,
     4,11,9,7,9,9,12,7,2,8,11,7,2,11,14,4,3,10,10,9,8,9,21,9,3,9,5,7,4,10,
     17,8,3,15,15,9,9,16,20,5,3,5,7,11,3,11,18,4,6,22,18,11,14,15,19,10,2,9,16,10,3,9,16,11,7,19,16,13,12]

theorem SunFifthCounts.entries_length :
    ∀ i : Fin SunFifthCounts.counts.length, (SunFifthCounts.entries i.val).length = SunFifthCounts.counts.get i := by
  decide +kernel

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ i : Fin SunFifthCounts.counts.length,
    sunExact i.val (SunFifthCounts.counts.get i)
  intro i
  have size : SunFifthCounts.counts.length = 101 := by decide
  have bounded : i.val ≤ 100 := by have h := i.isLt; omega
  exact ⟨SunFifthCounts.entries i.val, SunFifthCounts.entries_nodup i.val,
    SunFifthCounts.entries_length i, SunFifthCounts.mem_entries bounded⟩
