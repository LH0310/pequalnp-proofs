import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem PEqualNP.Outside.L_lib_3763 :
    let rel : Finset (Fin 5 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 5 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
      @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 2 rel = rel := by
  classical
  dsimp only
  ext x
  simp only [Finset.notMem_empty, Nat.zero_ne_one, iff_self, Finset.filter_true, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  refine ⟨fun y => if y = x then 1 else 0, ?_, ?_⟩
  · simp
  · intro i
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
